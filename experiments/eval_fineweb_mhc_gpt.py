#!/usr/bin/env python3
"""Pinned 3-seed FineWeb-10B GPT benchmark comparing Standard ResNet, HC, DeepSeek mHC (Sinkhorn-20),
Safeguarded 3x3 Cramer Dual-Newton (Hybrid-CN6+1), and Zero-Iteration BvN-24 on Blackwell/CUDA GPUs.

Dataset: kjj0/fineweb10B-gpt2 pinned commit 889765ea1f903759787add96995d81171b632d0c with SHA-256
verification of fineweb_train_000001.bin and fineweb_val_000000.bin.
Matched learning rate, batch size, sequence length, token budget, and step-0 mixing matrix across methods.
Includes eager and torch.compile CUDA-event microbenchmarks of the 4x4 projection kernels.
"""

import argparse
import hashlib
import json
import math
import pathlib
import statistics
import time
import urllib.request
from itertools import permutations

import numpy as np
import torch
import torch.nn as nn
import torch.nn.functional as F

FINEWEB_REV = "889765ea1f903759787add96995d81171b632d0c"
FINEWEB_SHA256 = {
    "fineweb_val_000000.bin": "5b95c8e0966f0861685b307b23dc5ae42b228ef74b28cb499784ae021f201640",
    "fineweb_train_000001.bin": "771fa4a99b9fe0946ffb6e848b4ba5c6a9b0fe87860ebf03bc2c1c7e45f8178e",
}

S4_PERMS = list(permutations(range(4)))


def build_s4_basis(device, dtype=torch.float32) -> torch.Tensor:
    P = torch.zeros((24, 4, 4), device=device, dtype=dtype)
    for k, perm in enumerate(S4_PERMS):
        for i in range(4):
            P[k, i, perm[i]] = 1.0
    return P.reshape(24, 16)


def sinkhorn_knopp_eq9(H_tilde: torch.Tensor, steps: int = 20) -> torch.Tensor:
    """Exact DeepSeek mHC Eq. (9) in fp32: M^(0) = exp(H_tilde - max), M^(t) = T_r(T_c(M^(t-1)))."""
    H = H_tilde.float()
    H = H - H.amax(dim=(-2, -1), keepdim=True)
    M = torch.exp(H)
    for _ in range(steps):
        M = M / (M.sum(dim=-2, keepdim=True) + 1e-12)
        M = M / (M.sum(dim=-1, keepdim=True) + 1e-12)
    return M


def cramer_newton_mhc(
    H_tilde: torch.Tensor,
    newton_steps: int = 6,
    polish_steps: int = 1,
    lam: float = 1e-5,
) -> torch.Tensor:
    """Drop-in 16-logit 100% branchless (zero host-sync) safeguarded 3x3 Cramer Dual-Newton in fp32."""
    H = H_tilde.float()
    orig_shape = H.shape[:-2]
    H_flat = H.reshape(-1, 4, 4)
    H_shift = H_flat - H_flat.amax(dim=-2, keepdim=True)
    K = torch.exp(H_shift)
    P0 = K / (K.sum(dim=-2, keepdim=True) + 1e-12)
    r0_all = P0.sum(dim=-1)
    u = torch.log(torch.clamp(r0_all[:, 3:4] / torch.clamp(r0_all[:, :3], min=1e-12), 1e-6, 1e6))
    ones_col = torch.ones((u.shape[0], 1), device=u.device, dtype=torch.float32)

    def eval_dual(u_cur: torch.Tensor):
        a = torch.cat([torch.exp(torch.clamp(u_cur, -30.0, 30.0)), ones_col], dim=-1)
        S = a.unsqueeze(-1) * K
        cs = S.sum(dim=-2, keepdim=True) + 1e-12
        phi = torch.log(cs[:, 0, :]).sum(dim=-1) - u_cur.sum(dim=-1)
        return phi, S / cs

    cur_phi, cur_P = eval_dual(u)
    for _ in range(newton_steps):
        r = cur_P.sum(dim=-1)
        g0, g1, g2 = r[:, 0] - 1.0, r[:, 1] - 1.0, r[:, 2] - 1.0
        p0, p1, p2 = cur_P[:, 0, :], cur_P[:, 1, :], cur_P[:, 2, :]
        h00 = r[:, 0] - (p0 * p0).sum(dim=-1) + lam
        h11 = r[:, 1] - (p1 * p1).sum(dim=-1) + lam
        h22 = r[:, 2] - (p2 * p2).sum(dim=-1) + lam
        h01 = -(p0 * p1).sum(dim=-1)
        h02 = -(p0 * p2).sum(dim=-1)
        h12 = -(p1 * p2).sum(dim=-1)
        c00 = h11 * h22 - h12 * h12
        c01 = h02 * h12 - h01 * h22
        c02 = h01 * h12 - h02 * h11
        c11 = h00 * h22 - h02 * h02
        c12 = h01 * h02 - h00 * h12
        c22 = h00 * h11 - h01 * h01
        det = h00 * c00 + h01 * c01 + h02 * c02 + 1e-12
        d = torch.stack(
            [
                -(c00 * g0 + c01 * g1 + c02 * g2) / det,
                -(c01 * g0 + c11 * g1 + c12 * g2) / det,
                -(c02 * g0 + c12 * g1 + c22 * g2) / det,
            ],
            dim=-1,
        )
        # Uniform vector scaling preserves exact descent direction g^T d < 0
        max_d = d.abs().amax(dim=-1, keepdim=True)
        alpha = torch.where(max_d > 8.0, 8.0 / torch.clamp(max_d, min=1e-12), torch.ones_like(max_d))
        nu = u + alpha * d
        nphi, nP = eval_dual(nu)
        ok = nphi <= cur_phi + 1e-6

        # Branchless Sinkhorn dual fallback (zero GPU-CPU sync)
        lr3 = torch.log(torch.clamp(r[:, 3:4], min=1e-12))
        nu_fb = u - torch.log(torch.clamp(r[:, :3], min=1e-12)) + lr3
        nphi_fb, nP_fb = eval_dual(nu_fb)

        u = torch.where(ok.unsqueeze(-1), nu, nu_fb)
        cur_phi = torch.where(ok, nphi, nphi_fb)
        cur_P = torch.where(ok.unsqueeze(-1).unsqueeze(-1), nP, nP_fb)

    P = cur_P / (cur_P.sum(dim=-1, keepdim=True) + 1e-12)
    for _ in range(polish_steps):
        P = P / (P.sum(dim=-2, keepdim=True) + 1e-12)
        P = P / (P.sum(dim=-1, keepdim=True) + 1e-12)
    return P.reshape(*orig_shape, 4, 4)


def bvn24_mhc(raw_24: torch.Tensor, s4_flat: torch.Tensor) -> torch.Tensor:
    alpha = F.softmax(raw_24.float(), dim=-1)
    return (alpha @ s4_flat).view(*raw_24.shape[:-1], 4, 4)


class RMSNorm(nn.Module):
    def __init__(self, d: int, eps: float = 1e-6):
        super().__init__()
        self.weight = nn.Parameter(torch.ones(d))
        self.eps = eps

    def forward(self, x):
        return x * torch.rsqrt(x.float().pow(2).mean(dim=-1, keepdim=True) + self.eps).to(x.dtype) * self.weight


class CausalSelfAttention(nn.Module):
    def __init__(self, d_model: int, n_heads: int):
        super().__init__()
        self.n_heads = n_heads
        self.head_dim = d_model // n_heads
        self.qkv = nn.Linear(d_model, 3 * d_model, bias=False)
        self.proj = nn.Linear(d_model, d_model, bias=False)

    def forward(self, x):
        B, T, C = x.shape
        q, k, v = self.qkv(x).chunk(3, dim=-1)
        q = q.view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        k = k.view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        v = v.view(B, T, self.n_heads, self.head_dim).transpose(1, 2)
        y = F.scaled_dot_product_attention(q, k, v, is_causal=True)
        return self.proj(y.transpose(1, 2).contiguous().view(B, T, C))


class SwiGLUMLP(nn.Module):
    def __init__(self, d_model: int):
        super().__init__()
        h = int(d_model * 8 / 3)
        h = ((h + 63) // 64) * 64
        self.w12 = nn.Linear(d_model, 2 * h, bias=False)
        self.w3 = nn.Linear(h, d_model, bias=False)

    def forward(self, x):
        u, v = self.w12(x).chunk(2, dim=-1)
        return self.w3(F.silu(u) * v)


class MHCSublayer(nn.Module):
    """Hyper-Connection / mHC sublayer supporting hc, sinkhorn20, newton6, bvn24 with matched step-0 init."""

    def __init__(
        self,
        d_model: int,
        n_streams: int,
        mode: str,
        sublayer: nn.Module,
        s4_flat: torch.Tensor,
        proj_fn=None,
    ):
        super().__init__()
        self.d_model = d_model
        self.n = n_streams
        self.mode = mode
        self.sublayer = sublayer
        self._proj_fn = proj_fn
        self.norm = RMSNorm(d_model)
        self.register_buffer("s4_flat", s4_flat, persistent=False)

        in_dim = n_streams * d_model
        self.phi_pre = nn.Linear(in_dim, n_streams, bias=False)
        self.phi_post = nn.Linear(in_dim, n_streams, bias=False)
        if mode == "hc":
            # Match step-0 effective values of mHC: sigmoid(0)=0.5, 2*sigmoid(0)=1.0
            self.b_pre = nn.Parameter(torch.full((n_streams,), 0.5))
            self.b_post = nn.Parameter(torch.ones(n_streams))
        else:
            self.b_pre = nn.Parameter(torch.zeros(n_streams))
            self.b_post = nn.Parameter(torch.zeros(n_streams))
        self.alpha_pre = nn.Parameter(torch.tensor(0.01))
        self.alpha_post = nn.Parameter(torch.tensor(0.01))
        self.alpha_res = nn.Parameter(torch.tensor(0.01))

        # Matched step-0 mixing matrix across sinkhorn20, newton6, bvn24 (diag = 1/(1+3*e^-4) = 0.9479)
        if mode == "bvn24":
            self.phi_res = nn.Linear(in_dim, 24, bias=False)
            b_init = torch.full((24,), -2.0)
            # In S_4, 1 identity + 5 non-id permutations fix each diagonal entry:
            # (exp(d) + 5) / (exp(d) + 23) = 1 / (1 + 3*exp(-4)) => exp(d) = 6*exp(4) - 5
            b_init[0] = -2.0 + math.log(6.0 * math.exp(4.0) - 5.0)
            self.b_res = nn.Parameter(b_init)
        else:
            self.phi_res = nn.Linear(in_dim, n_streams * n_streams, bias=False)
            if mode == "hc":
                diag_w = 1.0 / (1.0 + 3.0 * math.exp(-4.0))
                off_w = (1.0 - diag_w) / 3.0
                b_init = torch.full((n_streams, n_streams), off_w)
                b_init.fill_diagonal_(diag_w)
            else:
                b_init = torch.full((n_streams, n_streams), -2.0)
                b_init.fill_diagonal_(2.0)
            self.b_res = nn.Parameter(b_init.reshape(-1))

        nn.init.normal_(self.phi_pre.weight, std=0.01)
        nn.init.normal_(self.phi_post.weight, std=0.01)
        nn.init.normal_(self.phi_res.weight, std=0.01)

    def compute_H_res(self, x_flat_norm: torch.Tensor, need_spread: bool = False):
        # Strictly execute projection in IEEE FP32 (prevent autocast BF16 downcast on matmuls!)
        with torch.amp.autocast("cuda", enabled=False):
            raw = self.alpha_res.float() * self.phi_res(x_flat_norm).float() + self.b_res.float()
            spread = (
                float((raw.detach().amax(dim=-1) - raw.detach().amin(dim=-1)).max().item())
                if need_spread
                else 0.0
            )
            if self.mode == "hc":
                return raw.view(*x_flat_norm.shape[:-1], self.n, self.n), spread
            if self.mode == "sinkhorn20":
                H_raw = raw.view(*x_flat_norm.shape[:-1], self.n, self.n)
                fn = self._proj_fn if self._proj_fn is not None else (lambda t: sinkhorn_knopp_eq9(t, steps=20))
                return fn(H_raw), spread
            if self.mode == "newton6":
                H_raw = raw.view(*x_flat_norm.shape[:-1], self.n, self.n)
                fn = self._proj_fn if self._proj_fn is not None else (lambda t: cramer_newton_mhc(t, 6, 1))
                return fn(H_raw), spread
            if self.mode == "bvn24":
                fn = self._proj_fn if self._proj_fn is not None else bvn24_mhc
                return fn(raw, self.s4_flat), spread
            raise ValueError(f"Unknown mode: {self.mode}")

    def forward(self, X: torch.Tensor, telemetry: dict = None) -> torch.Tensor:
        B, T, n, C = X.shape
        x_flat = X.reshape(B, T, n * C)
        x_norm = x_flat * torch.rsqrt(x_flat.float().pow(2).mean(dim=-1, keepdim=True) + 1e-6).to(X.dtype)

        h_pre_raw = self.alpha_pre * self.phi_pre(x_norm) + self.b_pre
        h_post_raw = self.alpha_post * self.phi_post(x_norm) + self.b_post
        if self.mode == "hc":
            h_pre = h_pre_raw.float()
            h_post = h_post_raw.float()
        else:
            h_pre = torch.sigmoid(h_pre_raw.float())
            h_post = 2.0 * torch.sigmoid(h_post_raw.float())

        H_res, spread = self.compute_H_res(x_norm, need_spread=(telemetry is not None))  # (B, T, 4, 4) fp32
        if telemetry is not None:
            # Sample first 256 tokens per batch for exact per-token (non-averaged!) Amax telemetry
            H_tok = H_res.detach().reshape(-1, 4, 4)[:256]
            telemetry["H_layers"].append(H_tok)
            telemetry["max_spread"] = max(telemetry["max_spread"], spread)

        h_in = torch.einsum("btn,btnc->btc", h_pre.to(X.dtype), X)
        f_out = self.sublayer(self.norm(h_in))
        X_res = torch.einsum("btij,btjc->btic", H_res.to(X.dtype), X)
        X_post = h_post.to(X.dtype).unsqueeze(-1) * f_out.unsqueeze(-2)
        return X_res + X_post


class MHCGPT(nn.Module):
    def __init__(
        self,
        vocab_size: int,
        d_model: int,
        n_layers: int,
        n_heads: int,
        max_seq: int,
        mode: str,
        device,
        proj_fn=None,
    ):
        super().__init__()
        self.mode = mode
        self.n_streams = 1 if mode == "resnet" else 4
        self.tok_emb = nn.Embedding(vocab_size, d_model)
        self.pos_emb = nn.Embedding(max_seq, d_model)
        nn.init.normal_(self.tok_emb.weight, std=0.02)
        nn.init.normal_(self.pos_emb.weight, std=0.02)
        s4_flat = build_s4_basis(device)
        res_std = 0.02 / math.sqrt(2.0 * n_layers)
        self.blocks = nn.ModuleList()
        for _ in range(n_layers):
            attn = CausalSelfAttention(d_model, n_heads)
            mlp = SwiGLUMLP(d_model)
            nn.init.normal_(attn.qkv.weight, std=0.02)
            nn.init.normal_(attn.proj.weight, std=res_std)
            nn.init.normal_(mlp.w12.weight, std=0.02)
            nn.init.normal_(mlp.w3.weight, std=res_std)
            if mode == "resnet":
                self.blocks.append(nn.ModuleList([RMSNorm(d_model), attn, RMSNorm(d_model), mlp]))
            else:
                self.blocks.append(
                    nn.ModuleList(
                        [
                            MHCSublayer(d_model, 4, mode, attn, s4_flat, proj_fn=proj_fn),
                            MHCSublayer(d_model, 4, mode, mlp, s4_flat, proj_fn=proj_fn),
                        ]
                    )
                )
        self.ln_f = RMSNorm(d_model)
        self.lm_head = nn.Linear(d_model, vocab_size, bias=False)
        self.lm_head.weight = self.tok_emb.weight

    def forward(self, idx: torch.Tensor, targets: torch.Tensor = None, telemetry: dict = None):
        B, T = idx.shape
        pos = torch.arange(T, device=idx.device)
        x = self.tok_emb(idx) + self.pos_emb(pos)
        if self.mode == "resnet":
            for n1, attn, n2, mlp in self.blocks:
                x = x + attn(n1(x))
                x = x + mlp(n2(x))
        else:
            X = x.unsqueeze(-2).expand(B, T, 4, x.shape[-1]).contiguous()
            for b_attn, b_mlp in self.blocks:
                X = b_attn(X, telemetry=telemetry)
                X = b_mlp(X, telemetry=telemetry)
            x = X.mean(dim=-2)
        logits = self.lm_head(self.ln_f(x))
        loss = F.cross_entropy(logits.view(-1, logits.size(-1)), targets.view(-1)) if targets is not None else None
        return logits, loss


def sha256_file(path: pathlib.Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as fh:
        for chunk in iter(lambda: fh.read(1 << 20), b""):
            h.update(chunk)
    return h.hexdigest()


def download_and_verify_shard(fname: str, dest_dir: pathlib.Path):
    dest = dest_dir / fname
    expected = FINEWEB_SHA256[fname]
    if not (dest.is_file() and dest.stat().st_size > 1_000_000):
        url = f"https://huggingface.co/datasets/kjj0/fineweb10B-gpt2/resolve/{FINEWEB_REV}/{fname}"
        print(f"Downloading {url} ...", flush=True)
        urllib.request.urlretrieve(url, dest)
    actual = sha256_file(dest)
    if actual != expected:
        raise RuntimeError(f"SHA-256 mismatch for {fname}: got {actual}, expected {expected}")
    print(f"Verified SHA-256 for {fname}: {actual}", flush=True)
    return dest, actual


def load_fineweb_bin(path: pathlib.Path) -> torch.Tensor:
    header = np.fromfile(path, dtype=np.int32, count=256)
    assert header[0] == 20240520, f"Unexpected magic {header[0]} in {path}"
    num_tokens = int(header[2])
    tokens = np.fromfile(path, dtype=np.uint16, offset=256 * 4, count=num_tokens)
    return torch.from_numpy(tokens.astype(np.int32))


def load_fineweb_tokens(cache_dir: pathlib.Path):
    cache_dir.mkdir(parents=True, exist_ok=True)
    val_p, val_sha = download_and_verify_shard("fineweb_val_000000.bin", cache_dir)
    tr_p, tr_sha = download_and_verify_shard("fineweb_train_000001.bin", cache_dir)
    tr_tok = load_fineweb_bin(tr_p)
    va_tok = load_fineweb_bin(val_p)
    sha_map = {
        "fineweb_val_000000.bin": val_sha,
        "fineweb_train_000001.bin": tr_sha,
    }
    return tr_tok, va_tok, sha_map


def benchmark_gpu_kernels(device: torch.device, n_mat: int = 32768) -> dict:
    """Isolated CUDA-event microbenchmark of 4x4 projection kernels (forward and forward+backward)."""
    if device.type != "cuda":
        return {}
    torch.manual_seed(20261224)
    s4_flat = build_s4_basis(device)
    H16 = torch.empty((n_mat, 4, 4), device=device, dtype=torch.float32).uniform_(-8.0, 8.0)
    W24 = torch.empty((n_mat, 24), device=device, dtype=torch.float32).uniform_(-8.0, 8.0)
    b4_mask = torch.tensor(
        [[1, 0, 0, 0], [1, 1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]],
        device=device,
        dtype=torch.float32,
    )
    H_adv = torch.where(b4_mask > 0.5, 0.0, -20.0 * math.log(2.0)).unsqueeze(0)

    def time_op(fn, with_bwd: bool, n_iter: int = 15):
        # Warmup
        for _ in range(5):
            out = fn()
            if with_bwd:
                out.square().sum().backward()
        torch.cuda.synchronize()
        times = []
        for _ in range(n_iter):
            ev0 = torch.cuda.Event(enable_timing=True)
            ev1 = torch.cuda.Event(enable_timing=True)
            ev0.record()
            out = fn()
            if with_bwd:
                out.square().sum().backward()
            ev1.record()
            torch.cuda.synchronize()
            times.append(ev0.elapsed_time(ev1))
        return float(statistics.median(times))

    def measure_quality(M: torch.Tensor):
        M_d = M.detach().double()
        fwd_err = (M_d.sum(dim=-1) - 1.0).abs().amax(dim=-1)
        bwd_err = (M_d.sum(dim=-2) - 1.0).abs().amax(dim=-1)
        tot = torch.maximum(fwd_err, bwd_err)
        P = M_d[:4096]
        P2 = P @ P
        P4 = P2 @ P2
        P8 = P4 @ P4
        P16 = P8 @ P8
        P32 = P16 @ P16
        P60 = P32 @ P16 @ P8 @ P4
        b60 = P60.sum(dim=-2).amax(dim=-1)
        return {
            "err_median": float(tot.median().item()),
            "err_p99": float(torch.quantile(tot, 0.99).item()),
            "err_max": float(tot.max().item()),
            "bwd_60layer_p99": float(torch.quantile(b60, 0.99).item()),
            "bwd_60layer_max": float(b60.max().item()),
        }

    out = {"n_matrices": n_mat, "methods": []}
    specs = [
        ("Sinkhorn-20 (mHC)", lambda x: sinkhorn_knopp_eq9(x, 20), H16),
        ("Cramer-Newton-6", lambda x: cramer_newton_mhc(x, 6, 0), H16),
        ("Hybrid-CN6+1", lambda x: cramer_newton_mhc(x, 6, 1), H16),
        ("BvN-24 (0-iter)", lambda x: bvn24_mhc(x, s4_flat), W24),
    ]
    for name, fn, base_x in specs:
        with torch.no_grad():
            M_eval = fn(base_x)
            qual = measure_quality(M_eval)
            fwd_ms = time_op(lambda: fn(base_x), with_bwd=False)
        def fn_bwd():
            x = base_x.detach().requires_grad_(True)
            return fn(x)
        fwd_bwd_ms = time_op(fn_bwd, with_bwd=True)

        # Also benchmark torch.compile (Inductor fused) for fair compiled GPU comparison
        comp_fwd_ms, comp_fwd_bwd_ms = None, None
        try:
            cfn = torch.compile(fn)
            with torch.no_grad():
                comp_fwd_ms = time_op(lambda: cfn(base_x), with_bwd=False)
            def cfn_bwd():
                x = base_x.detach().requires_grad_(True)
                return cfn(x)
            comp_fwd_bwd_ms = time_op(cfn_bwd, with_bwd=True)
        except Exception as exc:
            print(f"  [compile skipped for {name}: {exc}]", flush=True)

        rec = {
            "method": name,
            "fwd_ms_median": fwd_ms,
            "fwd_bwd_ms_median": fwd_bwd_ms,
            "compiled_fwd_ms_median": comp_fwd_ms,
            "compiled_fwd_bwd_ms_median": comp_fwd_bwd_ms,
            **qual,
        }
        out["methods"].append(rec)
        cf_s = f"{comp_fwd_ms:6.3f}" if comp_fwd_ms is not None else "   N/A"
        cfb_s = f"{comp_fwd_bwd_ms:6.3f}" if comp_fwd_bwd_ms is not None else "   N/A"
        print(
            f"[GPU KERNEL {name:18s}] eager fwd={fwd_ms:6.3f} fwd+bwd={fwd_bwd_ms:6.3f} ms | "
            f"compiled fwd={cf_s} fwd+bwd={cfb_s} ms | "
            f"med={qual['err_median']:.2e} | p99={qual['err_p99']:.2e} | 60L_max={qual['bwd_60layer_max']:.4f}",
            flush=True,
        )

    # Adversarial B_4(2^-20) on GPU fp32
    with torch.no_grad():
        sk_adv = sinkhorn_knopp_eq9(H_adv, 20)[0].double()
        cn_adv = cramer_newton_mhc(H_adv, 6, 1)[0].double()
        out["adversarial_b4_20_fp32"] = {
            "sinkhorn20_1layer_bwd": float(sk_adv.sum(dim=0).max().item()),
            "sinkhorn20_60layer_bwd": float(torch.linalg.matrix_power(sk_adv, 60).sum(dim=0).max().item()),
            "hybrid_cn6_1layer_bwd": float(cn_adv.sum(dim=0).max().item()),
            "hybrid_cn6_60layer_bwd": float(torch.linalg.matrix_power(cn_adv, 60).sum(dim=0).max().item()),
        }
    return out


def run_single(
    mode: str,
    seed: int,
    train_toks: torch.Tensor,
    val_toks: torch.Tensor,
    args,
    device: torch.device,
    proj_fn=None,
) -> dict:
    torch.manual_seed(seed)
    if device.type == "cuda":
        torch.cuda.manual_seed_all(seed)

    model = MHCGPT(50304, args.d_model, args.n_layers, args.n_heads, args.seq_len, mode, device, proj_fn=proj_fn).to(device)
    opt = torch.optim.AdamW(model.parameters(), lr=args.lr, betas=(0.9, 0.95), weight_decay=0.1)
    B, T = args.batch_size, args.seq_len
    use_cuda = device.type == "cuda"

    def get_batch(src, step_idx):
        g = torch.Generator().manual_seed(seed * 100000 + step_idx)
        ix = torch.randint(0, len(src) - T - 1, (B,), generator=g)
        x = torch.stack([src[i:i + T] for i in ix]).long().to(device, non_blocking=use_cuda)
        y = torch.stack([src[i + 1:i + T + 1] for i in ix]).long().to(device, non_blocking=use_cuda)
        return x, y

    if use_cuda:
        torch.cuda.synchronize()
    t0 = time.perf_counter()
    train_losses = []
    max_grad_norm = 0.0
    diverged = False
    for step in range(args.steps):
        lr_mult = min(1.0, (step + 1) / max(1, args.warmup))
        if step >= args.warmup:
            prog = (step - args.warmup) / max(1, args.steps - args.warmup)
            lr_mult = 0.1 + 0.45 * (1.0 + math.cos(math.pi * prog))
        for pg in opt.param_groups:
            pg["lr"] = args.lr * lr_mult
        x, y = get_batch(train_toks, step)
        opt.zero_grad(set_to_none=True)
        if use_cuda:
            with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                _, loss = model(x, y)
        else:
            _, loss = model(x, y)
        if not torch.isfinite(loss):
            diverged = True
            break
        loss.backward()
        gn = float(torch.nn.utils.clip_grad_norm_(model.parameters(), 1.0).item())
        if math.isfinite(gn):
            max_grad_norm = max(max_grad_norm, gn)
        opt.step()
        train_losses.append(float(loss.item()))
    if use_cuda:
        torch.cuda.synchronize()
    dt = time.perf_counter() - t0
    tok_per_s = (len(train_losses) * B * T) / max(dt, 1e-9)

    # Evaluate validation loss + exact per-token composite Amax gain across all 2*n_layers sublayers
    model.eval()
    val_losses = []
    telemetry = {"H_layers": [], "max_spread": 0.0}
    with torch.no_grad():
        for vstep in range(args.val_batches):
            vx, vy = get_batch(val_toks, 90000 + vstep)
            tel = telemetry if vstep == 0 else None
            if use_cuda:
                with torch.amp.autocast("cuda", dtype=torch.bfloat16):
                    _, vloss = model(vx, vy, telemetry=tel)
            else:
                _, vloss = model(vx, vy, telemetry=tel)
            val_losses.append(float(vloss.item()))

    max_1l_bwd, comp_fwd_max, comp_bwd_max, max_birk_defect = 1.0, 1.0, 1.0, 0.0
    if telemetry["H_layers"]:
        # Per-token exact (non-averaged) metrics across all 2*n_layers sublayers
        H_list = telemetry["H_layers"]
        n_tok = H_list[0].shape[0]
        prod = torch.eye(4, device=device, dtype=torch.float64).unsqueeze(0).expand(n_tok, 4, 4).clone()
        for H_tok in H_list:
            Hd = H_tok.double()
            b1 = float(Hd.abs().sum(dim=-2).amax().item())
            max_1l_bwd = max(max_1l_bwd, b1)
            r_def = float((Hd.sum(dim=-1) - 1.0).abs().amax().item())
            c_def = float((Hd.sum(dim=-2) - 1.0).abs().amax().item())
            max_birk_defect = max(max_birk_defect, r_def, c_def)
            prod = Hd @ prod
        comp_fwd_max = float(prod.abs().sum(dim=-1).amax().item())
        comp_bwd_max = float(prod.abs().sum(dim=-2).amax().item())

    return {
        "mode": mode,
        "seed": seed,
        "diverged": diverged,
        "steps_completed": len(train_losses),
        "final_val_loss": sum(val_losses) / len(val_losses),
        "final_train_loss": sum(train_losses[-20:]) / max(1, min(20, len(train_losses))),
        "tok_per_s": tok_per_s,
        "wall_s": dt,
        "max_grad_norm": max_grad_norm,
        "max_logit_spread": telemetry["max_spread"],
        "max_1layer_bwd_amax": max_1l_bwd,
        "max_1layer_birkhoff_defect": max_birk_defect,
        "composite_fwd_amax_max": comp_fwd_max,
        "composite_bwd_amax_max": comp_bwd_max,
        "n_sublayers": 2 * args.n_layers,
        "n_params": sum(p.numel() for p in model.parameters()),
    }


def summarize_by_mode(runs: list) -> dict:
    by_mode = {}
    for r in runs:
        by_mode.setdefault(r["mode"], []).append(r)
    summary = {}
    for mode, items in by_mode.items():
        vals = [x["final_val_loss"] for x in items]
        tps = [x["tok_per_s"] for x in items]
        cbwd = [x["composite_bwd_amax_max"] for x in items]
        bdef = [x["max_1layer_birkhoff_defect"] for x in items]
        summary[mode] = {
            "n_seeds": len(items),
            "val_loss_mean": float(statistics.mean(vals)),
            "val_loss_std": float(statistics.stdev(vals)) if len(vals) > 1 else 0.0,
            "tok_per_s_mean": float(statistics.mean(tps)),
            "composite_bwd_amax_max": float(max(cbwd)),
            "max_1layer_birkhoff_defect": float(max(bdef)),
            "n_params": items[0]["n_params"],
            "any_diverged": any(x["diverged"] for x in items),
        }
    return summary


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--steps", type=int, default=800)
    ap.add_argument("--warmup", type=int, default=80)
    ap.add_argument("--batch-size", type=int, default=32)
    ap.add_argument("--seq-len", type=int, default=256)
    ap.add_argument("--d-model", type=int, default=384)
    ap.add_argument("--n-layers", type=int, default=30)
    ap.add_argument("--n-heads", type=int, default=6)
    ap.add_argument("--lr", type=float, default=6e-4)
    ap.add_argument("--val-batches", type=int, default=32)
    ap.add_argument("--seeds", type=int, nargs="+", default=[42, 137, 2026])
    ap.add_argument("--modes", type=str, nargs="+", default=["resnet", "hc", "sinkhorn20", "newton6", "bvn24"])
    ap.add_argument("--cache-dir", type=str, default="/tmp/fineweb_cache")
    ap.add_argument("--out", type=str, default="data/mhc_gpu_blackwell_results.json")
    ap.add_argument("--skip-kernels", action="store_true")
    ap.add_argument("--no-compile-proj", action="store_true")
    args = ap.parse_args()

    device = torch.device("cuda" if torch.cuda.is_available() else "cpu")
    print(f"Device: {torch.cuda.get_device_name(0) if device.type == 'cuda' else 'cpu'} | "
          f"PyTorch {torch.__version__} | sublayers L={2 * args.n_layers}", flush=True)

    kernel_bench = {} if args.skip_kernels else benchmark_gpu_kernels(device, n_mat=32768)

    proj_fns = {}
    if device.type == "cuda" and not args.no_compile_proj:
        proj_fns["sinkhorn20"] = torch.compile(lambda t: sinkhorn_knopp_eq9(t, steps=20))
        proj_fns["newton6"] = torch.compile(lambda t: cramer_newton_mhc(t, newton_steps=6, polish_steps=1))
        proj_fns["bvn24"] = bvn24_mhc  # eager BvN-24 is already 2x faster than compiled (0.278 ms vs 0.486 ms)

    train_toks, val_toks, sha_map = load_fineweb_tokens(pathlib.Path(args.cache_dir))
    runs = []
    for mode in args.modes:
        pfn = proj_fns.get(mode)
        # Warmup compiled projection once outside timed training loop
        if pfn is not None and mode in ("sinkhorn20", "newton6"):
            dummy = torch.zeros((args.batch_size, args.seq_len, 4, 4), device=device, requires_grad=True)
            pfn(dummy).sum().backward()
            torch.cuda.synchronize()
        for seed in args.seeds:
            rec = run_single(mode, seed, train_toks, val_toks, args, device, proj_fn=pfn)
            runs.append(rec)
            print(
                f"[{mode:10s} seed={seed:4d}] val={rec['final_val_loss']:.4f} | "
                f"tok/s={rec['tok_per_s']:7.0f} | 1L_def={rec['max_1layer_birkhoff_defect']:.2e} | "
                f"comp_bwd={rec['composite_bwd_amax_max']:.4f} | spread={rec['max_logit_spread']:.2f} | "
                f"wall={rec['wall_s']:.1f}s",
                flush=True,
            )

    summary = summarize_by_mode(runs)
    print("\n=== 3-SEED MATCHED-LR SUMMARY ===", flush=True)
    for m in args.modes:
        s = summary[m]
        print(
            f"  {m:10s} | val={s['val_loss_mean']:.4f} +/- {s['val_loss_std']:.4f} | "
            f"tok/s={s['tok_per_s_mean']:7.0f} | comp_bwd_max={s['composite_bwd_amax_max']:.4f} | "
            f"1L_def={s['max_1layer_birkhoff_defect']:.2e} | params={s['n_params']:,}",
            flush=True,
        )

    out_obj = {
        "schema_version": "1.1.0",
        "device": torch.cuda.get_device_name(0) if device.type == "cuda" else "cpu",
        "torch_version": torch.__version__,
        "fineweb_revision": FINEWEB_REV,
        "fineweb_sha256": sha_map,
        "config": vars(args),
        "gpu_kernel_benchmark": kernel_bench,
        "summary_by_mode": summary,
        "runs": runs,
    }
    out_p = pathlib.Path(args.out)
    out_p.parent.mkdir(parents=True, exist_ok=True)
    out_p.write_text(json.dumps(out_obj, indent=2), encoding="utf-8")
    print(f"Saved GPU results to {out_p}")


if __name__ == "__main__":
    main()
