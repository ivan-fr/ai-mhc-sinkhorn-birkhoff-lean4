#!/usr/bin/env julia
#=
Independent Pure-Stdlib Zero-Float Julia Verifier for DeepSeek mHC Certificates.
Uses Rational{BigInt} and BigInt exclusively (zero external packages, zero floating-point ops).
=#

function skip_ws(s::String, i::Int)
    n = ncodeunits(s)
    while i <= n && (codeunit(s, i) in (0x20, 0x09, 0x0a, 0x0d))
        i += 1
    end
    return i
end

function parse_json_str(s::String, i::Int)
    @assert codeunit(s, i) == UInt8('"')
    i += 1
    buf = IOBuffer()
    n = ncodeunits(s)
    while i <= n
        c = codeunit(s, i)
        if c == UInt8('"')
            return String(take!(buf)), i + 1
        elseif c == UInt8('\\')
            i += 1
            write(buf, codeunit(s, i))
            i += 1
        else
            write(buf, c)
            i += 1
        end
    end
    error("Unterminated string")
end

function parse_json_val(s::String, i::Int)
    i = skip_ws(s, i)
    c = codeunit(s, i)
    if c == UInt8('{')
        i += 1
        d = Dict{String, Any}()
        i = skip_ws(s, i)
        if codeunit(s, i) == UInt8('}')
            return d, i + 1
        end
        while true
            i = skip_ws(s, i)
            k, i = parse_json_str(s, i)
            i = skip_ws(s, i)
            @assert codeunit(s, i) == UInt8(':')
            v, i = parse_json_val(s, i + 1)
            d[k] = v
            i = skip_ws(s, i)
            if codeunit(s, i) == UInt8(',')
                i += 1
            elseif codeunit(s, i) == UInt8('}')
                return d, i + 1
            else
                error("Malformed JSON object at $i")
            end
        end
    elseif c == UInt8('[')
        i += 1
        arr = Any[]
        i = skip_ws(s, i)
        if codeunit(s, i) == UInt8(']')
            return arr, i + 1
        end
        while true
            v, i = parse_json_val(s, i)
            push!(arr, v)
            i = skip_ws(s, i)
            if codeunit(s, i) == UInt8(',')
                i += 1
            elseif codeunit(s, i) == UInt8(']')
                return arr, i + 1
            else
                error("Malformed JSON array at $i")
            end
        end
    elseif c == UInt8('"')
        return parse_json_str(s, i)
    elseif c == UInt8('-') || (UInt8('0') <= c <= UInt8('9'))
        j = i
        if c == UInt8('-'); j += 1; end
        n = ncodeunits(s)
        while j <= n && (UInt8('0') <= codeunit(s, j) <= UInt8('9'))
            j += 1
        end
        if j <= n && (codeunit(s, j) in (UInt8('.'), UInt8('e'), UInt8('E')))
            error("Floating-point literal rejected in zero-float Julia verifier")
        end
        return parse(BigInt, SubString(s, i, j - 1)), j
    else
        error("Unexpected JSON token at $i")
    end
end

parse_rat(p) = Rational{BigInt}(p[1], p[2])

function decode_bf16_pos(hex_s::String)::Rational{BigInt}
    code = parse(Int, hex_s)
    @assert 0 <= code < 0x7F80
    e = (code >> 7) & 0xFF
    m = code & 0x7F
    if e == 0
        return BigInt(m) // (BigInt(1) << 133)
    elseif e >= 134
        return (BigInt(128 + m) * (BigInt(1) << (e - 134))) // BigInt(1)
    else
        return BigInt(128 + m) // (BigInt(1) << (134 - e))
    end
end

function verify_bf16_rne(x::Rational{BigInt}, hex_s::String)
    code = parse(Int, hex_s)
    v = decode_bf16_pos(hex_s)
    vlo = decode_bf16_pos("0x" * string(code - 1, base=16))
    vhi = decode_bf16_pos("0x" * string(code + 1, base=16))
    if code % 2 == 0
        @assert vlo + v <= 2 * x <= v + vhi
    else
        @assert vlo + v < 2 * x < v + vhi
    end
end

function iv_row_norm4(lo::Matrix{BigInt}, hi::Matrix{BigInt}, D::BigInt)
    nlo = zeros(BigInt, 4, 4)
    nhi = zeros(BigInt, 4, 4)
    for i in 1:4, j in 1:4
        ohi = sum(hi[i, k] for k in 1:4 if k != j)
        olo = sum(lo[i, k] for k in 1:4 if k != j)
        dhi = lo[i, j] + ohi
        dlo = hi[i, j] + olo
        @assert dhi > 0 && dlo > 0
        nlo[i, j] = fld(lo[i, j] * D, dhi)
        nhi[i, j] = cld(hi[i, j] * D, dlo)
    end
    return nlo, nhi
end

function iv_col_norm4(lo::Matrix{BigInt}, hi::Matrix{BigInt}, D::BigInt)
    tlo, thi = iv_row_norm4(Matrix(transpose(lo)), Matrix(transpose(hi)), D)
    return Matrix(transpose(tlo)), Matrix(transpose(thi))
end

function iv_matmul4(alo, ahi, blo, bhi, D::BigInt)
    clo = zeros(BigInt, 4, 4)
    chi = zeros(BigInt, 4, 4)
    for i in 1:4, j in 1:4
        slo = sum(alo[i, k] * blo[k, j] for k in 1:4)
        shi = sum(ahi[i, k] * bhi[k, j] for k in 1:4)
        clo[i, j] = fld(slo, D)
        chi[i, j] = cld(shi, D)
    end
    return clo, chi
end

to_mat4(arr) = [arr[i][j] for i in 1:4, j in 1:4]

function main()
    cert_path = length(ARGS) >= 1 ? ARGS[1] : joinpath(@__DIR__, "..", "..", "data", "mhc_certificates.json")
    raw = read(cert_path, String)
    data, idx = parse_json_val(raw, 1)
    @assert skip_ws(raw, idx) > ncodeunits(raw)

    expected = Set(["schema_version", "paper", "reference_spec", "birkhoff_bushell_exact",
                    "star_exact_lower_bound", "positive_dyadic_witnesses", "hardware_precision",
                    "bvn24_s4_permutations", "dual_newton_3x3_cramer"])
    @assert Set(keys(data)) == expected

    # 1. Birkhoff-Bushell exact ceilings
    for c in data["birkhoff_bushell_exact"]
        n, k, t, m = c["n"], c["kappa"], c["t"], c["exponent_2t_minus_1"]
        @assert n == 4 && m == 2 * t - 1
        ub = parse_rat(c["certified_col_sum_ub"])
        p = (k - 1)^Int(m)
        q = (k + 1)^Int(m)
        a, b = q + p, q - p
        col_ub = (n * a * a) // (a * a + (n - 1) * b * b)
        @assert col_ub <= ub
    end

    # 2. Star O(1/t) lower bound
    st = data["star_exact_lower_bound"]
    M = [Rational{BigInt}((j == 1 || i == j) ? 1 : 0, 1) for i in 1:4, j in 1:4]
    for _ in 1:20
        for j in 1:4; M[:, j] .//= sum(M[:, j]); end
        for i in 1:4; M[i, :] .//= sum(M[i, :]); end
    end
    @assert sum(M[:, 1]) == parse_rat(st["single_layer_col0_exact"])
    dec = parse_rat(st["decay_ratio_exact"])
    @assert M[2, 2] == dec
    comp = 1 + 3 * (1 - dec^60)
    @assert parse_rat(st["composite_60layer_col0_lb"]) < comp

    # 3. Strictly positive 2^64-dyadic witnesses
    D = BigInt(1) << 64
    for c in data["positive_dyadic_witnesses"]["cases"]
        init = to_mat4(c["init_num"])
        @assert all(init .> 0)
        lo, hi = copy(init), copy(init)
        for _ in 1:20
            lo, hi = iv_col_norm4(lo, hi, D)
            lo, hi = iv_row_norm4(lo, hi, D)
        end
        @assert lo == to_mat4(c["b20_lo"]) && hi == to_mat4(c["b20_hi"])
        p2 = iv_matmul4(lo, hi, lo, hi, D)
        p4 = iv_matmul4(p2[1], p2[2], p2[1], p2[2], D)
        p8 = iv_matmul4(p4[1], p4[2], p4[1], p4[2], D)
        p16 = iv_matmul4(p8[1], p8[2], p8[1], p8[2], D)
        p32 = iv_matmul4(p16[1], p16[2], p16[1], p16[2], D)
        p48 = iv_matmul4(p32[1], p32[2], p16[1], p16[2], D)
        p12 = iv_matmul4(p8[1], p8[2], p4[1], p4[2], D)
        p60 = iv_matmul4(p48[1], p48[2], p12[1], p12[2], D)
        @assert p60[1] == to_mat4(c["p60_lo"]) && p60[2] == to_mat4(c["p60_hi"])
        @assert parse_rat(c["col0_1layer_lb"]) < sum(lo[:, 1]) // D
        @assert parse_rat(c["col0_60layer_lb"]) < sum(p60[1][:, 1]) // D
    end

    # 4. Hardware precision counterexamples
    hw = data["hardware_precision"]
    bf = hw["bf16_benign_row_drift"]
    in_v = [decode_bf16_pos(h) for h in bf["in_hex"]]
    @assert in_v == [parse_rat(p) for p in bf["in_exact"]]
    sv = decode_bf16_pos(bf["sum_hex"])
    @assert sv == parse_rat(bf["sum_exact"])
    verify_bf16_rne(sum(in_v), bf["sum_hex"])
    out_v = [decode_bf16_pos(h) for h in bf["out_hex"]]
    @assert out_v == [parse_rat(p) for p in bf["out_exact"]]
    for (xv, oh) in zip(in_v, bf["out_hex"])
        verify_bf16_rne(xv // sv, oh)
    end
    ns = sum(out_v)
    @assert ns == parse_rat(bf["normalized_row_sum_exact"]) && parse_rat(bf["composite_60layer_lb"]) < ns^60

    fp8 = hw["fp8_e4m3fn_delta7_underflow"]
    ts = Rational{BigInt}(0, 1)
    term = Rational{BigInt}(1, 1)
    for k in 0:Int(fp8["taylor_order"])
        if k > 0; term = term * fp8["delta"] // k; end
        ts += term
    end
    @assert ts == parse_rat(fp8["taylor_e7_exact"]) && ts > fp8["taylor_e7_strict_lb"]
    e7_lo = Rational{BigInt}(685, 252)
    e7_hi = Rational{BigInt}(31967, 11760)
    @assert parse_rat(fp8["e_rational_ub"]) >= e7_hi
    @assert parse_rat(fp8["e_rational_ub"])^Int(fp8["delta_survives"]) < fp8["taylor_e7_strict_lb"]

    bseq = hw["bf16_sequential_row_contraction"]
    si = [decode_bf16_pos(h) for h in bseq["in_hex"]]
    ps = bseq["partial_sums_hex"]
    verify_bf16_rne(si[1] + si[2], ps[1])
    verify_bf16_rne(decode_bf16_pos(ps[1]) + si[3], ps[2])
    verify_bf16_rne(decode_bf16_pos(ps[2]) + si[4], ps[3])
    s_seq = decode_bf16_pos(ps[3])
    @assert s_seq == parse_rat(bseq["sum_exact"])
    so = [decode_bf16_pos(h) for h in bseq["out_hex"]]
    for (xv, oh) in zip(si, bseq["out_hex"])
        verify_bf16_rne(xv // s_seq, oh)
    end
    @assert sum(so) == parse_rat(bseq["normalized_row_sum_exact"])
    @assert sum(so)^60 < parse_rat(bseq["composite_60layer_ub"])

    b2 = hw["bf16_sequential_full_matrix_b2"]
    va, vb = decode_bf16_pos("0x3f81"), decode_bf16_pos("0x3f93")
    r2p, r3p = b2["row2_partial_sums_hex"], b2["row3_partial_sums_hex"]
    verify_bf16_rne(vb + vb, r2p[1]); verify_bf16_rne(decode_bf16_pos(r2p[1]) + va, r2p[2]); verify_bf16_rne(decode_bf16_pos(r2p[2]) + vb, r2p[3])
    verify_bf16_rne(vb + vb, r3p[1]); verify_bf16_rne(decode_bf16_pos(r3p[1]) + vb, r3p[2]); verify_bf16_rne(decode_bf16_pos(r3p[2]) + va, r3p[3])
    @assert b2["row_sums_hex"] == [ps[3], ps[3], r2p[3], r3p[3]]
    M_b2 = [Rational{BigInt}(b2["matrix_num_over_1024"][i][j], 1024) for i in 1:4, j in 1:4]
    code_map = Dict(BigInt(231) => "0x3e67", BigInt(233) => "0x3e69", BigInt(264) => "0x3e84", BigInt(266) => "0x3e85")
    for i in 1:4, j in 1:4
        rs_v = decode_bf16_pos(b2["row_sums_hex"][i])
        verify_bf16_rne((i == j ? va : vb) // rs_v, code_map[b2["matrix_num_over_1024"][i][j]])
    end
    P60_b2 = M_b2^60
    fwd60 = maximum(sum(P60_b2[i, :]) for i in 1:4)
    bwd60 = maximum(sum(P60_b2[:, j]) for j in 1:4)
    fb, bb = b2["fwd_60layer_bracket"], b2["bwd_60layer_bracket"]
    @assert (fb[1] // fb[3]) < fwd60 < (fb[2] // fb[3])
    @assert (bb[1] // bb[3]) < bwd60 < (bb[2] // bb[3])

    bfu = hw["bf16_exact_underflow_thresholds"]
    elb = parse_rat(bfu["e_rational_lb"])
    eub = parse_rat(bfu["e_rational_ub"])
    @assert elb <= e7_lo && eub >= e7_hi
    @assert decode_bf16_pos(bfu["ftz_min_normal_hex"]) == Rational{BigInt}(1, BigInt(1) << Int(bfu["ftz_exp2"]))
    @assert decode_bf16_pos(bfu["ieee_min_subnormal_hex"]) == Rational{BigInt}(1, BigInt(1) << (Int(bfu["ieee_flush_exp2"]) - 1))
    @assert elb^Int(bfu["ftz_delta_underflow"]) > (BigInt(1) << Int(bfu["ftz_exp2"]))
    @assert eub^Int(bfu["ftz_delta_survives"]) < (BigInt(1) << Int(bfu["ftz_exp2"]))
    @assert elb^Int(bfu["ieee_delta_underflow"]) > (BigInt(1) << Int(bfu["ieee_flush_exp2"]))
    @assert eub^Int(bfu["ieee_delta_survives"]) < (BigInt(1) << Int(bfu["ieee_flush_exp2"]))

    # 5. BvN-24 S_4 permutations
    perms = data["bvn24_s4_permutations"]
    @assert length(perms) == 24 && length(Set(perms)) == 24
    for p in perms
        @assert sort(p) == [BigInt(0), BigInt(1), BigInt(2), BigInt(3)]
    end

    # 6. Dual-Newton 3x3 Cramer
    dn = data["dual_newton_3x3_cramer"]
    P = [Rational{BigInt}(dn["col_stochastic_P_num"][i][j], dn["col_stochastic_P_den"]) for i in 1:4, j in 1:4]
    for j in 1:4; @assert sum(P[:, j]) == 1; end
    lam = parse_rat(dn["damping_lam"])
    r = [sum(P[i, :]) for i in 1:4]
    g = [r[i] - 1 for i in 1:3]
    h00 = r[1] - sum(P[1, j]^2 for j in 1:4) + lam
    h11 = r[2] - sum(P[2, j]^2 for j in 1:4) + lam
    h22 = r[3] - sum(P[3, j]^2 for j in 1:4) + lam
    h01 = -sum(P[1, j] * P[2, j] for j in 1:4)
    h02 = -sum(P[1, j] * P[3, j] for j in 1:4)
    h12 = -sum(P[2, j] * P[3, j] for j in 1:4)
    c00, c01, c02 = h11 * h22 - h12^2, h02 * h12 - h01 * h22, h01 * h12 - h02 * h11
    c11, c12, c22 = h00 * h22 - h02^2, h01 * h02 - h00 * h12, h00 * h11 - h01^2
    det = h00 * c00 + h01 * c01 + h02 * c02
    @assert det > 0 && det == parse_rat(dn["det_exact"])
    du = [-(c00 * g[1] + c01 * g[2] + c02 * g[3]) // det,
          -(c01 * g[1] + c11 * g[2] + c12 * g[3]) // det,
          -(c02 * g[1] + c12 * g[2] + c22 * g[3]) // det]
    @assert du == [parse_rat(p) for p in dn["step_du_exact"]]
    desc = g[1] * du[1] + g[2] * du[2] + g[3] * du[3]
    @assert desc < 0 && desc == parse_rat(dn["directional_deriv_exact"])

    println("JULIA VERIFIER PASS (zero-float Rational{BigInt}): ", cert_path)
    flush(stdout)
end

main()
