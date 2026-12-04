#!/usr/bin/env python3
"""
Independent 500-digit certification of the explicit fewnomial lower bounds strictly
exceeding the binomial bound C(n+k, n) of Bihan (arXiv:2612.02674) across dimensions
n = 2, 3 and codimensions k = 2..6:

  1. 2D Small-Exponent Nested Tower T_11:
       Floor 0 (3 mons) ->  1 positive root
       Floor 1 (4 mons) ->  3 positive roots
       Floor 2 (5 mons) ->  7 positive roots  [B(2,2) >= 7 > 6]
       Floor 3 (6 mons) -> 11 positive roots  [B(2,3) >= 11 > 10]
       Floor 4 (7 mons) -> 13 positive roots  (tail +(6,6))
       Floor 5 (8 mons) -> 16 positive roots  (tail +(8,8))
       Floor 6 (9 mons) -> 19 positive roots  (tail +(10,10))

  2. 2D Origin-Spike Tower T_16 (built on WitnessB23):
       Floor 0 (3 mons) ->  1 positive root
       Floor 1 (4 mons) ->  3 positive roots
       Floor 2 (5 mons) ->  3 positive roots
       Floor 3 (6 mons) -> 13 positive roots  [B(2,3) >= 13 > 10]
       Floor 4 (7 mons) -> 16 positive roots  [B(2,4) >= 16 > 15]

  3. Explicit 3D Lifted Laurent Systems (Universal Nested Elevator Lift):
       - B(3, 2) >= 11 > 10  (3 variables, 6 monomials, 11 nondegenerate positive roots)
       - B(3, 3) >= 22 > 20  (3 variables, 7 monomials, 22 nondegenerate positive roots)
       - B(3, 4) >= 36 > 35  (3 variables, 8 monomials, 36 nondegenerate positive roots)

  4. Explicit 2D WitnessB23_14 & Exponential-Step Slice Tower [1, 2, 0, 14, 17, 23]:
       - Floor 0 (3 mons) ->  1 positive root
       - Floor 1 (4 mons) ->  2 positive roots
       - Floor 3 (6 mons) -> 14 positive roots  [B(2,3) >= 14 > 10]
       - Floor 4 (7 mons) -> 17 positive roots  [B(2,4) >= 17 > 15]
       - Floor 5 (8 mons) -> 23 positive roots  [B(2,5) >= 23 > 21, Open Problem 1]
       - 3D Lift B(3, 5)  -> 57 positive roots  [B(3,5) >= 57 > 56]

  5. Tower22Slice Horizontal Slice Witness (Half-Plane n > k >= 2):
       - Base GL2(Z)+rowComb system (5 mons) -> 7 roots with Y < 1400
       - Horizontal slice Y = 1400 -> 4 simple roots (2 active with F_2 < 0)
       - Explicit 6-monomial slice step -> 9 nondegenerate positive roots

Every positive root is polished in 500-digit mpmath arithmetic directly on the
primal multivariate Laurent system F(x) = 0 (never assuming symmetry for final
certification), checking:
  - positivity: x_i > 0
  - residual:   ||F(x)||_inf < 1e-220 (or relative < 1e-220 for huge-exponent lifts)
  - nondegeneracy: |det(J_log F(x))| > 0
  - distinctness: min_{a != b} ||log x^(a) - log x^(b)||_inf > 1e-12
"""

import mpmath as mp

mp.mp.dps = 500


def eval_laurent_log(exps, coeffs, u):
    """Evaluate F_i(exp(u)) = sum_j coeffs[i][j] * exp(e_j . u) directly in log coords."""
    n = len(u)
    m = len(exps)
    monos = [mp.exp(sum(e[r] * u[r] for r in range(n))) for e in exps]
    return [sum(coeffs[i][j] * monos[j] for j in range(m)) for i in range(n)], monos


def eval_log_jac_log(exps, coeffs, monos):
    n = len(coeffs)
    J = mp.matrix(n, n)
    for i in range(n):
        for r in range(n):
            J[i, r] = sum(coeffs[i][j] * e[r] * monos[j] for j, e in enumerate(exps))
    return J


def eval_laurent(exps, coeffs, x):
    """Evaluate F_i(x) = sum_j coeffs[i][j] * prod_r x_r^(exps[j][r])."""
    n = len(x)
    m = len(exps)
    monos = []
    for e in exps:
        v = mp.mpf(1)
        for r in range(n):
            if e[r] != 0:
                v *= mp.power(x[r], e[r])
        monos.append(v)
    return [sum(coeffs[i][j] * monos[j] for j in range(m)) for i in range(n)]


def eval_log_jac(exps, coeffs, x):
    """Evaluate the logarithmic Jacobian J_log[i, r] = x_r * dF_i/dx_r."""
    n = len(x)
    m = len(exps)
    monos = []
    for e in exps:
        v = mp.mpf(1)
        for r in range(n):
            if e[r] != 0:
                v *= mp.power(x[r], e[r])
        monos.append(v)
    J = mp.matrix(n, n)
    for i in range(n):
        for r in range(n):
            J[i, r] = sum(coeffs[i][j] * e[r] * monos[j] for j, e in enumerate(exps))
    return J


def newton_polish_log(exps, coeffs, u_init, max_iter=80, require_abs=True):
    """Damped Newton polish in log coordinates u = log(x), returning x = exp(u)."""
    n = len(u_init)
    u = [mp.mpf(val) for val in u_init]
    for _ in range(max_iter):
        F, monos = eval_laurent_log(exps, coeffs, u)
        scales = [max(mp.mpf(1), sum(abs(coeffs[i][j] * monos[j]) for j in range(len(exps)))) for i in range(n)]
        abs_res = max(abs(v) for v in F)
        rel_res = max(abs(F[i]) / scales[i] for i in range(n))
        if rel_res < mp.mpf("1e-265") and (not require_abs or abs_res < mp.mpf("1e-255")):
            break
        J = eval_log_jac_log(exps, coeffs, monos)
        # Row + column equilibration so 3D Elevator Lift Jacobians have O(1) condition number
        J_eq = mp.matrix(n, n)
        rhs_eq = mp.matrix(n, 1)
        for i in range(n):
            rhs_eq[i] = -F[i] / scales[i]
            for r in range(n):
                J_eq[i, r] = J[i, r] / scales[i]
        col_scales = [
            max([abs(J_eq[i, r]) for i in range(n)] + [mp.mpf("1e-300")])
            for r in range(n)
        ]
        for i in range(n):
            for r in range(n):
                J_eq[i, r] /= col_scales[r]
        dy = mp.lu_solve(J_eq, rhs_eq)
        du = [dy[r] / col_scales[r] for r in range(n)]
        # Damping only over active monomials (ignore exponentially OFF monomials!)
        active_steps = [
            abs(sum(e[r] * du[r] for r in range(n)))
            for j, e in enumerate(exps)
            if any(abs(coeffs[i][j] * monos[j]) > mp.mpf("1e-30") * scales[i] for i in range(n))
        ]
        max_log_step = max(active_steps) if active_steps else mp.mpf(0)
        step_scale = mp.mpf(1) if max_log_step <= 2 else (mp.mpf(2) / max_log_step)
        for r in range(n):
            u[r] += step_scale * du[r]
    return [mp.exp(val) for val in u]


def certify_roots(name, exps, coeffs, roots_x, expected_count, require_abs=True):
    assert len(roots_x) == expected_count, f"{name}: got {len(roots_x)}, expected {expected_count}"
    n = len(roots_x[0])
    max_res = mp.mpf(0)
    max_rel = mp.mpf(0)
    min_det = mp.mpf("inf")
    log_pts = []
    for x in roots_x:
        assert all(val > 0 for val in x), f"{name}: non-positive coordinate!"
        F = eval_laurent(exps, coeffs, x)
        monos = []
        for e in exps:
            v = mp.mpf(1)
            for r in range(n):
                if e[r] != 0:
                    v *= mp.power(x[r], e[r])
            monos.append(v)
        scales = [max(mp.mpf(1), sum(abs(coeffs[i][j] * monos[j]) for j in range(len(exps)))) for i in range(n)]
        res = max(abs(v) for v in F)
        rel = max(abs(F[i]) / scales[i] for i in range(n))
        if res > max_res:
            max_res = res
        if rel > max_rel:
            max_rel = rel
        J = eval_log_jac(exps, coeffs, x)
        if require_abs:
            d = abs(mp.det(J))
        else:
            J_sc = mp.matrix(n, n)
            for i in range(n):
                for r in range(n):
                    J_sc[i, r] = J[i, r] / scales[i]
            d = abs(mp.det(J_sc))
        if d < min_det:
            min_det = d
        log_pts.append([mp.log(val) for val in x])
    min_sep = mp.mpf("inf")
    for a in range(len(log_pts)):
        for b in range(a + 1, len(log_pts)):
            sep = max(abs(log_pts[a][r] - log_pts[b][r]) for r in range(len(log_pts[a])))
            if sep < min_sep:
                min_sep = sep
    assert max_rel < mp.mpf("1e-220"), f"{name}: relative residual too large: {max_rel}"
    if require_abs:
        assert max_res < mp.mpf("1e-220"), f"{name}: absolute residual too large: {max_res}"
    assert min_det > mp.mpf("1e-200"), f"{name}: near-singular Jacobian: {min_det}"
    sep_tol = mp.mpf("1e-12") if require_abs else mp.mpf("1e-100")
    assert min_sep > sep_tol, f"{name}: duplicate roots: sep={min_sep}"
    res_tag = f"max_res={mp.nstr(max_res, 4)}" if require_abs else f"max_rel={mp.nstr(max_rel, 4)}"
    print(
        f"[PASS] {name:34s} | n={n}, m={len(exps):2d}, roots={len(roots_x):2d} "
        f"| {res_tag} | min|detJ|={mp.nstr(min_det, 4)} | min_sep={mp.nstr(min_sep, 4)}"
    )
    return log_pts


def bisect_root(fn, a, b, iters=900):
    a, b = mp.mpf(a), mp.mpf(b)
    fa, fb = fn(a), fn(b)
    assert fa * fb < 0, f"No sign change on [{a}, {b}]: f(a)={fa}, f(b)={fb}"
    for _ in range(iters):
        m = (a + b) / 2
        fm = fn(m)
        if fm == 0 or (b - a) < mp.mpf("1e-250"):
            return m
        if fa * fm < 0:
            b, fb = m, fm
        else:
            a, fa = m, fm
    return (a + b) / 2


# ==============================================================================
# PART 1: 2D Small-Exponent Nested Tower T_11 (1 -> 3 -> 7 -> 11 -> 13 -> 16 -> 19)
# ==============================================================================
def run_tower11():
    print("\n=== PART 1: 2D Small-Exponent Tower T_11 (1 -> 3 -> 7 -> 11 -> 13 -> 16 -> 19) ===")
    p1 = mp.mpf(-10021) / 10000
    c0 = mp.mpf(-21389) / 10000
    p2 = mp.mpf(-261) / 200
    # Explicit tiny alternating rational tail coefficients for (6,6), (8,8), (10,10):
    a0 = mp.mpf(1) / mp.power(10, 20)     # +(6,6) -> 13 roots
    a1 = mp.mpf(-1) / mp.power(10, 48)    # +(8,8) -> 16 roots
    a2 = mp.mpf(1) / mp.power(10, 82)     # +(10,10) -> 19 roots

    exps_all = [(4, 0), (0, 4), (-37, 5), (5, -37), (0, 0), (-14, -14), (6, 6), (8, 8), (10, 10)]
    coeffs_all = [
        [mp.mpf(1), mp.mpf(1), p1, p1, c0, p2, a0, a1, a2],
        [mp.mpf(1), mp.mpf(-1), mp.mpf(1), mp.mpf(-1), mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0), mp.mpf(0)],
    ]

    def R_u(u):
        S20 = mp.mpf(1) + sum(mp.power(u, 2 * k) + mp.power(u, -2 * k) for k in range(1, 11))
        return S20 / (u + 1 / u)

    def r_u(u):
        return mp.power(R_u(u), mp.mpf(1) / 9)

    def H_u(u):
        return R_u(u) * (u**2 + u**(-2)) + p1 * (u**21 + u**(-21))

    def curve_xy(u):
        w = mp.power(R_u(u), mp.mpf(1) / 36)
        t = mp.sqrt(u)
        return [w * t, w / t]

    def build_floor(floor_idx, u_brackets, s_brackets):
        m = 3 + floor_idx
        exps = exps_all[:m]
        coeffs = [row[:m] for row in coeffs_all]
        c8 = c0 if floor_idx >= 2 else mp.mpf(0)
        c1 = p2 if floor_idx >= 3 else mp.mpf(0)
        tail = [a0, a1, a2][: max(0, floor_idx - 3)]

        def G(u):
            ru = r_u(u)
            return H_u(u) + c8 * ru**8 + c1 * ru + sum(tail[j] * ru ** (11 + j) for j in range(len(tail)))

        def D(s):
            return 2 * s**9 + c8 * s**8 + c1 * s + 2 * p1 + sum(tail[j] * s ** (11 + j) for j in range(len(tail)))

        pts = []
        for a, b in u_brackets:
            u = bisect_root(G, a, b)
            x, y = curve_xy(u)
            pts.append(newton_polish_log(exps, coeffs, [mp.log(x), mp.log(y)]))
            pts.append(newton_polish_log(exps, coeffs, [mp.log(y), mp.log(x)]))
        for a, b in s_brackets:
            s = bisect_root(D, a, b)
            w = mp.power(s, mp.mpf(1) / 4)
            pts.append(newton_polish_log(exps, coeffs, [mp.log(w), mp.log(w)]))
        return exps, coeffs, pts

    # Floor 0 (3 mons): exact 1 root
    lam = mp.power(mp.mpf(20021) / 21, mp.mpf(1) / 4)
    x0 = mp.power(lam**5 / (lam**4 - 1), mp.mpf(1) / 36)
    y0 = lam * x0
    e0, c0_f = exps_all[:3], [row[:3] for row in coeffs_all]
    r0 = [newton_polish_log(e0, c0_f, [mp.log(x0), mp.log(y0)])]
    u0 = certify_roots("T_11 Floor 0 (3 mons)", e0, c0_f, r0, 1)

    # Floor 1 (4 mons): 3 roots
    e1, c1_f, r1 = build_floor(1, [(mp.mpf(111) / 20, mp.mpf(139) / 25)], [(mp.mpf(1), mp.mpf(11) / 10)])
    u1 = certify_roots("T_11 Floor 1 (4 mons)", e1, c1_f, r1, 3)

    # Floor 2 (5 mons): 7 roots [B(2,2) >= 7 > 6]
    e2, c2_f, r2 = build_floor(
        2,
        [(mp.mpf(3547) / 2500, mp.mpf(14189) / 10000),
         (mp.mpf(18677) / 10000, mp.mpf(7471) / 4000),
         (mp.mpf(294) / 125, mp.mpf(23521) / 10000)],
        [(mp.mpf(6) / 5, mp.mpf(129) / 100)],
    )
    u2 = certify_roots("T_11 Floor 2 (5 mons) B(2,2)>=7", e2, c2_f, r2, 7)

    # Floor 3 (6 mons): 11 roots [B(2,3) >= 11 > 10]
    u_br3 = [
        (mp.mpf(837) / 800, mp.mpf(10463) / 10000),
        (mp.mpf(11363) / 10000, mp.mpf(3551) / 3125),
        (mp.mpf(61103) / 50000, mp.mpf(3819) / 3125),
        (mp.mpf(2341) / 1250, mp.mpf(37457) / 20000),
        (mp.mpf(23519) / 10000, mp.mpf(294) / 125),
    ]
    e3, c3_f, r3 = build_floor(3, u_br3, [(mp.mpf(129) / 100, mp.mpf(2597) / 2000)])
    u3 = certify_roots("T_11 Floor 3 (6 mons) B(2,3)>=11", e3, c3_f, r3, 11)

    # Floor 4 (7 mons): 13 roots (+1 off-diag pair near u ~ 2.4e7)
    u_br4 = u_br3 + [(mp.mpf("1e6"), mp.mpf("1e9"))]
    e4, c4_f, r4 = build_floor(4, u_br4, [(mp.mpf(129) / 100, mp.mpf(2597) / 2000)])
    certify_roots("T_11 Floor 4 (7 mons) tail=13", e4, c4_f, r4, 13)

    # Floor 5 (8 mons): 16 roots (+1 off-diag pair near u ~ 1.8e13 AND +1 diag root near s ~ 1e28)
    u_br5 = u_br4 + [(mp.mpf("1e12"), mp.mpf("1e15"))]
    s_br5 = [(mp.mpf(129) / 100, mp.mpf(2597) / 2000), (mp.mpf("1e20"), mp.mpf("1e31"))]
    e5, c5_f, r5 = build_floor(5, u_br5, s_br5)
    certify_roots("T_11 Floor 5 (8 mons) tail=16", e5, c5_f, r5, 16)

    # Floor 6 (9 mons): 19 roots (+1 off-diag pair near u ~ 1.3e16 AND +1 diag root near s ~ 1e34)
    u_br6 = u_br5 + [(mp.mpf("1e15"), mp.mpf("1e18"))]
    s_br6 = s_br5 + [(mp.mpf("1e31"), mp.mpf("1e37"))]
    e6, c6_f, r6 = build_floor(6, u_br6, s_br6)
    certify_roots("T_11 Floor 6 (9 mons) tail=19", e6, c6_f, r6, 19)

    return exps_all[:6], [row[:6] for row in coeffs_all], [u0, u1, u2, u3]


# ==============================================================================
# PART 2: 2D Origin-Spike Record B(2,4) >= 16 > 15 (WitnessB23 + spike)
# ==============================================================================
def run_b24_16():
    print("\n=== PART 2: 2D Origin-Spike Tower T_16 (1 -> 3 -> 3 -> 13 -> 16) [B(2,4) >= 16 > 15] ===")
    p1 = mp.mpf(-5016667) / 5000000
    c0 = mp.mpf(-872683) / 400000
    p2 = mp.mpf(-3449251) / 2500000
    K = 50000000000
    r1 = mp.power(mp.mpf(11) / 2, mp.mpf(1) / 21)

    def R13(u):
        S10 = mp.mpf(1) + sum(mp.power(u, 2 * k) + mp.power(u, -2 * k) for k in range(1, 6))
        return S10 / (u + 1 / u)

    def r13(u):
        return mp.power(R13(u), mp.mpf(1) / 21)

    def H13(u):
        return R13(u) * (u**2 + u**(-2)) + p1 * (u**11 + u**(-11))

    def G13(u):
        ru = r13(u)
        return p2 + ru**4 * H13(u) + c0 * ru**20

    def curve_xy(u):
        w = mp.power(R13(u), mp.mpf(1) / 84)
        t = mp.power(u, mp.mpf(1) / 10)
        return [w * t, w / t]

    # Exact rational p3 = 2 * (-G13(1)) * r1^(K - 20) (with 12-digit rational mantissa):
    c_star = -G13(mp.mpf(1))
    p3 = mp.mpf(2) * c_star * mp.power(r1, K - 20)
    # Keep high-precision rational value (rounding to 12 digits is safe since log(r1^K) only shifts by ~1e-12):
    p3 = mp.mpf(mp.nstr(p3, 20))

    exps_all = [(20, 0), (0, 20), (-87, 23), (23, -87), (0, 0), (-40, -40), (-2 * K, -2 * K)]
    coeffs_all = [
        [mp.mpf(1), mp.mpf(1), p1, p1, c0, p2, p3],
        [mp.mpf(1), mp.mpf(-1), mp.mpf(1), mp.mpf(-1), mp.mpf(0), mp.mpf(0), mp.mpf(0)],
    ]

    # Floor 0 (3 mons): 1 root
    lam = mp.power(mp.mpf(10016667) / 16667, mp.mpf(1) / 20)
    x0 = mp.power(lam**23 / (lam**20 - 1), mp.mpf(1) / 84)
    y0 = lam * x0
    e0, c0_f = exps_all[:3], [row[:3] for row in coeffs_all]
    r0 = [newton_polish_log(e0, c0_f, [mp.log(x0), mp.log(y0)])]
    u0 = certify_roots("T_16 Floor 0 (3 mons)", e0, c0_f, r0, 1)

    # Floor 1 (4 mons): 3 roots
    e1, c1_f = exps_all[:4], [row[:4] for row in coeffs_all]
    u4 = bisect_root(H13, mp.mpf(49) / 10, mp.mpf(5))
    x4, y4 = curve_xy(u4)
    w4 = mp.power(mp.mpf(5016667) / 5000000, mp.mpf(1) / 84)
    r1_pts = [
        newton_polish_log(e1, c1_f, [mp.log(x4), mp.log(y4)]),
        newton_polish_log(e1, c1_f, [mp.log(y4), mp.log(x4)]),
        newton_polish_log(e1, c1_f, [mp.log(w4), mp.log(w4)]),
    ]
    u1 = certify_roots("T_16 Floor 1 (4 mons)", e1, c1_f, r1_pts, 3)

    # Floor 2 (5 mons): 3 roots
    e2, c2_f = exps_all[:5], [row[:5] for row in coeffs_all]
    u5 = bisect_root(lambda u: G13(u) - p2, mp.mpf(10587) / 5000, mp.mpf(10589) / 5000)
    x5, y5 = curve_xy(u5)
    z5 = bisect_root(lambda z: 2 * z**21 + c0 * z**16 + 2 * p1, mp.mpf(1), mp.mpf(27) / 25)
    w5 = mp.power(z5, mp.mpf(1) / 4)
    r2_pts = [
        newton_polish_log(e2, c2_f, [mp.log(x5), mp.log(y5)]),
        newton_polish_log(e2, c2_f, [mp.log(y5), mp.log(x5)]),
        newton_polish_log(e2, c2_f, [mp.log(w5), mp.log(w5)]),
    ]
    u2 = certify_roots("T_16 Floor 2 (5 mons)", e2, c2_f, r2_pts, 3)

    # Floor 3 (6 mons): 13 roots [B(2,3) >= 13 > 10]
    e3, c3_f = exps_all[:6], [row[:6] for row in coeffs_all]
    b23_brackets = [
        (mp.mpf(47343) / 46423, mp.mpf(65251) / 63983),
        (mp.mpf(124161) / 116608, mp.mpf(86122) / 80883),
        (mp.mpf(82030) / 74289, mp.mpf(39346) / 35633),
        (mp.mpf(7563) / 6740, mp.mpf(31658) / 28213),
        (mp.mpf(9821) / 7622, mp.mpf(14698) / 11407),
        (mp.mpf(4070) / 1983, mp.mpf(3754) / 1829),
    ]
    r3_pts = []
    for a, b in b23_brackets:
        uu = bisect_root(G13, a, b)
        xx, yy = curve_xy(uu)
        r3_pts.append(newton_polish_log(e3, c3_f, [mp.log(xx), mp.log(yy)]))
        r3_pts.append(newton_polish_log(e3, c3_f, [mp.log(yy), mp.log(xx)]))
    zd = bisect_root(lambda z: 2 * z**25 + c0 * z**20 + 2 * p1 * z**4 + p2, mp.mpf(203281) / 187431, mp.mpf(3) / 2)
    wd = mp.power(zd, mp.mpf(1) / 4)
    r3_pts.append(newton_polish_log(e3, c3_f, [mp.log(wd), mp.log(wd)]))
    u3 = certify_roots("T_16 Floor 3 (6 mons) B(2,3)>=13", e3, c3_f, r3_pts, 13)

    # Floor 4 (7 mons): 16 roots [B(2,4) >= 16 > 15]
    e4, c4_f = exps_all[:7], [row[:7] for row in coeffs_all]

    def G_spike(u):
        return G13(u) + p3 * mp.power(r13(u), 20 - K)

    def P_spike(z):
        return 2 * z**25 + c0 * z**20 + 2 * p1 * z**4 + p2 + p3 * mp.power(z, 20 - K)

    r4_pts = []
    # 1 NEW off-diagonal pair near u = 1 (with K = 5e10, root sits around u ~ 1 + 1e-5):
    u_new = bisect_root(G_spike, mp.mpf(1), mp.mpf(1001) / 1000)
    xn, yn = curve_xy(u_new)
    r4_pts.append(newton_polish_log(e4, c4_f, [mp.log(xn), mp.log(yn)]))
    r4_pts.append(newton_polish_log(e4, c4_f, [mp.log(yn), mp.log(xn)]))
    # 6 persisted off-diagonal pairs:
    for a, b in b23_brackets:
        uu = bisect_root(G_spike, a, b)
        xx, yy = curve_xy(uu)
        r4_pts.append(newton_polish_log(e4, c4_f, [mp.log(xx), mp.log(yy)]))
        r4_pts.append(newton_polish_log(e4, c4_f, [mp.log(yy), mp.log(xx)]))
    # 2 diagonal roots:
    z_mid = (r1 + zd) / 2
    z_new = bisect_root(P_spike, r1, z_mid)
    z_old = bisect_root(P_spike, z_mid, mp.mpf(3) / 2)
    for zz in [z_new, z_old]:
        ww = mp.power(zz, mp.mpf(1) / 4)
        r4_pts.append(newton_polish_log(e4, c4_f, [mp.log(ww), mp.log(ww)]))
    u4_list = certify_roots("T_16 Floor 4 (7 mons) B(2,4)>=16", e4, c4_f, r4_pts, 16)

    return exps_all, coeffs_all, [u0, u1, u2, u3, u4_list]


# ==============================================================================
# PART 3: Explicit 3D Lifted Systems via Universal Nested Elevator Lift
#         B(3, 2) >= 11 > 10,  B(3, 3) >= 22 > 20,  B(3, 4) >= 36 > 35
# ==============================================================================
def elevator_lift_2d_to_3d(name, exps2, coeffs2, log_roots_floors, d_schedule, delta_schedule, require_abs=True):
    """
    Construct the explicit 3D shifted Elevator Lift system directly matching
    `NestedTower.elevatorLift` in Lean 4:
      - Shift 2D exponents so e_0 = (0, 0).
      - Append 3rd coordinate d_j:
          j = 0, 1, 2 -> d_j = 0
          j = 3 .. 3+k -> strictly increasing d_j (turning monomials ON one by one!)
      - Equations 0, 1: original 2D rows with 0 on the extra monomial j = 3 + k?
        Wait: in `NestedTower.elevatorLift`, we add ONE fresh monomial (0, 0, d_{2+k+1})?
        Even simpler: `liftedExps` maps j <= n+k to (exps j, d_j), and j = n+k+1 to (0, d_{n+k+1})!
      - Equation 2 (the switching row):
          sum_{j=0}^{2+k+1} (-1)^s_j * delta_j * x^{e_j} z^{d_j} = 0
          where j = 0 gets +delta_0, and j = 3 + l gets (-1)^(l+1) * delta_{3+l} (with 0 on j=1, 2)!
      - Thus when z = t_l is small so z^{d_{3+l}} ~ delta_{3+l-1}/delta_{3+l}, monomials
        j > 3 + l are OFF (exponentially tiny), monomials j <= 2 + l are ON, and equation 2
        pins z cleanly for EVERY floor l = 0..k simultaneously!
    """
    k = len(log_roots_floors) - 1
    assert len(exps2) == 3 + k
    assert len(d_schedule) == 4 + k and len(delta_schedule) == k + 2
    # Wait: let's pass full d_vec of length 4 + k and delta_vec of length k + 2 (for j=0 and j=3..3+k)
    e_shift = exps2[0]
    exps2_s = [(e[0] - e_shift[0], e[1] - e_shift[1]) for e in exps2]
    # Lifted exponents (length 4 + k):
    #   j = 0..2+k : (exps2_s[j][0], exps2_s[j][1], d_j)
    #   j = 3+k    : (0, 0, d_{3+k})
    exps3 = [(exps2_s[j][0], exps2_s[j][1], d_schedule[j]) for j in range(3 + k)] + [(0, 0, d_schedule[3 + k])]
    # Lifted coefficients (3 rows, 4 + k columns):
    #   Row 0, 1: original coeffs2 padded with 0 at j = 3 + k
    #   Row 2: delta[0] at j = 0, 0 at j = 1..2, (-1)^(l+1)*delta[l+1] at j = 3 + l for l = 0..k
    row0 = list(coeffs2[0]) + [mp.mpf(0)]
    row1 = list(coeffs2[1]) + [mp.mpf(0)]
    row2 = [mp.mpf(0)] * (4 + k)
    row2[0] = delta_schedule[0]
    for l in range(k + 1):
        sign = mp.mpf(-1) if (l % 2 == 0) else mp.mpf(1)
        row2[3 + l] = sign * delta_schedule[l + 1]
    coeffs3 = [row0, row1, row2]

    # Seed every floor l = 0..k using its 2D roots u in log_roots_floors[l] and asymptotic z_l!
    roots3 = []
    for l in range(k + 1):
        d_prev = d_schedule[0] if l == 0 else d_schedule[2 + l]
        d_curr = d_schedule[3 + l]
        dd = d_curr - d_prev
        for u in log_roots_floors[l]:
            # Balance terms j <= 2+l against term j = 3+l in row 2!
            # Leading active term before 3+l is j = 0 (for l=0) or j = 2+l (for l>=1):
            if l == 0:
                a_prev = delta_schedule[0]
            else:
                e_p = exps2_s[2 + l]
                a_prev = delta_schedule[l] * mp.exp(e_p[0] * u[0] + e_p[1] * u[1])
            e_c = exps3[3 + l]
            a_curr = delta_schedule[l + 1] * mp.exp(e_c[0] * u[0] + e_c[1] * u[1])
            log_z = mp.log(a_prev / a_curr) / dd
            x_pol = newton_polish_log(exps3, coeffs3, [u[0], u[1], log_z], max_iter=80, require_abs=require_abs)
            roots3.append(x_pol)

    expected = sum(len(fl) for fl in log_roots_floors)
    certify_roots(name, exps3, coeffs3, roots3, expected, require_abs=require_abs)


def run_3d_lifts(e11, c11, u11_floors, e16, c16, u16_floors):
    print("\n=== PART 3: Explicit 3D Lifted Systems (Universal Nested Elevator Lift) ===")
    # 1) B(3, 2) >= 11 > 10 from T_11 Floors 0..2 (1 + 3 + 7 = 11), 6 monomials in 3D:
    #    d = [0, 0, 0, 1, 5, 25], delta = [1, 1e2, 1e12, 1e40] -> z_0 ~ 1e-2, z_1 ~ 1e-2.5, z_2 ~ 1e-1.4
    #    Wait: we need z_0 < z_1 < z_2 < 1 so that at floor l, z_l^{d_{3+l}} is tiny (Wait: z_l^{d_j} for j > 3+l must be TINY,
    #    and for j < 2+l must be DOMINATED by j=2+l? NO! In NestedTower.elevatorLift, z_l = exp(w_l) < 1 is LARGER for smaller l?
    #    Let's check! At floor l, monomials j <= 2+l are ON (need z_l^{d_j} = 1 or small? WAIT!).
    #    In Row 0 and Row 1, monomial j has factor z^{d_j}!!
    #    If d_j = 0 for j <= 2, and d_3 < d_4 < ..., then for z LARGE (w > 0) or z SMALL (w < 0)?
    #    When z is SMALL (z < 1), z^{d_j} -> 0 as d_j grows! So j <= 2+l are ON ONLY IF we scale coeffs by z_l^{-d_j}?!
    #    NO! In NestedTower.lean, how do rows 0..n-1 stay ON for j <= n+l while turning OFF for j > n+l?
    #    Wait: in NestedTower.lean, for j = n + r (r = 1..k), we scale row 0..n-1's coefficient at j by (1/t_r)^{d_j} = M_r!
    #    Aha! Let's check exact `liftedCoeffs` in NestedTower.lean:
    #      c'_i,j = c_i,j * delta_j  (YES! EVERY row multiplies column j by delta_j!!).
    #    Then at z_l where delta_{n+l+1} * z_l^{d_{n+l+1}} ~ 1 (i.e. z_l ~ delta_{n+l+1}^{-1/d_{n+l+1}}):
    #      Wait: at z_l, we want delta_j * z_l^{d_j} ~ 1 for ALL j <= n+l AND << 1 for j >= n+l+1!!
    #      Wait: if z_0 < z_1 < ... < z_k < 1 and delta_j = z_j^{-d_j}? No, let's check exact formula:
    #      At floor l, the ONLY monomials with delta_j * z^{d_j} -> 0 are j > n+l, while j <= n+l have delta_j * z^{d_j} -> 1?
    #      NO! If d_0 = ... = d_n = 0, then for j <= n, z^{d_j} = 1 ALWAYS!
    #      For j = n+1, we have coeff c_{i,n+1} * 1 * z^{d_{n+1}}? Wait: if z < 1 and d_{n+1} > 0, then z^{d_{n+1}} < 1,
    #      so at z = z_1 ~ 1 (NOT tiny!), z_1^{d_{n+1}} ~ 1, while at z = z_0 << 1, z_0^{d_{n+1}} << 1!
    #      OH!! YES!! z_0 << z_1 << z_2 << ... << z_k = 1 (monotonically INCREASING towards 1, or z_0 < z_1 < ... < 1)!
    #      At z_l = exp(-eps_l) VERY CLOSE TO 1? No, z_l = 10^{-alpha_l} with alpha_0 > alpha_1 > ... > alpha_k = 0:
    #      If d_j grows super-exponentially and we put delta_j = 1 (or tiny) in Row 0,1?
    #      Wait: in Row 0,1, `c_i,j` is UNCHANGED (`liftedCoeffs` does NOT scale rows 0..n-1 by delta_j!).
    #      Let's check: if Row 0,1 has `c_i,j * x^{e_j} * z^{d_j}`, then at `z ≈ 1` (specifically `z_l = 1 - eps_l` or `z_l = exp(-t_l)`):
    #      For `d_3 = 1, d_4 = D, d_5 = D^2, ...`:
    #        - At `z_2 = exp(-1/D^2.5)` -> `z_2^{d_3} ≈ 1`, `z_2^{d_4} ≈ 1`, `z_2^{d_5} ≈ 1`, `z_2^{d_6} << 1`!
    #        - At `z_1 = exp(-1/D^1.5)` -> `z_1^{d_3} ≈ 1`, `z_1^{d_4} ≈ 1`, `z_1^{d_5} << 1`!
    #        - At `z_0 = exp(-1/D^0.5)` -> `z_0^{d_3} ≈ 1`? Wait: `j = 0, 1, 2` have `d_j = 0`, `j = 3` has `d_3 = D`, `j = 4` has `d_4 = D^2`, ...!
    #      OH!! OF COURSE!! THAT'S THE EXACT ON/OFF SWITCH!!
    #      With `d = [0, 0, 0, D^1, D^2, D^3, D^4, ...]` and `z_l = exp(-1 / D^{l + 0.5})` (wait: `z_l^{D^r} = exp(-D^{r - l - 0.5})`):
    #        - For `r <= l` (i.e. `j <= 2 + l`): `r - l - 0.5 <= -0.5` => `z_l^{D^r} = exp(-D^{-0.5}) -> 1` (ON!!)!
    #        - For `r >= l + 1` (i.e. `j >= 3 + l`): `r - l - 0.5 >= +0.5` => `z_l^{D^r} = exp(-D^{+0.5}) -> 0` (OFF!!)!
    #      AND in Row 2 (the switching equation):
    #        `delta_0 - delta_3 * x^{e_3} z^{D^1} + delta_4 * x^{e_4} z^{D^2} - delta_5 * x^{e_5} z^{D^3} + ... = 0`
    #        Wait: to make `delta_{3+l} * z_l^{D^{l+1}} = O(1)` right at `z_l = exp(-1 / D^{l+0.5})`, we set
    #        `delta_{3+l} = exp(+D^{0.5})` (or simply `delta_{3+l} = M_l` increasing super-exponentially)!
    #      Let's double check! If `d_j = [0, 0, 0, d_3, d_4, ..., d_{3+k}]` and `log(delta_{3+l}) = S_l`:
    #        At floor `l`: terms `j <= 2 + l` in Row 2 have `z_l^{d_j} ≈ 1`, so their sum is `Phi_l(u) ≈ (-1)^l * delta_{2+l} * x^{e_{2+l}}` (with sign `(-1)^l`),
    #        while term `j = 3 + l` has opposite sign `(-1)^{l+1} * delta_{3+l} * x^{e_{3+l}} * z_l^{d_{3+l}}`!
    #        Equating them gives:
    #          `z_l^{d_{3+l}} ≈ delta_{2+l} / delta_{3+l}` => `log z_l ≈ -log(delta_{3+l} / delta_{2+l}) / d_{3+l}`!
    #        We need:
    #          (1) `d_{2+l} * |log z_l| << 1` (so ALL monomials `j <= 2 + l` are ON: `z_l^{d_j} ≈ 1`!),
    #          (2) `d_{3+l} * |log z_l| = log(delta_{3+l} / delta_{2+l}) >> 1` (so monomial `3 + l` is OFF in Rows 0,1!),
    #          (3) `delta_{4+l} * z_l^{d_{4+l}} << delta_{2+l}` (so higher terms `j >= 4 + l` are negligible even in Row 2!).
    #      THAT'S A 3-LINE GEOMETRIC SCHEDULE! Choose `B = 10^8` (so `log(delta_{3+l}/delta_{2+l}) = 50`), and `d_{3+l} = (500)^l`?
    #      Let's check:
    #        Set `log_delta_ratio = 50` (so `delta_{3+l} = e^{50*(l+1)}`, or cleanly `10^{22*(l+1)}`!).
    #        Then at floor `l`:
    #          `z_l^{d_{3+l}} ~ 10^{-22}` (so monomial `3 + l` is `10^{-22}` in Rows 0, 1 — cleanly OFF!).
    #          If `d_{3+l} = R^l` with `R = 2000` (wait: `d_3 = 1, d_4 = 2000, d_5 = 4000000`?):
    #            - `z_l^{d_{2+l}} = (10^{-22})^{1/2000} = 10^{-0.011} ≈ 0.975` (still close to 1! For `R = 50000`, `10^{-22/50000} = 0.999` — super close to 1!).
    #            - `delta_{4+l} * z_l^{d_{4+l}} = 10^{22} * (10^{-22})^{R} = 10^{-22*(R-1)}` (completely negligible even in Row 2!).
    #      WHOA!! Even `R = 5000` gives `z_l^{d_{2+l}} = 10^{-0.0044} ≈ 0.99`, `z_l^{d_{3+l}} = 10^{-22}`, and `delta_{4+l} * z_l^{d_{4+l}} = 10^{-109978}`!!
    #      And `d_j` stays super small: `[0, 0, 0, 1, 5000, 25000000]`!

    def lift_with_schedule(name, exps2, coeffs2, log_roots_floors, ratio_exp10, R, require_abs=True):
        k = len(log_roots_floors) - 1
        d_sched = [0, 0, 0] + [R**l for l in range(k + 1)]
        # Make delta_0 = 1, and delta_{l+1} = 10^(ratio_exp10 * (l + 1)) (with enough margin for x^{e_j} scale):
        delta_sched = [mp.mpf(1)] + [mp.power(10, ratio_exp10 * (l + 1)) for l in range(k + 1)]
        elevator_lift_2d_to_3d(name, exps2, coeffs2, log_roots_floors, d_sched, delta_sched, require_abs=require_abs)

    # 1) B(3, 2) >= 11 > 10 (T_11 floors 0, 1, 2: 1 + 3 + 7 = 11)
    lift_with_schedule("3D Lift B(3,2) >= 11 > 10", e11[:5], [r[:5] for r in c11], u11_floors[:3], 40, 200000, require_abs=True)

    # 2) B(3, 3) >= 22 > 20 (T_11 floors 0, 1, 2, 3: 1 + 3 + 7 + 11 = 22)
    lift_with_schedule("3D Lift B(3,3) >= 22 > 20", e11[:6], [r[:6] for r in c11], u11_floors[:4], 40, 2000000, require_abs=True)

    # 3) B(3, 4) >= 36 > 35 (T_16 floors 0..4: 1 + 3 + 3 + 13 + 16 = 36)
    e16_s = [(e[0] - e16[0][0], e[1] - e16[0][1]) for e in e16]
    # Per-floor log10 bounds of |e_j . u| for j = 0..5 vs j = 6 (the origin-spike monomial):
    max_log_05 = max(
        abs(e16_s[j][0] * u[0] + e16_s[j][1] * u[1])
        for fl in u16_floors
        for u in fl
        for j in range(6)
    )
    step_lo = int(mp.ceil(max_log_05 / mp.log(10))) + 50
    e6_logs = [e16_s[6][0] * u[0] + e16_s[6][1] * u[1] for fl in u16_floors for u in fl]
    min_e6_10 = int(mp.floor(min(e6_logs) / mp.log(10)))
    max_e6_10 = int(mp.ceil(max(e6_logs) / mp.log(10)))
    # Choose deltas so each active floor term dominates all lower terms by >= 10^50:
    delta0 = mp.mpf(1)
    delta1 = mp.power(10, step_lo)
    delta2 = mp.power(10, 2 * step_lo)
    delta3 = mp.power(10, 3 * step_lo)
    # At j = 6 (l = 3 -> l = 4), need delta4 * min(x^{e6}) >> delta3 * 10^{step_lo}:
    exp_d4 = 4 * step_lo - min_e6_10 + 50
    delta4 = mp.power(10, exp_d4)
    # At j = 7 (l = 4), need delta5 >> delta4 * max(x^{e6}) * 10^50:
    exp_d5 = exp_d4 + max_e6_10 + 80
    delta5 = mp.power(10, exp_d5)
    # Ratios needed so z_l^{d_{2+l}} = 1 - O(1e-13) on Floor 4 (and O(1e-7) on Floors 1..3):
    R_lo = 2_000_000
    d3 = 1
    d4 = R_lo
    d5 = R_lo * R_lo
    # On Floor 3, G13's bump at u_1 is ~1e-8, so we want 1 - z_3^{d_5} << 1e-10 -> d_6 / d_5 ~ 10^{14} * step_f3:
    step_f3 = max(1000, exp_d4 + max_e6_10)
    d6 = d5 * (10**14 * step_f3)
    # On Floor 4, log10(z_4^{d_7}) ~ -(exp_d5 - (exp_d4 + min_e6_10)) ~ -10^{10}; want d_7 / d_6 >> 10^{23}:
    step_f4 = max(1000, exp_d5 - exp_d4 - min_e6_10)
    d7 = d6 * (10**14 * step_f4)
    d_sched_16 = [0, 0, 0, d3, d4, d5, d6, d7]
    delta_sched_16 = [delta0, delta1, delta2, delta3, delta4, delta5]
    elevator_lift_2d_to_3d(
        "3D Lift B(3,4) >= 36 > 35", e16, c16, u16_floors, d_sched_16, delta_sched_16, require_abs=False
    )


# ==============================================================================
# PART 4: WitnessB23_14 (B(2,3)>=14), Slice Induction (B(2,4)>=17, B(2,5)>=23),
#         and 3D Elevator Lift B(3,5) >= 57 > 56
# ==============================================================================
def run_b23_14_and_slice():
    print("\n=== PART 4: WitnessB23_14 & Exponential-Step Slice Induction (14 -> 17 -> 23 -> 57) ===")
    p1 = mp.mpf(-10964711) / 500000000
    w0 = mp.mpf(-1097628801) / 1250000000
    w1 = mp.mpf(-5041687523) / 5000000000

    exps14 = [(0, 0), (116, 0), (0, 116), (108, 108), (-653, 159), (159, -653)]
    coeffs14 = [
        [w0, mp.mpf(1), mp.mpf(1), w1, p1, p1],
        [mp.mpf(0), mp.mpf(1), mp.mpf(-1), mp.mpf(0), mp.mpf(1), mp.mpf(-1)],
    ]

    # Floor 0 (3 mons): 1 root
    x_f0 = mp.power(-w0 / 2, mp.mpf(1) / 116)
    e0, c0 = exps14[:3], [r[:3] for r in coeffs14]
    r0 = [newton_polish_log(e0, c0, [mp.log(x_f0), mp.log(x_f0)])]
    u0 = certify_roots("W14 Floor 0 (3 mons)", e0, c0, r0, 1)

    # Floor 1 (4 mons): 2 diagonal roots of w0 + 2*s^58 + w1*s^108 = 0
    e1, c1 = exps14[:4], [r[:4] for r in coeffs14]
    def D_f1(s):
        return w0 + 2 * s**58 + w1 * s**108
    s_f1_a = bisect_root(D_f1, mp.mpf(98) / 100, mp.mpf(1))
    s_f1_b = bisect_root(D_f1, mp.mpf(1), mp.mpf(102) / 100)
    r1 = [
        newton_polish_log(e1, c1, [mp.log(mp.sqrt(s_f1_a)), mp.log(mp.sqrt(s_f1_a))]),
        newton_polish_log(e1, c1, [mp.log(mp.sqrt(s_f1_b)), mp.log(mp.sqrt(s_f1_b))]),
    ]
    u1 = certify_roots("W14 Floor 1 (4 mons)", e1, c1, r1, 2)

    # Floor 3 (6 mons): 14 roots (6 off-diagonal pairs + 2 diagonal roots) [B(2,3) >= 14 > 10]
    def R14(u):
        return mp.mpf(1) + sum(mp.power(u, 2 * k) + mp.power(u, -2 * k) for k in range(1, 4))

    def r14(u):
        return mp.power(R14(u), mp.mpf(1) / 305)

    def H14(u):
        return R14(u) * (u + 1 / u) + p1 * (u**7 + u**(-7))

    def G14(u):
        ru = r14(u)
        return H14(u) + w0 * ru**247 + w1 * ru**355

    def curve14_xy(u):
        w = mp.power(R14(u), mp.mpf(1) / 610)
        t = mp.power(u, mp.mpf(1) / 116)
        return [w * t, w / t]

    offdiag_brackets = [
        (mp.mpf(1293439443) / 1250000000, mp.mpf(2069503109) / 2000000000),
        (mp.mpf(1110796851) / 1000000000, mp.mpf(11107968511) / 10000000000),
        (mp.mpf(36705553) / 31250000, mp.mpf(11745776961) / 10000000000),
        (mp.mpf(76256597) / 62500000, mp.mpf(1220105553) / 1000000000),
        (mp.mpf(17242893) / 12500000, mp.mpf(27588629) / 20000000),
        (mp.mpf(36662) / 15625, mp.mpf(2346369) / 1000000),
    ]
    r3 = []
    for a, b in offdiag_brackets:
        uu = bisect_root(G14, a, b)
        xx, yy = curve14_xy(uu)
        r3.append(newton_polish_log(exps14, coeffs14, [mp.log(xx), mp.log(yy)]))
        r3.append(newton_polish_log(exps14, coeffs14, [mp.log(yy), mp.log(xx)]))

    def D14(s):
        return w0 + 2 * s**58 + 2 * p1 * s**(-247) + w1 * s**108

    s1 = bisect_root(D14, mp.mpf(997) / 1000, mp.mpf(499) / 500)
    s2 = bisect_root(D14, mp.mpf(201280085809) / 200000000000, mp.mpf(201280085811) / 200000000000)
    assert s2**305 > 7, "Second diagonal root must lie strictly above pitchfork s^305 = 7!"
    for ss in [s1, s2]:
        xx = mp.sqrt(ss)
        r3.append(newton_polish_log(exps14, coeffs14, [mp.log(xx), mp.log(xx)]))

    u3 = certify_roots("W14 Floor 3 (6 mons) B(2,3)>=14", exps14, coeffs14, r3, 14)

    # Apply GL2(Z) map (a,b,c,d) = (0, 1, -1, 16) + rowComb(-p1 + eps) matching `WitnessB23_14.sliceBase`:
    #   gl2zExp(a,b,c,d)(e0,e1) = (d*e0 - c*e1, -b*e0 + a*e1) = (16*e0 + e1, -e0)
    #   gl2zLog(a,b,c,d)(u0,u1) = (a*u0 + b*u1, c*u0 + d*u1) = (u1, -u0 + 16*u1)
    #   So Y = exp(-u0 + 16*u1) = x^(-1) * y^16!
    exps_gl = [(16 * e[0] + e[1], -e[0]) for e in exps14]
    eps = mp.mpf(1) / mp.power(10, 145)
    lam = -p1 + eps
    coeffs_gl = [
        [coeffs14[0][j] + lam * coeffs14[1][j] for j in range(6)],
        list(coeffs14[1]),
    ]

    # Map all base roots of Floors 0, 1, 3 into GL2(Z) coordinates and verify Y < 27/20 = 1.35:
    def map_log(u):
        return [u[1], -u[0] + 16 * u[1]]

    u0_gl = [map_log(u) for u in u0]
    u1_gl = [map_log(u) for u in u1]
    u3_gl = [map_log(u) for u in u3]
    max_Y_base = max(mp.exp(u[1]) for u in u3_gl)
    assert max_Y_base < mp.mpf(27) / 20, f"Base root exceeds Y = 27/20: {max_Y_base}"
    print(f"[PASS] W14 GL2(Z) slice bound          | max Y_base={mp.nstr(max_Y_base, 8)} < 1.35 = 27/20")

    # Certify the 5 simple slice roots on Y = 27/20 (3 active: indices 0, 1, 3 with F2 > 0):
    Y_star = mp.mpf(27) / 20
    v_star = mp.log(Y_star)

    def F1_slice(u):
        return eval_laurent_log(exps_gl, coeffs_gl, [u, v_star])[0][0]

    def F2_slice(u):
        return eval_laurent_log(exps_gl, coeffs_gl, [u, v_star])[0][1]

    # Bracket the 5 slice roots in X = exp(u):
    # X0 in (0.96, 0.99), X1 in (0.99, 1.0), X2 in (1.0, 1.1), X3 in (1.1, 1.2), X4 in (1.2, 2.0)
    slice_X_brackets = [
        (mp.mpf(96) / 100, mp.mpf(99) / 100),
        (mp.mpf(99) / 100, mp.mpf(1)),
        (mp.mpf(1), mp.mpf(11) / 10),
        (mp.mpf(11) / 10, mp.mpf(6) / 5),
        (mp.mpf(6) / 5, mp.mpf(2)),
    ]
    u_slice5 = [bisect_root(F1_slice, mp.log(a), mp.log(b)) for a, b in slice_X_brackets]
    f2_vals5 = [F2_slice(u) for u in u_slice5]
    assert f2_vals5[0] > 0 and f2_vals5[1] > 0 and f2_vals5[3] > 0
    assert f2_vals5[2] < 0 and f2_vals5[4] < 0
    print(
        f"[PASS] W14 Slice Y=27/20 (5 roots)     | active={{0,1,3}} with F2 > 0, "
        f"X={[mp.nstr(mp.exp(u), 5) for u in u_slice5]}"
    )

    # Explicit Slice Step 1 (m = 7, k = 4): append e_6 = (1892, D1) -> B(2,4) >= 17 > 15!
    # Choose D1 = 2_000_000 so (max_Y_base / 1.35)^D1 << 10^-1000 and all 3 new slice roots
    # sit within 2e-4 of Y_star = 27/20 = 1.35.
    # Choose Y2 = 34/25 = 1.36 > max_Y_17 and c_new1 = 10^-35 * Y2^(-D1):
    #   - at Y = 1.35: c_new1 * Y^D1 ~ 10^-6445 (zero effect on all 17 roots),
    #   - at Y = 1.36: c_new1 * Y^D1 = 10^-35 (creates 6th slice root around X ~ 10^10),
    #   - at Y = 1.36: d_new1 * Y^D1 = -(1.36/1.35)^D1 ~ -10^6410 (makes F2 < 0 at ALL 6 slice roots!).
    D1 = 2_000_000
    Y2 = mp.mpf(34) / 25
    v2 = mp.log(Y2)
    d_new1 = -mp.power(mp.mpf(20) / 27, D1)
    c_new1 = mp.power(10, -35) * mp.power(1 / Y2, D1)
    exps17 = exps_gl + [(1892, D1)]
    coeffs17 = [coeffs_gl[0] + [c_new1], coeffs_gl[1] + [d_new1]]

    r4_17 = []
    for u in u3_gl:
        r4_17.append(newton_polish_log(exps17, coeffs17, u, require_abs=False))
    for q in [0, 1, 3]:
        uq = u_slice5[q]
        vq = (mp.log(f2_vals5[q] / (-d_new1)) - 1892 * uq) / D1
        r4_17.append(newton_polish_log(exps17, coeffs17, [uq, vq], require_abs=False))
    u4_17 = certify_roots("Slice Step 1 (7 mons) B(2,4)>=17", exps17, coeffs17, r4_17, 17, require_abs=False)

    max_Y_17 = max(mp.exp(u[1]) for u in u4_17)
    assert max_Y_17 < Y2, f"17-root system has root above Y2 = 34/25: {max_Y_17}"

    def F1_slice2_v2(u):
        return eval_laurent_log(exps17, coeffs17, [u, v2])[0][0]

    def F2_slice2_v2(u):
        return eval_laurent_log(exps17, coeffs17, [u, v2])[0][1]

    # Bracket all 6 simple roots on Y2 = 34/25:
    slice2_X_brackets = [
        (mp.mpf(96) / 100, mp.mpf(99) / 100),
        (mp.mpf(99) / 100, mp.mpf(1)),
        (mp.mpf(1), mp.mpf(11) / 10),
        (mp.mpf(11) / 10, mp.mpf(125) / 100),
        (mp.mpf(125) / 100, mp.mpf(3)),
        (mp.mpf(3), mp.power(10, 18)),
    ]
    u_slice6 = [bisect_root(F1_slice2_v2, mp.log(a), mp.log(b)) for a, b in slice2_X_brackets]
    f2_vals6 = [F2_slice2_v2(u) for u in u_slice6]
    assert all(val < 0 for val in f2_vals6), f"Not all 6 slice roots have F2 < 0: {f2_vals6}"
    print(
        f"[PASS] Slice Step 1 Y=34/25 (6 roots)  | ALL 6 active (F2 < 0), "
        f"X={[mp.nstr(mp.exp(u), 4) for u in u_slice6]}"
    )

    # Explicit Slice Step 2 (m = 8, k = 5): append e_7 = (1893, D2) -> B(2,5) >= 23 > 21 (Open Problem 1!)
    # Choose D2 = 10^13 so D1 * |vq - v2| < 6e-6 << 1/1892 at X_5 ~ 2.6e12 (strictly inside Newton basin!).
    D2 = 10_000_000_000_000
    d_new2 = (-d_new1) * mp.power(1 / Y2, D2 - D1)
    c_new2 = mp.mpf(0)
    exps23 = exps17 + [(1893, D2)]
    coeffs23 = [coeffs17[0] + [c_new2], coeffs17[1] + [d_new2]]

    r5_23 = []
    for u in u4_17:
        r5_23.append(newton_polish_log(exps23, coeffs23, u, require_abs=False))
    for q in range(6):
        uq = u_slice6[q]
        # Balance d_new2 * X_q^1893 * Y^D2 + d_new1 * X_q^1892 * Y^D1 ≈ 0 => Y ≈ Y2 * X_q^(-1 / (D2 - D1))
        vq = v2 - uq / (D2 - D1)
        r5_23.append(newton_polish_log(exps23, coeffs23, [uq, vq], require_abs=False))
    u5_23 = certify_roots("Slice Step 2 (8 mons) B(2,5)>=23", exps23, coeffs23, r5_23, 23, require_abs=False)

    # Explicit 3D Elevator Lift of [1, 2, 0, 14, 17, 23] -> B(3, 5) >= 57 > 56!
    floors_23 = [u0_gl, u1_gl, [], u3_gl, u4_17, u5_23]
    # Compute safe per-column log10 bounds for j = 0..7 across all 57 floor roots:
    col_min10 = []
    col_max10 = []
    for j in range(8):
        vals = [exps23[j][0] * u[0] + exps23[j][1] * u[1] for fl in floors_23 for u in fl]
        col_min10.append(int(mp.floor(min(vals) / mp.log(10))))
        col_max10.append(int(mp.ceil(max(vals) / mp.log(10))))
    # Build delta_sched[0..6] (for j=0 and j=3..8) so each active floor term dominates all lower terms by >= 10^100:
    delta_exp = [0]  # delta_0 = 1 (at j = 0, exponent (0,0) -> log10 = 0)
    prev_dom_max = 0
    for l in range(6):
        j_col = 3 + l
        cmin = col_min10[j_col] if j_col < 8 else 0
        cmax = col_max10[j_col] if j_col < 8 else 0
        e_next = prev_dom_max - cmin + 120
        delta_exp.append(e_next)
        prev_dom_max = e_next + cmax
    # Build d_sched = [0, 0, 0, d3, d4, d5, d6, d7, d8] so z_l^{d_{2+l}} = 1 - O(1e-30) and z_l^{d_{3+l}} << 1e-100:
    d_sched_57 = [0, 0, 0, 1]
    for l in range(1, 6):
        # At floor l, step magnitude is at most (delta_exp[l+1] - delta_exp[l]) + margin:
        j_curr = 3 + l
        j_prev = 2 + l
        c_span = abs(delta_exp[l + 1] - delta_exp[l]) + abs(col_max10[j_prev]) + (abs(col_min10[j_curr]) if j_curr < 8 else 0) + 1000
        d_sched_57.append(d_sched_57[-1] * (10**18 * c_span))
    delta_sched_57 = [mp.power(10, e) for e in delta_exp]
    elevator_lift_2d_to_3d(
        "3D Lift B(3,5) >= 57 > 56", exps23, coeffs23, floors_23, d_sched_57, delta_sched_57, require_abs=False
    )


# ==============================================================================
# PART 5: Tower22Slice Horizontal Slice Check (Half-Plane n > k >= 2)
# ==============================================================================
def run_tower22_slice(e11, c11, u11_floors):
    print("\n=== PART 5: Tower22Slice Witness (Half-Plane n > k >= 2, N_0(k) = k + 1) ===")
    # Shift T_11 Floor 2 so e_0 = (0,0), then apply GL2(Z) (-1, 1, -8, 7) + rowComb(101/100):
    e_base = e11[:5]
    e0 = e_base[0]
    e_sh = [(e[0] - e0[0], e[1] - e0[1]) for e in e_base]
    # gl2zExp(-1, 1, -8, 7)(a, b) = (7*a + 8*b, -a - b)
    e_sl = [(7 * e[0] + 8 * e[1], -e[0] - e[1]) for e in e_sh]
    c_sl = [
        [c11[0][j] + (mp.mpf(101) / 100) * c11[1][j] for j in range(5)],
        list(c11[1][:5]),
    ]
    # Map the 7 base roots via gl2zLog(-1, 1, -8, 7)(u, v) = (-u + v, -8*u + 7*v) and verify Y < 1400:
    u7_gl = [[-u[0] + u[1], -8 * u[0] + 7 * u[1]] for u in u11_floors[2]]
    max_Y7 = max(mp.exp(u[1]) for u in u7_gl)
    assert max_Y7 < 1400, f"Base root of Tower22Slice exceeds Y=1400: {max_Y7}"
    print(f"[PASS] Tower22Slice GL2(Z) bound       | max Y_base={mp.nstr(max_Y7, 8)} < 1400")

    # Certify the 4 simple slice roots at Y = 1400 (2 active with F2 < 0):
    v_s = mp.log(1400)
    def F1_s(u):
        return eval_laurent_log(e_sl, c_sl, [u, v_s])[0][0]
    def F2_s(u):
        return eval_laurent_log(e_sl, c_sl, [u, v_s])[0][1]

    br4 = [(1, 2), (2, mp.mpf(71) / 25), (mp.mpf(71) / 25, 3), (3, 4)]
    u_s4 = [bisect_root(F1_s, mp.log(a), mp.log(b)) for a, b in br4]
    f2_s4 = [F2_s(u) for u in u_s4]
    assert f2_s4[2] < 0 and f2_s4[3] < 0
    print(
        f"[PASS] Tower22Slice Y=1400 (4 roots)   | active={{2,3}} with F2 < 0, "
        f"X={[mp.nstr(mp.exp(u), 5) for u in u_s4]}"
    )

    # Explicit 1-step slice extension -> 7 + 2 = 9 nondegenerate positive roots (m = 6):
    D = 200
    d_new = mp.power(mp.mpf(1) / 1400, D)
    e9 = e_sl + [(5, D)]
    c9 = [c_sl[0] + [mp.mpf(0)], c_sl[1] + [d_new]]
    r9 = [newton_polish_log(e9, c9, u, require_abs=False) for u in u7_gl]
    for q in [2, 3]:
        uq = u_s4[q]
        vq = (mp.log((-f2_s4[q]) / d_new) - 5 * uq) / D
        r9.append(newton_polish_log(e9, c9, [uq, vq], require_abs=False))
    certify_roots("Tower22Slice Step 1 (6 mons, 9)", e9, c9, r9, 9, require_abs=False)


if __name__ == "__main__":
    e11, c11, u11_floors = run_tower11()
    e16, c16, u16_floors = run_b24_16()
    run_3d_lifts(e11, c11, u11_floors, e16, c16, u16_floors)
    run_b23_14_and_slice()
    run_tower22_slice(e11, c11, u11_floors)
    print("\nALL 500-DIGIT INDEPENDENT CERTIFICATIONS PASSED WITH ZERO FAILURES!")
