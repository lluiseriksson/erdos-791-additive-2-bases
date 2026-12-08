"""Pure exact-Q continuum verifier for Erdos Problem #791 (alpha <= 227/500 = 0.4540).

ZERO FLOATS, ZERO ast.Div, ZERO ast.Pow, ZERO math/numpy/scipy.
All transcendental functions (pi, cos, sin, exp), 2-domain Fourier Minkowski hulls,
algebraic Parabola-Tangent SOS pinnings, 1D diagonal bounds, and 2D adaptive
triangulated continuum bounds are certified in exact arbitrary-precision integer
and Fraction arithmetic.
"""

import ast
import hashlib
import json
import os
import sys
from fractions import Fraction
from multiprocessing import Pool

# Exact integer scales (no ast.Pow!)
S = 1000000000000                       # 10^12 output interval scale
P = 1000000000000000000000000           # 10^24 internal transcendental scale
P_TO_S = 1000000000000                  # P // S = 10^12


def isqrt(n):
    """Exact integer floor square root: r*r <= n < (r+1)*(r+1)."""
    if n < 0:
        raise ValueError("isqrt of negative integer")
    if n == 0:
        return 0
    x = 1 << ((n.bit_length() + 1) >> 1)
    while True:
        y = (x + n // x) >> 1
        if y >= x:
            assert x * x <= n and (x + 1) * (x + 1) > n
            return x
        x = y


def ceil_div(a, b):
    """Exact ceil(a / b) for integers a, b with b > 0."""
    assert b > 0
    return -((-a) // b)


def floor_div(a, b):
    """Exact floor(a / b) for integers a, b with b > 0."""
    assert b > 0
    return a // b


# ---------------------------------------------------------------------------
# 1. Exact scaled-integer directed-rounding interval arithmetic (scale S)
#    Pair (lo, hi) represents real x with lo <= S * x <= hi.
# ---------------------------------------------------------------------------

def iv_frac(num, den):
    if den < 0:
        num = -num
        den = -den
    assert den > 0
    return (floor_div(num * S, den), ceil_div(num * S, den))


def iv_from_F(fr):
    return iv_frac(fr.numerator, fr.denominator)


def iv_int(n):
    v = n * S
    return (v, v)


def iv_add(a, b):
    return (a[0] + b[0], a[1] + b[1])


def iv_sub(a, b):
    return (a[0] - b[1], a[1] - b[0])


def iv_neg(a):
    return (-a[1], -a[0])


def iv_mul(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    pmin = p1
    if p2 < pmin:
        pmin = p2
    if p3 < pmin:
        pmin = p3
    if p4 < pmin:
        pmin = p4
    pmax = p1
    if p2 > pmax:
        pmax = p2
    if p3 > pmax:
        pmax = p3
    if p4 > pmax:
        pmax = p4
    return (floor_div(pmin, S), ceil_div(pmax, S))


def iv_mul_q(a, num, den):
    if den < 0:
        num = -num
        den = -den
    assert den > 0
    if num >= 0:
        return (floor_div(a[0] * num, den), ceil_div(a[1] * num, den))
    return (floor_div(a[1] * num, den), ceil_div(a[0] * num, den))


def iv_sq(a):
    if a[0] >= 0:
        return (floor_div(a[0] * a[0], S), ceil_div(a[1] * a[1], S))
    if a[1] <= 0:
        return (floor_div(a[1] * a[1], S), ceil_div(a[0] * a[0], S))
    m = -a[0] if -a[0] > a[1] else a[1]
    return (0, ceil_div(m * m, S))


def iv_div(a, b):
    assert b[0] > 0
    q1 = floor_div(a[0] * S, b[0])
    q2 = floor_div(a[0] * S, b[1])
    q3 = floor_div(a[1] * S, b[0])
    q4 = floor_div(a[1] * S, b[1])
    r1 = ceil_div(a[0] * S, b[0])
    r2 = ceil_div(a[0] * S, b[1])
    r3 = ceil_div(a[1] * S, b[0])
    r4 = ceil_div(a[1] * S, b[1])
    lo = min(q1, q2, q3, q4)
    hi = max(r1, r2, r3, r4)
    return (lo, hi)


def iv_sqrt(a):
    assert a[0] >= 0
    lo = isqrt(a[0] * S)
    r = isqrt(a[1] * S)
    hi = r if r * r == a[1] * S else r + 1
    return (lo, hi)


def iv_abs_max(a):
    m0 = -a[0] if a[0] < 0 else a[0]
    m1 = -a[1] if a[1] < 0 else a[1]
    return m0 if m0 >= m1 else m1


def iv_union(a, b):
    return (a[0] if a[0] < b[0] else b[0], a[1] if a[1] > b[1] else b[1])


# ---------------------------------------------------------------------------
# 2. Exact certified transcendental enclosures at internal precision P = 10^24
# ---------------------------------------------------------------------------

def _arctan_inv_P(q, pairs):
    """Certified enclosure [lo, hi] for P * arctan(1/q) via alternating series."""
    # arctan(1/q) = sum_{k=0}^inf (-1)^k / ((2k+1) * q^(2k+1))
    # Even partial sum (ends +) is strict UPPER bound; odd partial sum (ends -) is strict LOWER bound.
    q2 = q * q
    # Track exact bounds on P / q^(2k+1)
    lo_sum = 0
    hi_sum = 0
    denom = q
    for k in range(2 * pairs):
        term_lo = floor_div(P, (2 * k + 1) * denom)
        term_hi = ceil_div(P, (2 * k + 1) * denom)
        if k % 2 == 0:
            lo_sum += term_lo
            hi_sum += term_hi
        else:
            lo_sum -= term_hi
            hi_sum -= term_lo
        denom *= q2
    # After 2*pairs terms (last index 2*pairs - 1 is ODD), exact sum is STRICTLY ABOVE true partial sum,
    # Wait: last term subtracted was negative => exact alternating sum S_exact satisfies
    # S_{2*pairs - 1} < S_exact < S_{2*pairs - 1} + next_positive_term!
    next_hi = ceil_div(P, (4 * pairs + 1) * denom)
    return (lo_sum, hi_sum + next_hi)


def compute_pi_P():
    """Machin's formula: pi = 16*arctan(1/5) - 4*arctan(1/239)."""
    a5_lo, a5_hi = _arctan_inv_P(5, 22)
    a239_lo, a239_hi = _arctan_inv_P(239, 10)
    pi_lo = 16 * a5_lo - 4 * a239_hi
    pi_hi = 16 * a5_hi - 4 * a239_lo
    assert pi_lo < pi_hi
    return (pi_lo, pi_hi)


PI_P = compute_pi_P()
TWO_PI_P = (2 * PI_P[0], 2 * PI_P[1])
HALF_PI_P = (floor_div(PI_P[0], 2), ceil_div(PI_P[1], 2))

PI_IV = (floor_div(PI_P[0], P_TO_S), ceil_div(PI_P[1], P_TO_S))
TWO_PI_IV = (floor_div(TWO_PI_P[0], P_TO_S), ceil_div(TWO_PI_P[1], P_TO_S))
HALF_PI_IV = (floor_div(HALF_PI_P[0], P_TO_S), ceil_div(HALF_PI_P[1], P_TO_S))

# Sanity check against known digits of pi: 3.14159265358979323846...
assert PI_IV[0] == 3141592653589 and PI_IV[1] == 3141592653590


def _mul_P(a, b):
    p1 = a[0] * b[0]
    p2 = a[0] * b[1]
    p3 = a[1] * b[0]
    p4 = a[1] * b[1]
    return (floor_div(min(p1, p2, p3, p4), P), ceil_div(max(p1, p2, p3, p4), P))


def _cos_small_P(r_lo, r_hi):
    """Certified P-scaled enclosure of cos(r) for 0 <= r_lo <= r_hi <= 2*P.
    Since r <= 2, r^(2k)/(2k)! strictly decreases for all k >= 1 and alternates.
    """
    assert 0 <= r_lo <= r_hi <= 2 * P
    # By monotonicity: cos is strictly decreasing on [0, pi], so on [r_lo, r_hi] subset [0, 2]:
    # cos(r_hi) <= cos(r) <= cos(r_lo).
    def eval_pt(r):
        # Alternating Taylor: sum_{k=0}^{2*M-1} (-1)^k r^(2k) / (2k)!
        # After odd index 2*M-1 (negative term), true value lies in [S_{2M-1}, S_{2M-1} + term_{2M}].
        M = 14
        r2_lo = floor_div(r * r, P)
        r2_hi = ceil_div(r * r, P)
        t_lo = P
        t_hi = P
        s_lo = P
        s_hi = P
        for k in range(1, 2 * M):
            d = (2 * k - 1) * (2 * k)
            # term_k = term_{k-1} * r^2 / d
            nt_lo = floor_div(t_lo * r2_lo, P * d)
            nt_hi = ceil_div(t_hi * r2_hi, P * d)
            t_lo, t_hi = nt_lo, nt_hi
            if k % 2 == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
        # Next term k = 2*M (positive)
        d = (4 * M - 1) * (4 * M)
        rem_hi = ceil_div(t_hi * r2_hi, P * d)
        return (s_lo, s_hi + rem_hi)

    c_at_hi = eval_pt(r_hi)
    c_at_lo = eval_pt(r_lo)
    lo = c_at_hi[0]
    hi = c_at_lo[1]
    if lo < -P:
        lo = -P
    if hi > P:
        hi = P
    return (lo, hi)


_COS_PT_CACHE = {}
_EXP_PT_CACHE = {}


def cos_pt_iv(x_S):
    """Certified S-scaled enclosure of cos(x) for exact x = x_S / S."""
    cached = _COS_PT_CACHE.get(x_S)
    if cached is not None:
        return cached
    # Convert to P-scale: x_P = x_S * P_TO_S
    xp = x_S * P_TO_S
    # Reduce modulo 2*pi using nearest integer q
    pi2_mid = (TWO_PI_P[0] + TWO_PI_P[1]) >> 1
    q = (xp + (pi2_mid >> 1)) // pi2_mid
    # Residual r = xp - q * 2*pi lies in [r_lo, r_hi]
    if q >= 0:
        r_lo = xp - q * TWO_PI_P[1]
        r_hi = xp - q * TWO_PI_P[0]
    else:
        r_lo = xp - q * TWO_PI_P[0]
        r_hi = xp - q * TWO_PI_P[1]
    # Take |r| since cos is even: [a_lo, a_hi] subset [0, pi + eps]
    if r_lo >= 0:
        a_lo, a_hi = r_lo, r_hi
    elif r_hi <= 0:
        a_lo, a_hi = -r_hi, -r_lo
    else:
        a_lo = 0
        a_hi = -r_lo if -r_lo > r_hi else r_hi
    # If a_hi <= 2*P, evaluate directly; if a_lo >= P, shift by pi: cos(a) = -cos(pi - a)
    if a_hi <= 2 * P:
        res_P = _cos_small_P(a_lo, a_hi)
    elif a_lo >= P:
        # b = pi - a lies in [PI_P[0] - a_hi, PI_P[1] - a_lo]
        b_lo = PI_P[0] - a_hi
        b_hi = PI_P[1] - a_lo
        # Take |b| since cos(pi - a) = cos(|pi - a|)
        if b_lo >= 0:
            ab_lo, ab_hi = b_lo, b_hi
        elif b_hi <= 0:
            ab_lo, ab_hi = -b_hi, -b_lo
        else:
            ab_lo = 0
            ab_hi = -b_lo if -b_lo > b_hi else b_hi
        assert ab_hi <= 2 * P
        c_neg = _cos_small_P(ab_lo, ab_hi)
        res_P = (-c_neg[1], -c_neg[0])
    else:
        # Should never happen for a single point (width of [a_lo, a_hi] << 10^-6)
        return (-S, S)
    lo = floor_div(res_P[0], P_TO_S)
    hi = ceil_div(res_P[1], P_TO_S)
    if lo < -S:
        lo = -S
    if hi > S:
        hi = S
    res = (lo, hi)
    if len(_COS_PT_CACHE) < 200000:
        _COS_PT_CACHE[x_S] = res
    return res


def cos_iv(ang):
    """Exact sharp S-scaled enclosure of cos(theta) for theta in [ang[0]/S, ang[1]/S]."""
    alo, ahi = ang
    w = ahi - alo
    if w <= 100000:
        # Exact MVT fast-path: |cos'(t)| = |sin(t)| <= 1 everywhere!
        c1 = cos_pt_iv(alo)
        lo = c1[0] - w
        hi = c1[1] + w
        if lo < -S:
            lo = -S
        if hi > S:
            hi = S
        return (lo, hi)
    if w >= TWO_PI_IV[0]:
        return (-S, S)
    c1 = cos_pt_iv(alo)
    c2 = cos_pt_iv(ahi)
    lo = c1[0] if c1[0] < c2[0] else c2[0]
    hi = c1[1] if c1[1] > c2[1] else c2[1]
    # Check if any integer multiple n*pi can lie in [alo, ahi]
    # n*PI_lo <= ahi and n*PI_hi >= alo
    n_min = floor_div(alo, PI_IV[1] if alo >= 0 else PI_IV[0]) - 1
    n_max = ceil_div(ahi, PI_IV[0] if ahi >= 0 else PI_IV[1]) + 1
    for n in range(n_min, n_max + 1):
        if n >= 0:
            m_lo = n * PI_IV[0]
            m_hi = n * PI_IV[1]
        else:
            m_lo = n * PI_IV[1]
            m_hi = n * PI_IV[0]
        if m_hi >= alo and m_lo <= ahi:
            if n % 2 == 0:
                hi = S
            else:
                lo = -S
    return (lo, hi)


def sin_iv(ang):
    """Exact sharp S-scaled enclosure of sin(theta) = cos(theta - pi/2)."""
    return cos_iv((ang[0] - HALF_PI_IV[1], ang[1] - HALF_PI_IV[0]))


def exp_neg_pt_iv(x_S):
    """Certified S-scaled enclosure of exp(-x) for exact x = x_S / S >= 0."""
    assert x_S >= 0
    if x_S == 0:
        return (S, S)
    cached = _EXP_PT_CACHE.get(x_S)
    if cached is not None:
        return cached
    # Halve x until r = x / 2^k <= 1
    k = 0
    r_num = x_S
    r_den = S
    while r_num > r_den:
        r_den <<= 1
        k += 1
    # r in (0, 1]; compute P * r as exact interval [r_lo, r_hi]
    r_lo = floor_div(r_num * P, r_den)
    r_hi = ceil_div(r_num * P, r_den)
    # Alternating Taylor on [0, 1]: exp(-r) = sum_{j=0}^{2*M-1} (-1)^j r^j / j!
    M = 12
    # Evaluate lower bound at r_hi and upper bound at r_lo (exp(-r) is decreasing)
    def eval_pt(rp):
        t_lo = P
        t_hi = P
        s_lo = P
        s_hi = P
        for j in range(1, 2 * M):
            nt_lo = floor_div(t_lo * rp, P * j)
            nt_hi = ceil_div(t_hi * rp, P * j)
            t_lo, t_hi = nt_lo, nt_hi
            if j % 2 == 0:
                s_lo += t_lo
                s_hi += t_hi
            else:
                s_lo -= t_hi
                s_hi -= t_lo
        rem_hi = ceil_div(t_hi * rp, P * (2 * M))
        return (s_lo, s_hi + rem_hi)

    e_lo = eval_pt(r_hi)[0]
    e_hi = eval_pt(r_lo)[1]
    if e_lo < 0:
        e_lo = 0
    # Square k times: (exp(-x/2^k))^(2^k) = exp(-x)
    cur = (e_lo, e_hi)
    for _ in range(k):
        cur = (floor_div(cur[0] * cur[0], P), ceil_div(cur[1] * cur[1], P))
    res = (floor_div(cur[0], P_TO_S), ceil_div(cur[1], P_TO_S))
    if len(_EXP_PT_CACHE) < 200000:
        _EXP_PT_CACHE[x_S] = res
    return res


def exp_neg_iv(x_iv):
    """Certified S-scaled enclosure of exp(-x) for x in [x_iv[0]/S, x_iv[1]/S] >= 0."""
    assert x_iv[0] >= 0
    lo = exp_neg_pt_iv(x_iv[1])[0]
    hi = exp_neg_pt_iv(x_iv[0])[1]
    return (lo, hi)


def u_iv_from_un(un):
    """Exact S-scaled interval for u = un * pi / 4."""
    return (floor_div(un * PI_P[0], 4 * P_TO_S), ceil_div(un * PI_P[1], 4 * P_TO_S))


# ---------------------------------------------------------------------------
# 3. Exact 2-Domain Fourier Minkowski Hull + Parabola-Tangent SOS Pinning
# ---------------------------------------------------------------------------

def _outer_arc_vertices(a0_iv, a1_iv, n_seg):
    """Return finite list of S-scaled interval points (x_iv, y_iv) whose convex hull
    PROVABLY contains the circular arc {e^{i*phi} : phi in [a0_iv[0]/S, a1_iv[1]/S]}.
    """
    alo = a0_iv[0]
    ahi = a1_iv[1]
    span = ahi - alo
    if span >= TWO_PI_IV[0]:
        # Full unit circle enclosed by regular M-gon circumscribed around unit disk
        M = 128
        # Tangent intersection at angle phi_j = 2*pi*j/M has radius 1 / cos(pi/M)
        half_step = (floor_div(PI_IV[0], M), ceil_div(PI_IV[1], M))
        c_half = cos_iv(half_step)
        assert c_half[0] > 0
        sec_iv = iv_div((S, S), c_half)
        verts = []
        for j in range(M):
            ang = (floor_div(j * TWO_PI_IV[0], M), ceil_div(j * TWO_PI_IV[1], M))
            verts.append((iv_mul(sec_iv, cos_iv(ang)), iv_mul(sec_iv, sin_iv(ang))))
        return verts

    # Subdivide [alo, ahi] into n_seg equal intervals; ensure each step < pi/2
    assert span <= n_seg * HALF_PI_IV[0]
    verts = []
    for j in range(n_seg + 1):
        # Exact endpoint beta_j = alo + j*(ahi - alo)/n_seg
        bj = (alo + floor_div(j * span, n_seg), alo + ceil_div(j * span, n_seg))
        verts.append((cos_iv(bj), sin_iv(bj)))
        if j < n_seg:
            bj1 = (alo + floor_div((j + 1) * span, n_seg), alo + ceil_div((j + 1) * span, n_seg))
            mid = (floor_div(bj[0] + bj1[0], 2), ceil_div(bj[1] + bj1[1], 2))
            half_d = (0, ceil_div(bj1[1] - bj[0], 2))
            c_hd = cos_iv(half_d)
            assert c_hd[0] > 0
            sec_iv = iv_div((S, S), c_hd)
            verts.append((iv_mul(sec_iv, cos_iv(mid)), iv_mul(sec_iv, sin_iv(mid))))
    return verts


def _intersect_lines(hp1, hp2):
    """Exact Fraction intersection of p1*a + q1*b = h1 and p2*a + q2*b = h2 (zero bit-length growth!)."""
    p1, q1, h1 = hp1
    p2, q2, h2 = hp2
    det = p1 * q2 - q1 * p2
    assert det != 0
    a = Fraction(h1 * q2 - h2 * q1, det)
    b = Fraction(p1 * h2 - p2 * h1, det)
    return (a, b)


def _clip_polygon_halfplane(poly_edges, hp_new):
    """Exact Fraction Sutherland-Hodgman clip of convex polygon represented as list of
    (vertex_pt, edge_hp) pairs, where edge i goes from poly_edges[i][0] to poly_edges[i+1][0]
    along supporting line poly_edges[i][1] = (p, q, h).
    Every newly created vertex is solved directly from the 2x2 original half-plane lines!
    """
    if not poly_edges:
        return []
    px, py, h = hp_new
    n = len(poly_edges)
    vals = [px * pt[0] + py * pt[1] - h for (pt, _) in poly_edges]
    if all(v <= 0 for v in vals):
        return poly_edges
    if all(v > 0 for v in vals):
        return []
    out = []
    for i in range(n):
        ptA, edge_hp = poly_edges[i]
        ptB, _ = poly_edges[(i + 1) % n]
        vA = vals[i]
        vB = vals[(i + 1) % n]
        inA = (vA <= 0)
        inB = (vB <= 0)
        if inA and inB:
            out.append((ptA, edge_hp))
        elif inA and not inB:
            out.append((ptA, edge_hp))
            inter = _intersect_lines(edge_hp, hp_new)
            out.append((inter, hp_new))
        elif not inA and inB:
            inter = _intersect_lines(edge_hp, hp_new)
            out.append((inter, edge_hp))
    # Deduplicate consecutive identical vertices (keeping the outgoing edge's hp)
    clean = []
    for item in out:
        if clean and clean[-1][0] == item[0]:
            clean[-1] = item
        else:
            clean.append(item)
    if len(clean) > 1 and clean[0][0] == clean[-1][0]:
        clean.pop()
    return clean


def _frac_sqrt_lo(fr):
    """Exact Fraction lower bound <= sqrt(fr) for fr >= 0 with denominator S."""
    assert fr >= 0
    if fr == 0:
        return Fraction(0)
    # floor(S * sqrt(num / den)) = isqrt(num * S * S // den)
    val = floor_div(fr.numerator * S * S, fr.denominator)
    r = isqrt(val)
    return Fraction(r, S)


def _frac_sqrt_hi(fr):
    """Exact Fraction upper bound >= sqrt(fr) for fr >= 0 with denominator S."""
    assert fr >= 0
    if fr == 0:
        return Fraction(0)
    val = ceil_div(fr.numerator * S * S, fr.denominator)
    r = isqrt(val)
    if r * r < val:
        r += 1
    return Fraction(r, S)


def certify_fourier_box(un, c_F, eps_F, th_lo_F, th_hi_F):
    """Compute and PROVABLY CERTIFY exact Fraction bounds:
        C_min <= Re(w) <= C_max,  S_min <= Im(w) <= S_max,  L2 <= |w|^2 <= U2
    for w = int_0^1 e^{i u x} dmu(x), u = un * pi / 4, over ALL theta in [th_lo_F, th_hi_F].
    Uses exact Sutherland-Hodgman rational outer polygon + algebraic Parabola-Tangent SOS!
    """
    u_iv = u_iv_from_un(un)
    two_u_iv = (2 * u_iv[0], 2 * u_iv[1])

    # I_u = (sin(u)/u, (1 - cos(u))/u)
    Iu_re_iv = iv_div(sin_iv(u_iv), u_iv)
    Iu_im_iv = iv_div(iv_sub((S, S), cos_iv(u_iv)), u_iv)
    cIu_re_iv = iv_mul_q(Iu_re_iv, c_F.numerator, c_F.denominator)
    cIu_im_iv = iv_mul_q(Iu_im_iv, c_F.numerator, c_F.denominator)

    # Outer polygon vertices for Gamma(0, u) and Gamma(u, 2u)
    n_seg = 96 if un <= 4 else 128
    V0 = _outer_arc_vertices((0, 0), u_iv, n_seg)
    V1 = _outer_arc_vertices(u_iv, two_u_iv, n_seg)

    # Exact compact integer support directions D_j = (px, py) around circle (scale D=10000, N_dir=120)
    D_DIR = 10000
    N_dir = 120
    dirs = []
    for j in range(N_dir):
        ang = (floor_div(j * TWO_PI_IV[0], N_dir), ceil_div(j * TWO_PI_IV[1], N_dir))
        px = floor_div(cos_iv(ang)[0] * D_DIR, S)
        py = floor_div(sin_iv(ang)[0] * D_DIR, S)
        if px == 0 and py == 0:
            px = D_DIR
        dirs.append((px, py))

    # Start with trivially valid bounding box [-2, 2] x [-2, 2] (|z| <= 1 always)
    # Edges in CCW order: bottom (0,-1,2), right (1,0,2), top (0,1,2), left (-1,0,2)
    poly_edges = [
        ((Fraction(-2), Fraction(-2)), (0, -1, Fraction(2))),
        ((Fraction(2), Fraction(-2)), (1, 0, Fraction(2))),
        ((Fraction(2), Fraction(2)), (0, 1, Fraction(2))),
        ((Fraction(-2), Fraction(2)), (-1, 0, Fraction(2))),
    ]

    thetas = (th_lo_F, th_hi_F)
    eps0_list = [(Fraction(1) - th) * eps_F for th in thetas]
    eps1_list = [th * eps_F for th in thetas]

    def dot_upper_S(px, py, x_iv, y_iv):
        # Upper bound on S * (px * x + py * y) as exact integer
        ux = px * (x_iv[1] if px >= 0 else x_iv[0])
        uy = py * (y_iv[1] if py >= 0 else y_iv[0])
        return ux + uy

    # For each integer direction (px, py), compute certified upper bound h_j on px*a + py*b
    # Rounded UP to denominator Q_H = 1000000 (keeps all 2x2 line intersections tiny!)
    Q_H = 1000000
    for (px, py) in dirs:
        d_cIu = Fraction(dot_upper_S(px, py, cIu_re_iv, cIu_im_iv), S)
        m0 = max(dot_upper_S(px, py, xv, yv) for (xv, yv) in V0)
        m1 = max(dot_upper_S(px, py, xv, yv) for (xv, yv) in V1)
        m0_F = Fraction(m0, S)
        m1_F = Fraction(m1, S)
        h_j = None
        for e0, e1 in zip(eps0_list, eps1_list):
            tot = d_cIu + e0 * m0_F + e1 * m1_F
            if h_j is None or tot > h_j:
                h_j = tot
        # Round h_j UP to denominator Q_H (strictly weakens half-plane -> 100% sound outer hull!)
        h_ceil = Fraction(ceil_div(h_j.numerator * Q_H, h_j.denominator), Q_H)
        assert h_ceil >= h_j
        poly_edges = _clip_polygon_halfplane(poly_edges, (px, py, h_ceil))
        assert len(poly_edges) >= 3

    poly = [pt for (pt, _) in poly_edges]

    # 1. Exact U2 = min(1, max_k sqrt(a_k^2 + b_k^2)) via convexity of a^2 + b^2
    max_r2 = Fraction(0)
    for (ak, bk) in poly:
        r2 = ak * ak + bk * bk
        if r2 > max_r2:
            max_r2 = r2
    U2 = _frac_sqrt_hi(max_r2)
    if U2 > Fraction(1):
        U2 = Fraction(1)
    # Verify U2^2 >= a_k^2 + b_k^2 (unless capped at 1, since |w|^2 <= 1 trivially)
    if U2 < Fraction(1):
        for (ak, bk) in poly:
            assert ak * ak + bk * bk <= U2 * U2

    # 2. Exact L2 via linear support lower bound: for unit-ish d with |d|^2 <= 1, |z| >= d . z
    L2 = Fraction(0)
    for (px, py) in dirs:
        # Exact upper bound on sqrt(px^2 + py^2)
        norm_hi = _frac_sqrt_hi(Fraction(px * px + py * py, 1))
        dx = Fraction(px, 1) * Fraction(1, norm_hi)
        dy = Fraction(py, 1) * Fraction(1, norm_hi)
        assert dx * dx + dy * dy <= Fraction(1)
        min_proj = None
        for (ak, bk) in poly:
            pr = dx * ak + dy * bk
            if min_proj is None or pr < min_proj:
                min_proj = pr
        if min_proj > L2:
            L2 = min_proj

    U = _frac_sqrt_hi(U2)
    if un > 4 or L2 == 0:
        S_min_triv = Fraction(0) if un <= 4 else -U
        return (-U, U, S_min_triv, U, L2, U2)

    # 3. For u <= pi (un <= 4): S = int sin(u*x) dmu >= 0 ALWAYS!
    #    Certify tight C_min, C_max, S_min, S_max using Algebraic Parabola-Tangent SOS!
    b_min = min(bk for (_, bk) in poly)
    b_max = max(bk for (_, bk) in poly)

    # Helper: exact C^2 and S^2 vertex extrema on poly (for initial guess ONLY; every bound is
    # then CERTIFIED algebraically via exact parabola / tangent SOS check over ALL vertices!)
    c_sq_vals = []
    s_sq_vals = []
    for (ak, bk) in poly:
        rk_hi = _frac_sqrt_hi(ak * ak + bk * bk)
        rk_lo = _frac_sqrt_lo(ak * ak + bk * bk)
        c_sq_hi = Fraction(1, 2) * (rk_hi + ak)
        c_sq_lo = Fraction(1, 2) * (rk_lo + ak)
        s_sq_hi = Fraction(1, 2) * (rk_hi - ak)
        s_sq_lo = Fraction(1, 2) * (rk_lo - ak)
        c_sq_vals.append((c_sq_lo if c_sq_lo > 0 else Fraction(0), c_sq_hi if c_sq_hi > 0 else Fraction(0), ak, bk))
        s_sq_vals.append((s_sq_lo if s_sq_lo > 0 else Fraction(0), s_sq_hi if s_sq_hi > 0 else Fraction(0), ak, bk))

    # --- Certify C_max (upper bound on C) ---
    if b_max < 0:
        # 2*C*S = b < 0 and S >= 0 => C < 0! Try to certify C <= -M < 0 via tangent SOS
        # Start from min vertex |C|
        min_csq_entry = min(c_sq_vals, key=lambda t: t[0])
        M_cand = _frac_sqrt_lo(min_csq_entry[0])
        b0 = min_csq_entry[3]
        # Shrink M slightly until tangent line certifies 4*M^2*a + 2*b0*b >= 4*M^4 + b0^2 on all vertices
        C_max = Fraction(0)
        for step in range(20):
            M_try = M_cand - Fraction(step, 20000)
            if M_try <= 0:
                break
            M2 = M_try * M_try
            rhs = 4 * M2 * M2 + b0 * b0
            if all(4 * M2 * ak + 2 * b0 * bk >= rhs for (ak, bk) in poly):
                C_max = -M_try
                break
    else:
        max_csq = max(t[1] for t in c_sq_vals)
        C_max = _frac_sqrt_hi(max_csq)
        # Verify convex parabola identity: 4*M^2*a + b^2 <= 4*M^4 on ALL vertices
        while True:
            M2 = C_max * C_max
            rhs = 4 * M2 * M2
            if all(4 * M2 * ak + bk * bk <= rhs for (ak, bk) in poly):
                break
            C_max += Fraction(1, 100000)

    # --- Certify C_min (lower bound on C) ---
    if b_min > 0:
        # 2*C*S = b > 0 and S >= 0 => C > 0 and S > 0!
        # Find tightest certified M > 0 using tangent line at each candidate b0
        min_csq_entry = min(c_sq_vals, key=lambda t: t[0])
        M_base = _frac_sqrt_lo(min_csq_entry[0])
        b0 = min_csq_entry[3]
        C_min = Fraction(0)
        # Binary search for tightest certified M in [0, M_base] with denominator 10^6
        lo_m = 0
        hi_m = floor_div(M_base.numerator * 1000000, M_base.denominator)
        while lo_m < hi_m:
            mid_m = (lo_m + hi_m + 1) >> 1
            M_try = Fraction(mid_m, 1000000)
            M2 = M_try * M_try
            rhs = 4 * M2 * M2 + b0 * b0
            if all(4 * M2 * ak + 2 * b0 * bk >= rhs for (ak, bk) in poly):
                lo_m = mid_m
            else:
                hi_m = mid_m - 1
        C_min = Fraction(lo_m, 1000000)
        if C_min > 0:
            M2 = C_min * C_min
            assert all(4 * M2 * ak + 2 * b0 * bk >= 4 * M2 * M2 + b0 * b0 for (ak, bk) in poly)
    elif un <= 2:
        # u <= pi/2 => cos(u*x) >= 0 on [0, 1] => C >= 0
        C_min = Fraction(0)
    else:
        # Prove |C| <= K via 4*K^2*a + b^2 <= 4*K^4 => C >= -K
        max_csq = max(t[1] for t in c_sq_vals)
        K_neg = _frac_sqrt_hi(max_csq)
        while True:
            K2 = K_neg * K_neg
            if all(4 * K2 * ak + bk * bk <= 4 * K2 * K2 for (ak, bk) in poly):
                break
            K_neg += Fraction(1, 100000)
        C_min = -K_neg

    # --- Certify S_max (upper bound on S >= 0) ---
    max_ssq = max(t[1] for t in s_sq_vals)
    S_max = _frac_sqrt_hi(max_ssq)
    while True:
        M2 = S_max * S_max
        rhs = 4 * M2 * M2
        if all(-4 * M2 * ak + bk * bk <= rhs for (ak, bk) in poly):
            break
        S_max += Fraction(1, 100000)

    # --- Certify S_min (lower bound on S >= 0) ---
    min_ssq_entry = min(s_sq_vals, key=lambda t: t[0])
    M_base = _frac_sqrt_lo(min_ssq_entry[0])
    b0 = min_ssq_entry[3]
    lo_m = 0
    hi_m = floor_div(M_base.numerator * 1000000, M_base.denominator)
    while lo_m < hi_m:
        mid_m = (lo_m + hi_m + 1) >> 1
        M_try = Fraction(mid_m, 1000000)
        M2 = M_try * M_try
        rhs = 4 * M2 * M2 + b0 * b0
        if all(-4 * M2 * ak + 2 * b0 * bk >= rhs for (ak, bk) in poly):
            lo_m = mid_m
        else:
            hi_m = mid_m - 1
    S_min = Fraction(lo_m, 1000000)
    if S_min > 0:
        M2 = S_min * S_min
        assert all(-4 * M2 * ak + 2 * b0 * bk >= 4 * M2 * M2 + b0 * b0 for (ak, bk) in poly)

    return (C_min, C_max, S_min, S_max, L2, U2)


# ---------------------------------------------------------------------------
# 4. Exact Ramp & Laplace Lower/Upper Bounds
# ---------------------------------------------------------------------------

def certify_ramp_lb_iv(k_r, c_F, eps1_hi_F):
    """Exact certified S-scaled lower bound on int_0^1 max(0, 1 - x/tau) dmu(x)
    where tau = k_r / 16, using F(x) >= max(sqrt(c*x), 1_{x >= 1/2}*(1 - sqrt(eps1_hi))).
    By Tonelli/Fubini: int_0^1 max(0, 1 - x/tau) dmu(x) = (1/tau) * int_0^tau F(x) dx.
    """
    tau = Fraction(k_r, 16)
    c_iv = iv_from_F(c_F)
    sqrt_c = iv_sqrt(c_iv)
    eps1_hi_iv = iv_from_F(eps1_hi_F)
    sqrt_e1 = iv_sqrt(eps1_hi_iv)
    # Lower bound on Fhalf = 1 - sqrt(eps1_hi)
    Fhalf_lo = S - sqrt_e1[1]
    if Fhalf_lo < 0:
        Fhalf_lo = 0

    # Baseline valid everywhere: int_0^tau sqrt(c*x) dx = (2/3) * sqrt(c) * tau^(3/2)
    def sqrt_cx_int(a_F, b_F):
        # Exact lower bound on int_{a_F}^{b_F} sqrt(c*x) dx = (2/3)*sqrt(c)*(b^(3/2) - a^(3/2))
        b_iv = iv_from_F(b_F)
        a_iv = iv_from_F(a_F)
        b32 = iv_mul(b_iv, iv_sqrt(b_iv))
        a32 = iv_mul(a_iv, iv_sqrt(a_iv))
        diff = iv_sub(b32, a32)
        prod = iv_mul(sqrt_c, diff)
        return iv_mul_q(prod, 2, 3)

    base_int = sqrt_cx_int(Fraction(0), tau)
    best_int_lo = base_int[0]

    # When tau > 1/2, we can split at ANY deterministic cut b_cut in [1/2, tau]
    # since F(x) >= sqrt(c*x) on [0, 1/2], F(x) >= Fhalf_lo/S on [1/2, b_cut],
    # and F(x) >= sqrt(c*x) on [b_cut, tau]!
    if tau > Fraction(1, 2) and Fhalf_lo > 0:
        # Optimal crossover is x_star = Fhalf^2 / c; pick rational b_cut close to min(tau, x_star)
        Fhalf_F = Fraction(Fhalf_lo, S)
        x_star_F = (Fhalf_F * Fhalf_F) * Fraction(c_F.denominator, c_F.numerator)
        if x_star_F > Fraction(1, 2):
            b_cut = tau if tau < x_star_F else x_star_F
            # Round b_cut to clean denominator 10000 inside [1/2, tau]
            bc_num = floor_div(b_cut.numerator * 10000, b_cut.denominator)
            b_cut = Fraction(bc_num, 10000)
            if b_cut < Fraction(1, 2):
                b_cut = Fraction(1, 2)
            if b_cut > tau:
                b_cut = tau
            part1 = sqrt_cx_int(Fraction(0), Fraction(1, 2))
            part2 = iv_mul_q((Fhalf_lo, Fhalf_lo), (b_cut - Fraction(1, 2)).numerator, (b_cut - Fraction(1, 2)).denominator)
            part3 = sqrt_cx_int(b_cut, tau) if tau > b_cut else (0, 0)
            tot_lo = part1[0] + part2[0] + part3[0]
            if tot_lo > best_int_lo:
                best_int_lo = tot_lo

    # Divide by tau = k_r / 16 => multiply by 16 / k_r
    return floor_div(best_int_lo * 16, k_r)


def certify_laplace_bounds_iv(s, c_F, eps0_lo_F, eps0_hi_F, eps1_lo_F, eps1_hi_F):
    """Certified S-scaled bounds (Lmin_lo, Lmax_hi, ie_iv) for Laplace exponent s in {1,2,4,8}."""
    es = exp_neg_pt_iv(s * S)
    e2s = exp_neg_pt_iv(2 * s * S)
    # ie = c * (1 - exp(-s)) / s
    one_minus_es = iv_sub((S, S), es)
    ie_iv = iv_mul_q(one_minus_es, c_F.numerator, c_F.denominator * s)

    # Lower bound on L(s)^2 = ie + int_{[0,1]} e^{-st} dr0 + int_{(1,2]} e^{-st} dr1
    # >= ie + e^{-s} eps0 + e^{-2s} eps1.
    # Since e^{-s} > e^{-2s} and eps0 + eps1 = eps = constant, minimizing over theta in [th_lo, th_hi]
    # puts MAX mass in eps1 (theta = th_hi -> eps0 = eps0_lo, eps1 = eps1_hi)!
    t0_lo = iv_mul_q(es, eps0_lo_F.numerator, eps0_lo_F.denominator)
    t1_lo = iv_mul_q(e2s, eps1_hi_F.numerator, eps1_hi_F.denominator)
    L2_lo = ie_iv[0] + t0_lo[0] + t1_lo[0]
    if L2_lo < 0:
        L2_lo = 0
    Lmin_lo = iv_sqrt((L2_lo, L2_lo))[0]

    # Upper bound on L(s)^2 <= ie + 1 * eps0 + e^{-s} * eps1.
    # Maximizing puts MAX mass in eps0 (theta = th_lo -> eps0 = eps0_hi, eps1 = eps1_lo)!
    t0_hi = iv_from_F(eps0_hi_F)
    t1_hi = iv_mul_q(es, eps1_lo_F.numerator, eps1_lo_F.denominator)
    L2_hi = ie_iv[1] + t0_hi[1] + t1_hi[1]
    if L2_hi > S:
        L2_hi = S
    Lmax_hi = iv_sqrt((L2_hi, L2_hi))[1]
    if Lmax_hi > S:
        Lmax_hi = S
    return (Lmin_lo, Lmax_hi, ie_iv)


# ---------------------------------------------------------------------------
# 5. Exact 1D & 2D Second-Order Taylor Evaluators for Any Certificate Slice
# ---------------------------------------------------------------------------

def parse_slice(cert_slice, b_hats, k_trig):
    """Parse rational certificate into exact Fraction coefficients and precomputed terms."""
    w = [Fraction(0) for _ in range(b_hats + 1)]
    c0 = Fraction(0)
    c_in = Fraction(0)
    d_co = Fraction(0)
    z0_v = Fraction(0)
    z1_v = Fraction(0)
    a_S = Fraction(0)
    a_S2 = Fraction(0)
    a_X2 = Fraction(0)
    ramps = []     # (k_r, coeff_F >= 0)
    exps = []      # (s, coeff_F)
    expS = []      # (s, coeff_F)
    lc = []        # (un, coeff_F)
    ls = []        # (un, coeff_F)
    an = []        # (un, coeff_F)
    dc = []        # (un, coeff_F)
    ds = []        # (un, coeff_F)

    def add_key(d, key, val):
        d[key] = d.get(key, Fraction(0)) + val

    exp_d, expS_d, lc_d, ls_d, an_d, dc_d, ds_d = {}, {}, {}, {}, {}, {}, {}

    for item in cert_slice['terms']:
        tag = item['tag']
        k = tag[0]
        val = Fraction(item['coeff'][0], item['coeff'][1])
        if val == 0:
            continue
        if k == 'c0':
            c0 += val
        elif k == 'c_in':
            c_in += val
        elif k == 'dco+':
            d_co += val
        elif k == 'dco-':
            d_co -= val
        elif k == 'z0+':
            z0_v += val
        elif k == 'z0-':
            z0_v -= val
        elif k == 'z1+':
            z1_v += val
        elif k == 'z1-':
            z1_v -= val
        elif k == 'S+':
            a_S += val
        elif k == 'S-':
            a_S -= val
        elif k == 'S2+':
            a_S2 += val
        elif k == 'S2-':
            a_S2 -= val
        elif k == 'X2+':
            a_X2 += val
        elif k == 'X2-':
            a_X2 -= val
        elif k == 'ramp':
            assert val >= 0
            ramps.append((tag[1], val))
        elif k == 'exp+':
            add_key(exp_d, tag[1], val)
        elif k == 'exp-':
            add_key(exp_d, tag[1], -val)
        elif k == 'expS+':
            add_key(expS_d, tag[1], val)
        elif k == 'expS-':
            add_key(expS_d, tag[1], -val)
        elif k == 'lc+':
            add_key(lc_d, tag[1], val)
        elif k == 'lc-':
            add_key(lc_d, tag[1], -val)
        elif k == 'ls+':
            add_key(ls_d, tag[1], val)
        elif k == 'ls-':
            add_key(ls_d, tag[1], -val)
        elif k == 'an+':
            add_key(an_d, tag[1], val)
        elif k == 'an-':
            add_key(an_d, tag[1], -val)
        elif k == 'dc+':
            add_key(dc_d, tag[1], val)
        elif k == 'dc-':
            add_key(dc_d, tag[1], -val)
        elif k == 'ds+':
            add_key(ds_d, tag[1], val)
        elif k == 'ds-':
            add_key(ds_d, tag[1], -val)
        elif k == 'w':
            assert val >= 0
            w[tag[1]] += val
        else:
            raise ValueError(f"Unknown term tag: {tag}")

    for k_d, dst in ((exp_d, exps), (expS_d, expS), (lc_d, lc), (ls_d, ls),
                     (an_d, an), (dc_d, dc), (ds_d, ds)):
        for key, val in sorted(k_d.items()):
            if val != 0:
                dst.append((key, val))

    # PSD terms: coeff >= 0, v_F of length n_psi = 3 + 2*k_trig.
    # Combine into exact symmetric Gram matrix M = sum_r cf_r * v_r * v_r^T (after asserting cf_r >= 0!).
    # This preserves 100% exact PSD certification while capturing cross-term cancellations in IA!
    n_psi = 3 + 2 * k_trig
    M_F = [[Fraction(0) for _ in range(n_psi)] for _ in range(n_psi)]
    psd = []
    for pitem in cert_slice['psd_terms']:
        cf = Fraction(pitem['coeff'][0], pitem['coeff'][1])
        assert cf >= 0
        if cf == 0:
            continue
        v_den = pitem['v_den']
        v_F = [Fraction(vi, v_den) for vi in pitem['v_num']]
        assert len(v_F) == n_psi
        psd.append((cf, v_F))
        for a in range(n_psi):
            va = v_F[a]
            if va == 0:
                continue
            cfa = cf * va
            row_a = M_F[a]
            for b in range(n_psi):
                vb = v_F[b]
                if vb != 0:
                    row_a[b] += cfa * vb

    M_iv = [[iv_from_F(M_F[a][b]) for b in range(n_psi)] for a in range(n_psi)]
    has_psd = len(psd) > 0

    return {
        'raw_terms': cert_slice['terms'],
        'c0': c0, 'c_in': c_in, 'd_co': d_co, 'z0': z0_v, 'z1': z1_v,
        'a_S': a_S, 'a_S2': a_S2, 'a_X2': a_X2,
        'ramps': ramps, 'exps': exps, 'expS': expS,
        'lc': lc, 'ls': ls, 'an': an, 'dc': dc, 'ds': ds,
        'w': w, 'psd': psd, 'M_iv': M_iv, 'has_psd': has_psd,
        'b_hats': b_hats, 'k_trig': k_trig,
    }


def eval_D_diag_012(parsed, t_iv):
    """Evaluate exact S-scaled intervals (D(t), D'(t), D''(t)) for D_diag(t) on t_iv."""
    d0 = (0, 0)
    d1 = (0, 0)
    d2 = (0, 0)
    if parsed['a_S2'] != 0:
        cf = parsed['a_S2']
        d0 = iv_add(d0, iv_mul_q(iv_sq(t_iv), cf.numerator, cf.denominator))
        d1 = iv_add(d1, iv_mul_q(t_iv, 2 * cf.numerator, cf.denominator))
        d2 = iv_add(d2, iv_from_F(2 * cf))
    for s, cf in parsed['expS']:
        st = (s * t_iv[0], s * t_iv[1])
        e = exp_neg_iv(st)
        d0 = iv_add(d0, iv_mul_q(e, cf.numerator, cf.denominator))
        d1 = iv_add(d1, iv_mul_q(e, -s * cf.numerator, cf.denominator))
        d2 = iv_add(d2, iv_mul_q(e, s * s * cf.numerator, cf.denominator))
    for un, cf in parsed['dc']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        ang = iv_mul(u_iv, t_iv)
        c_v = cos_iv(ang)
        s_v = sin_iv(ang)
        d0 = iv_add(d0, iv_mul_q(c_v, cf.numerator, cf.denominator))
        d1 = iv_add(d1, iv_mul_q(iv_mul(u_iv, s_v), -cf.numerator, cf.denominator))
        d2 = iv_add(d2, iv_mul_q(iv_mul(u2_iv, c_v), -cf.numerator, cf.denominator))
    for un, cf in parsed['ds']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        ang = iv_mul(u_iv, t_iv)
        c_v = cos_iv(ang)
        s_v = sin_iv(ang)
        d0 = iv_add(d0, iv_mul_q(s_v, cf.numerator, cf.denominator))
        d1 = iv_add(d1, iv_mul_q(iv_mul(u_iv, c_v), cf.numerator, cf.denominator))
        d2 = iv_add(d2, iv_mul_q(iv_mul(u2_iv, s_v), -cf.numerator, cf.denominator))
    return (d0, d1, d2)


def certify_D_min_1d(parsed, a_int, b_int, z_target_F):
    """Exact certified lower bound on min_{t in [a_int, b_int]} D_diag(t) using adaptive
    2nd-order Taylor intervals. Returns (min_lo_S, cells_used) where min_lo_S / S <= min D_diag.
    """
    z_iv = iv_from_F(z_target_F)
    # Initial 64 equal dyadic segments on [a_int, b_int]
    N0 = 64
    stack = []
    for i in range(N0):
        t0 = a_int * S + floor_div(i * (b_int - a_int) * S, N0)
        t1 = a_int * S + floor_div((i + 1) * (b_int - a_int) * S, N0)
        stack.append((t0, t1))
    # First find rough minimum to set target; we want tight certified global lower bound!
    global_min_lo = None
    cells = 0
    # Target: certify min >= z_target - tiny_slack (we return exact certified min_lo <= min D)
    # Even better: refine any cell whose lower bound is below min(z_iv[0], best_pt_hi) - 10^7 (1e-5)!
    best_pt_hi = None
    # Pass 1: evaluate midpoints to get upper bound on the true minimum
    for (t0, t1) in stack:
        tm = (t0 + t1) >> 1
        d0, _, _ = eval_D_diag_012(parsed, (tm, tm))
        if best_pt_hi is None or d0[1] < best_pt_hi:
            best_pt_hi = d0[1]
    tol = 5000000  # 5e-6
    while stack:
        t0, t1 = stack.pop()
        cells += 1
        tm = (t0 + t1) >> 1
        r1 = t1 - tm
        r2 = tm - t0
        r = r1 if r1 >= r2 else r2
        d0_m, d1_m, _ = eval_D_diag_012(parsed, (tm, tm))
        _, _, d2_box = eval_D_diag_012(parsed, (t0, t1))
        if d0_m[1] < best_pt_hi:
            best_pt_hi = d0_m[1]
        # Linear part min on [-r, r] is d0_m[0] - |d1_m|*r/S
        lin_lo = d0_m[0] - ceil_div(iv_abs_max(d1_m) * r, S)
        # Quadratic remainder lower bound: (1/2) * min(0, d2_box[0]) * r^2 / S^2
        rem_lo = 0
        if d2_box[0] < 0:
            rem_lo = floor_div(d2_box[0] * r * r, 2 * S * S)
        cell_lo = lin_lo + rem_lo
        if cell_lo >= best_pt_hi - tol or (t1 - t0) <= 1000000:
            if global_min_lo is None or cell_lo < global_min_lo:
                global_min_lo = cell_lo
        else:
            stack.append((t0, tm))
            stack.append((tm, t1))
    return (global_min_lo, cells)


def _eval_psi_012(k_trig, x_iv):
    """Return lists (val, d1, d2) of length 3 + 2*k_trig for basis Psi(x) on x_iv."""
    n = 3 + 2 * k_trig
    v = [None] * n
    d1 = [None] * n
    d2 = [None] * n
    v[0], d1[0], d2[0] = (S, S), (0, 0), (0, 0)
    v[1], d1[1], d2[1] = x_iv, (S, S), (0, 0)
    v[2], d1[2], d2[2] = iv_sq(x_iv), (2 * x_iv[0], 2 * x_iv[1]), (2 * S, 2 * S)
    for k in range(1, k_trig + 1):
        kpi = (k * PI_IV[0], k * PI_IV[1])
        kpi2 = iv_sq(kpi)
        ang = iv_mul(kpi, x_iv)
        cv = cos_iv(ang)
        sv = sin_iv(ang)
        ic = 3 + 2 * (k - 1)
        is_ = ic + 1
        v[ic] = cv
        d1[ic] = iv_neg(iv_mul(kpi, sv))
        d2[ic] = iv_neg(iv_mul(kpi2, cv))
        v[is_] = sv
        d1[is_] = iv_mul(kpi, cv)
        d2[is_] = iv_neg(iv_mul(kpi2, sv))
    return (v, d1, d2)


_PSI_PT_CACHE = {}


def _eval_psi_pt_01(k_trig, x_S):
    """Cached point evaluation of (val, d1) for Psi(x) at exact x = x_S / S."""
    key = (k_trig, x_S)
    cached = _PSI_PT_CACHE.get(key)
    if cached is not None:
        return cached
    v, d1, _ = _eval_psi_012(k_trig, (x_S, x_S))
    res = (v, d1)
    if len(_PSI_PT_CACHE) < 100000:
        _PSI_PT_CACHE[key] = res
    return res


def _iv_matvec(M_iv, vec):
    """Exact interval matrix-vector product M_iv @ vec."""
    n = len(vec)
    out = [None] * n
    for a in range(n):
        row = M_iv[a]
        lo = 0
        hi = 0
        for b in range(n):
            ma = row[b]
            if ma[0] == 0 and ma[1] == 0:
                continue
            vb = vec[b]
            p1 = ma[0] * vb[0]
            p2 = ma[0] * vb[1]
            p3 = ma[1] * vb[0]
            p4 = ma[1] * vb[1]
            pmin = p1
            if p2 < pmin:
                pmin = p2
            if p3 < pmin:
                pmin = p3
            if p4 < pmin:
                pmin = p4
            pmax = p1
            if p2 > pmax:
                pmax = p2
            if p3 > pmax:
                pmax = p3
            if p4 > pmax:
                pmax = p4
            lo += pmin
            hi += pmax
        out[a] = (floor_div(lo, S), ceil_div(hi, S))
    return out


def _iv_dot(u, v):
    """Exact interval dot product u . v (single final division by S for sharpness!)."""
    lo = 0
    hi = 0
    for ua, va in zip(u, v):
        p1 = ua[0] * va[0]
        p2 = ua[0] * va[1]
        p3 = ua[1] * va[0]
        p4 = ua[1] * va[1]
        pmin = p1
        if p2 < pmin:
            pmin = p2
        if p3 < pmin:
            pmin = p3
        if p4 < pmin:
            pmin = p4
        pmax = p1
        if p2 > pmax:
            pmax = p2
        if p3 > pmax:
            pmax = p3
        if p4 > pmax:
            pmax = p4
        lo += pmin
        hi += pmax
    return (floor_div(lo, S), ceil_div(hi, S))


def _eval_H_pt_and_grad(parsed, mx, my, x_lo, x_hi, y_lo, y_hi):
    """Evaluate exact S-scaled intervals (H(m), Hx(m), Hy(m)) at point m = (mx, my)
    inside cell [x_lo, x_hi] x [y_lo, y_hi] (used to know active side of ramps).
    """
    xm = (mx, mx)
    ym = (my, my)
    sm = (mx + my, mx + my)
    dm = (mx - my, mx - my)

    H = iv_from_F(parsed['c0'])
    Hx = (0, 0)
    Hy = (0, 0)

    if parsed['a_S'] != 0:
        cf = parsed['a_S']
        H = iv_add(H, iv_mul_q(sm, cf.numerator, cf.denominator))
        c_iv = iv_from_F(cf)
        Hx = iv_add(Hx, c_iv)
        Hy = iv_add(Hy, c_iv)
    if parsed['a_S2'] != 0:
        cf = parsed['a_S2']
        H = iv_add(H, iv_mul_q(iv_sq(sm), cf.numerator, cf.denominator))
        g = iv_mul_q(sm, 2 * cf.numerator, cf.denominator)
        Hx = iv_add(Hx, g)
        Hy = iv_add(Hy, g)
    if parsed['a_X2'] != 0:
        cf = parsed['a_X2']
        H = iv_add(H, iv_mul_q(iv_add(iv_sq(xm), iv_sq(ym)), cf.numerator, cf.denominator))
        Hx = iv_add(Hx, iv_mul_q(xm, 2 * cf.numerator, cf.denominator))
        Hy = iv_add(Hy, iv_mul_q(ym, 2 * cf.numerator, cf.denominator))

    # Ramps: on cell [x_lo, x_hi] x [y_lo, y_hi] of dyadic side <= 1/16, each ramp is affine!
    for k_r, cf in parsed['ramps']:
        tau_S = floor_div(k_r * S, 16)
        assert tau_S * 16 == k_r * S
        if x_hi <= tau_S:
            # 1 - x / tau = 1 - 16*x / k_r
            val_x = iv_sub((S, S), iv_mul_q(xm, 16, k_r))
            H = iv_add(H, iv_mul_q(val_x, cf.numerator, cf.denominator))
            Hx = iv_add(Hx, iv_from_F(cf * Fraction(-16, k_r)))
        else:
            assert x_lo >= tau_S
        if y_hi <= tau_S:
            val_y = iv_sub((S, S), iv_mul_q(ym, 16, k_r))
            H = iv_add(H, iv_mul_q(val_y, cf.numerator, cf.denominator))
            Hy = iv_add(Hy, iv_from_F(cf * Fraction(-16, k_r)))
        else:
            assert y_lo >= tau_S

    for s, cf in parsed['exps']:
        ex = exp_neg_pt_iv(s * mx)
        ey = exp_neg_pt_iv(s * my)
        H = iv_add(H, iv_mul_q(iv_add(ex, ey), cf.numerator, cf.denominator))
        Hx = iv_add(Hx, iv_mul_q(ex, -s * cf.numerator, cf.denominator))
        Hy = iv_add(Hy, iv_mul_q(ey, -s * cf.numerator, cf.denominator))

    for s, cf in parsed['expS']:
        es = exp_neg_pt_iv(s * (mx + my))
        H = iv_add(H, iv_mul_q(es, cf.numerator, cf.denominator))
        g = iv_mul_q(es, -s * cf.numerator, cf.denominator)
        Hx = iv_add(Hx, g)
        Hy = iv_add(Hy, g)

    for un, cf in parsed['lc']:
        u_iv = u_iv_from_un(un)
        ax = iv_mul(u_iv, xm)
        ay = iv_mul(u_iv, ym)
        H = iv_add(H, iv_mul_q(iv_add(cos_iv(ax), cos_iv(ay)), cf.numerator, cf.denominator))
        Hx = iv_add(Hx, iv_mul_q(iv_mul(u_iv, sin_iv(ax)), -cf.numerator, cf.denominator))
        Hy = iv_add(Hy, iv_mul_q(iv_mul(u_iv, sin_iv(ay)), -cf.numerator, cf.denominator))

    for un, cf in parsed['ls']:
        u_iv = u_iv_from_un(un)
        ax = iv_mul(u_iv, xm)
        ay = iv_mul(u_iv, ym)
        H = iv_add(H, iv_mul_q(iv_add(sin_iv(ax), sin_iv(ay)), cf.numerator, cf.denominator))
        Hx = iv_add(Hx, iv_mul_q(iv_mul(u_iv, cos_iv(ax)), cf.numerator, cf.denominator))
        Hy = iv_add(Hy, iv_mul_q(iv_mul(u_iv, cos_iv(ay)), cf.numerator, cf.denominator))

    for un, cf in parsed['an']:
        u_iv = u_iv_from_un(un)
        ad = iv_mul(u_iv, dm)
        H = iv_add(H, iv_mul_q(cos_iv(ad), cf.numerator, cf.denominator))
        g = iv_mul_q(iv_mul(u_iv, sin_iv(ad)), cf.numerator, cf.denominator)
        Hx = iv_sub(Hx, g)
        Hy = iv_add(Hy, g)

    for un, cf in parsed['dc']:
        u_iv = u_iv_from_un(un)
        a_s = iv_mul(u_iv, sm)
        H = iv_add(H, iv_mul_q(cos_iv(a_s), cf.numerator, cf.denominator))
        g = iv_mul_q(iv_mul(u_iv, sin_iv(a_s)), -cf.numerator, cf.denominator)
        Hx = iv_add(Hx, g)
        Hy = iv_add(Hy, g)

    for un, cf in parsed['ds']:
        u_iv = u_iv_from_un(un)
        a_s = iv_mul(u_iv, sm)
        H = iv_add(H, iv_mul_q(sin_iv(a_s), cf.numerator, cf.denominator))
        g = iv_mul_q(iv_mul(u_iv, cos_iv(a_s)), cf.numerator, cf.denominator)
        Hx = iv_add(Hx, g)
        Hy = iv_add(Hy, g)

    if parsed['has_psd']:
        vx, d1x = _eval_psi_pt_01(parsed['k_trig'], mx)
        vy, d1y = _eval_psi_pt_01(parsed['k_trig'], my)
        M_iv = parsed['M_iv']
        M_vy = _iv_matvec(M_iv, vy)
        M_d1y = _iv_matvec(M_iv, d1y)
        H = iv_add(H, _iv_dot(vx, M_vy))
        Hx = iv_add(Hx, _iv_dot(d1x, M_vy))
        Hy = iv_add(Hy, _iv_dot(vx, M_d1y))

    return (H, Hx, Hy)


def _eval_H_hessian_box(parsed, x_iv, y_iv):
    """Evaluate exact S-scaled interval enclosures (Hxx, Hxy, Hyy) on box x_iv x y_iv."""
    s_iv = (x_iv[0] + y_iv[0], x_iv[1] + y_iv[1])
    d_iv = (x_iv[0] - y_iv[1], x_iv[1] - y_iv[0])

    Hxx = (0, 0)
    Hxy = (0, 0)
    Hyy = (0, 0)

    if parsed['a_S2'] != 0:
        c2 = iv_from_F(2 * parsed['a_S2'])
        Hxx = iv_add(Hxx, c2)
        Hxy = iv_add(Hxy, c2)
        Hyy = iv_add(Hyy, c2)
    if parsed['a_X2'] != 0:
        c2 = iv_from_F(2 * parsed['a_X2'])
        Hxx = iv_add(Hxx, c2)
        Hyy = iv_add(Hyy, c2)

    # Ramps and w0(x+y) are affine on every cell => zero 2nd derivatives!

    for s, cf in parsed['exps']:
        ex = exp_neg_iv((s * x_iv[0], s * x_iv[1]))
        ey = exp_neg_iv((s * y_iv[0], s * y_iv[1]))
        s2 = s * s
        Hxx = iv_add(Hxx, iv_mul_q(ex, s2 * cf.numerator, cf.denominator))
        Hyy = iv_add(Hyy, iv_mul_q(ey, s2 * cf.numerator, cf.denominator))

    for s, cf in parsed['expS']:
        es = exp_neg_iv((s * s_iv[0], s * s_iv[1]))
        g = iv_mul_q(es, s * s * cf.numerator, cf.denominator)
        Hxx = iv_add(Hxx, g)
        Hxy = iv_add(Hxy, g)
        Hyy = iv_add(Hyy, g)

    for un, cf in parsed['lc']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        cx = cos_iv(iv_mul(u_iv, x_iv))
        cy = cos_iv(iv_mul(u_iv, y_iv))
        Hxx = iv_add(Hxx, iv_mul_q(iv_mul(u2_iv, cx), -cf.numerator, cf.denominator))
        Hyy = iv_add(Hyy, iv_mul_q(iv_mul(u2_iv, cy), -cf.numerator, cf.denominator))

    for un, cf in parsed['ls']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        sx = sin_iv(iv_mul(u_iv, x_iv))
        sy = sin_iv(iv_mul(u_iv, y_iv))
        Hxx = iv_add(Hxx, iv_mul_q(iv_mul(u2_iv, sx), -cf.numerator, cf.denominator))
        Hyy = iv_add(Hyy, iv_mul_q(iv_mul(u2_iv, sy), -cf.numerator, cf.denominator))

    for un, cf in parsed['an']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        cd = cos_iv(iv_mul(u_iv, d_iv))
        g = iv_mul_q(iv_mul(u2_iv, cd), cf.numerator, cf.denominator)
        Hxx = iv_sub(Hxx, g)
        Hyy = iv_sub(Hyy, g)
        Hxy = iv_add(Hxy, g)

    for un, cf in parsed['dc']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        cs = cos_iv(iv_mul(u_iv, s_iv))
        g = iv_mul_q(iv_mul(u2_iv, cs), -cf.numerator, cf.denominator)
        Hxx = iv_add(Hxx, g)
        Hxy = iv_add(Hxy, g)
        Hyy = iv_add(Hyy, g)

    for un, cf in parsed['ds']:
        u_iv = u_iv_from_un(un)
        u2_iv = iv_sq(u_iv)
        ss = sin_iv(iv_mul(u_iv, s_iv))
        g = iv_mul_q(iv_mul(u2_iv, ss), -cf.numerator, cf.denominator)
        Hxx = iv_add(Hxx, g)
        Hxy = iv_add(Hxy, g)
        Hyy = iv_add(Hyy, g)

    if parsed['has_psd']:
        vx, d1x, d2x = _eval_psi_012(parsed['k_trig'], x_iv)
        vy, d1y, d2y = _eval_psi_012(parsed['k_trig'], y_iv)
        M_iv = parsed['M_iv']
        M_vy = _iv_matvec(M_iv, vy)
        M_d1y = _iv_matvec(M_iv, d1y)
        M_d2y = _iv_matvec(M_iv, d2y)
        Hxx = iv_add(Hxx, _iv_dot(d2x, M_vy))
        Hxy = iv_add(Hxy, _iv_dot(d1x, M_d1y))
        Hyy = iv_add(Hyy, _iv_dot(vx, M_d2y))

    return (Hxx, Hxy, Hyy)


def _target_affine_on_tri(parsed, s_lo, s_hi):
    """For a dyadic triangle whose s = x+y lies in [s_lo, s_hi] (width <= S/16),
    return (t_const_iv, t_slope_iv) such that target(x, y) = t_const + t_slope * (x+y).
    If s_lo >= S (i.e. x+y >= 1 on the triangle, covering x+y > 1), target = c_in + d_co.
    If s_hi <= S (i.e. x+y <= 1), target = c_in - w0(x+y), affine on [r/16, (r+1)/16]!
    """
    if s_lo >= S:
        return (iv_from_F(parsed['c_in'] + parsed['d_co']), (0, 0))
    assert s_hi <= S
    B = parsed['b_hats']  # 16
    # Determine knot interval r such that r/B <= s_lo/S <= s_hi/S <= (r+1)/B
    r = floor_div(s_lo * B, S)
    if r == B:
        r = B - 1
    assert r * S <= s_lo * B and s_hi * B <= (r + 1) * S
    w = parsed['w']
    # On [r/B, (r+1)/B]: w0(s) = w[r] + (w[r+1] - w[r]) * (B*s - r)
    #                          = (w[r] - r*(w[r+1] - w[r])) + B*(w[r+1] - w[r]) * s
    slope_w = B * (w[r + 1] - w[r])
    const_w = w[r] - r * (w[r + 1] - w[r])
    # target(s) = c_in - w0(s) = (c_in - const_w) + (-slope_w) * s
    return (iv_from_F(parsed['c_in'] - const_w), iv_from_F(-slope_w))


def certify_2d_max_violation(parsed, budget_S):
    """Certify an exact upper bound vH_hi_S on max_{(x,y) in [0,1]^2} (H(x,y) - target(x,y))
    that is STRICTLY BELOW budget_S (if achievable!).
    Uses adaptive dyadic square subdivision starting at h0 = 1/16, splitting each square
    along its anti-diagonal into lower/upper triangles T-, T+ so EVERY hat/ramp kink
    and x+y=1 lies strictly on triangle boundaries!
    """
    h0 = floor_div(S, 16)
    assert h0 * 16 == S

    # Push initial squares (x0, y0, h, parent_hess_S) with 0 <= i <= j < 16 (symmetry H(x,y) = H(y,x))
    stack = []
    for i in range(16):
        for j in range(i, 16):
            stack.append((i * h0, j * h0, h0, None))

    max_cert_S = -1000 * S
    squares_checked = 0
    # Stop subdividing any square whose certified upper bound is comfortably below budget_S
    buf = floor_div(budget_S, 10)
    if buf > 200000000:
        buf = 200000000  # 0.0002
    target_cap = budget_S - buf
    min_h = floor_div(S, 4096)  # 2^-12 = 1/4096 (h^2/8 < 8e-9!)
    hess_recompute_h = floor_div(S, 32)  # recompute local Hessian for h >= 1/32, inherit below!

    while stack:
        x0, y0, h, parent_hess = stack.pop()
        squares_checked += 1
        x1 = x0 + h
        y1 = y0 + h
        half_h = h >> 1
        assert half_h * 2 == h
        mx = x0 + half_h
        my = y0 + half_h

        # Evaluate H(m), Hx(m), Hy(m) at shared hypotenuse midpoint m = (mx, my)
        Hm, Hxm, Hym = _eval_H_pt_and_grad(parsed, mx, my, x0, x1, y0, y1)
        # Recompute tight local Hessian for coarse squares; inherit sound parent bound for fine squares!
        if parent_hess is None or h >= hess_recompute_h:
            Hxx, Hxy, Hyy = _eval_H_hessian_box(parsed, (x0, x1), (y0, y1))
            c_xx = Hxx[1] if Hxx[1] > 0 else 0
            c_yy = Hyy[1] if Hyy[1] > 0 else 0
            c_xy = iv_abs_max(Hxy)
            hess_S = c_xx + 2 * c_xy + c_yy
        else:
            hess_S = parent_hess

        rem_num = hess_S * half_h * half_h
        rem_hi = ceil_div(rem_num, 2 * S * S)

        # Check T- (vertices (x0,y0), (x1,y0), (x0,y1); s in [x0+y0, x0+y0+h])
        # and   T+ (vertices (x1,y1), (x1,y0), (x0,y1); s in [x0+y0+h, x0+y0+2h])
        sq_ub = -1000 * S
        for tri_id in (0, 1):
            if tri_id == 0:
                s_lo, s_hi = x0 + y0, x0 + y0 + h
                deltas = ((-half_h, -half_h), (half_h, -half_h), (-half_h, half_h))
            else:
                s_lo, s_hi = x0 + y0 + h, x0 + y0 + 2 * h
                deltas = ((half_h, half_h), (half_h, -half_h), (-half_h, half_h))
            t_c, t_sl = _target_affine_on_tri(parsed, s_lo, s_hi)
            t_at_m = iv_add(t_c, iv_mul(t_sl, (mx + my, mx + my)))
            Gm = iv_sub(Hm, t_at_m)
            # Early fail if midpoint itself provably exceeds budget_S!
            if Gm[0] > budget_S:
                return (Gm[0], squares_checked)
            Gxm = iv_sub(Hxm, t_sl)
            Gym = iv_sub(Hym, t_sl)
            tri_lin_hi = -1000 * S
            for (dx, dy) in deltas:
                vx = ceil_div((Gxm[1] if dx >= 0 else Gxm[0]) * dx, S)
                vy = ceil_div((Gym[1] if dy >= 0 else Gym[0]) * dy, S)
                val = Gm[1] + vx + vy
                if val > tri_lin_hi:
                    tri_lin_hi = val
            tri_ub = tri_lin_hi + rem_hi
            if tri_ub > sq_ub:
                sq_ub = tri_ub

        if sq_ub <= target_cap or h <= min_h:
            if sq_ub > max_cert_S:
                max_cert_S = sq_ub
        else:
            # Subdivide into 4 dyadic subsquares overlapping x <= y
            for sx0 in (x0, mx):
                for sy0 in (y0, my):
                    if sx0 <= sy0:
                        stack.append((sx0, sy0, half_h, hess_S))

    return (max_cert_S, squares_checked)


# ---------------------------------------------------------------------------
# 6. Complete Slice Verifier
# ---------------------------------------------------------------------------

def verify_single_slice(args):
    cert_slice, meta_cfg = args
    sid = cert_slice['slice_id']
    eps_F = Fraction(meta_cfg['eps'][0], meta_cfg['eps'][1])
    c_F = Fraction(meta_cfg['c'][0], meta_cfg['c'][1])
    th_lo_F = Fraction(cert_slice['th_lo'][0], cert_slice['th_lo'][1])
    th_hi_F = Fraction(cert_slice['th_hi'][0], cert_slice['th_hi'][1])
    eps0_lo_F = (Fraction(1) - th_hi_F) * eps_F
    eps0_hi_F = (Fraction(1) - th_lo_F) * eps_F
    eps1_lo_F = th_lo_F * eps_F
    eps1_hi_F = th_hi_F * eps_F

    parsed = parse_slice(cert_slice, meta_cfg['b_hats'], meta_cfg['k_trig'])

    # 1. Certify Fourier boxes for all u_nums used in this slice
    used_u = sorted(set(
        [t[0] for t in parsed['lc']] + [t[0] for t in parsed['ls']] +
        [t[0] for t in parsed['an']] + [t[0] for t in parsed['dc']] +
        [t[0] for t in parsed['ds']]
    ))
    fourier_boxes = {}
    for un in used_u:
        fourier_boxes[un] = certify_fourier_box(un, c_F, eps_F, th_lo_F, th_hi_F)

    # 2. Compute EXACT certified lower bound on raw_gap = LB(H) - UB_ideal(H)
    #    where raw_gap_S / S <= exact LB - UB_ideal (BEFORE subtracting continuum violations vH, vD0, vD1).
    #    Recall:
    #      E[H] >= LB_H_const + z0*eps0_term + z1*eps1_term  (from terms + PSD >= 0)
    #      E[H] <= c_in + d_co*eps1 - int_0^1 c*w0(t) dt + vH_max  (since r_0*w0 >= 0)
    #    In generate_certificates.py, EVERY term contributes -oc_true * v_val to raw_gap!
    #    Let's compute raw_gap_lo_S strictly from FIRST PRINCIPLES directly on the parsed terms!
    LB_lo = 0   # lower bound on E[H] (scaled by S), minus the z0/z1 terms handled below
    UB_hi = 0   # upper bound on E[H] (scaled by S), before adding vH

    # Constant c0: E[c0] = c0
    LB_lo += iv_from_F(parsed['c0'])[0]

    # Target upper bound:
    #   E[target] = c_in + d_co * eps1 - c * int_0^1 w0(t) dt - int_{[0,1]} w0(t) dr0(t)
    #   Since w0 >= 0 everywhere, -int w0 dr0 <= 0!
    #   And d_co * eps1 <= d_co * eps1_hi if d_co >= 0 else d_co * eps1_lo!
    UB_hi += iv_from_F(parsed['c_in'])[1]
    d_co = parsed['d_co']
    dco_term = d_co * (eps1_hi_F if d_co >= 0 else eps1_lo_F)
    UB_hi += iv_from_F(dco_term)[1]
    # Subtract c * int_0^1 w0(t) dt = c * sum_r w[r] * hat_int[r]
    B = parsed['b_hats']
    w_int_F = Fraction(0)
    for r in range(B + 1):
        assert parsed['w'][r] >= 0
        hi_r = Fraction(1, 2 * B) if (r == 0 or r == B) else Fraction(1, B)
        w_int_F += parsed['w'][r] * hi_r
    UB_hi -= iv_from_F(c_F * w_int_F)[0]

    # Linear/quadratic moment bounds:
    # E1 = E[X+Y] = c/2 + int_{[0,1]} t dr0 + int_{(1,2]} t dr1 in [c/2 + eps1_lo, c/2 + eps0_hi + 2*eps1_hi]
    E1_lo_F = Fraction(1, 2) * c_F + eps1_lo_F
    E1_hi_F = Fraction(1, 2) * c_F + eps0_hi_F + 2 * eps1_hi_F
    a_S = parsed['a_S']
    if a_S >= 0:
        LB_lo += iv_from_F(a_S * E1_lo_F)[0]
    else:
        LB_lo += iv_from_F(a_S * E1_hi_F)[0]

    # S^2 term: E[(X+Y)^2] = c/3 + int_{[0,1]} t^2 dr0 + int_{(1,2]} t^2 dr1
    # The Lebesgue part c/3 goes to LB_lo; the residual part t^2 goes into D_diag(t)!
    LB_lo += iv_from_F(parsed['a_S2'] * c_F * Fraction(1, 3))[0]

    # X^2 + Y^2 term: E[X^2+Y^2] = E[(X+Y)^2] - (1/2)*(E[X+Y])^2 (EXACT algebraic identity!)
    # >= c/3 + eps1_lo - (1/2)*E1_hi^2   and   <= c/3 + eps0_hi + 4*eps1_hi - (1/2)*E1_lo^2
    E2_lo_F = c_F * Fraction(1, 3) + eps1_lo_F - Fraction(1, 2) * E1_hi_F * E1_hi_F
    E2_hi_F = c_F * Fraction(1, 3) + eps0_hi_F + 4 * eps1_hi_F - Fraction(1, 2) * E1_lo_F * E1_lo_F
    a_X2 = parsed['a_X2']
    if a_X2 >= 0:
        LB_lo += iv_from_F(a_X2 * E2_lo_F)[0]
    else:
        LB_lo += iv_from_F(a_X2 * E2_hi_F)[0]

    # Ramps (all coeff >= 0): E[phi_tau(X) + phi_tau(Y)] = 2 * E[phi_tau(X)] >= 2 * lb_ramp
    for k_r, cf in parsed['ramps']:
        assert cf >= 0
        rlb_S = certify_ramp_lb_iv(k_r, c_F, eps1_hi_F)
        LB_lo += floor_div(2 * rlb_S * cf.numerator, cf.denominator)

    # Laplace exponentials
    lap_cache = {}
    for s in sorted(set([t[0] for t in parsed['exps']] + [t[0] for t in parsed['expS']])):
        lap_cache[s] = certify_laplace_bounds_iv(s, c_F, eps0_lo_F, eps0_hi_F, eps1_lo_F, eps1_hi_F)
    for s, cf in parsed['exps']:
        Lmin_lo, Lmax_hi, _ = lap_cache[s]
        if cf >= 0:
            LB_lo += floor_div(2 * Lmin_lo * cf.numerator, cf.denominator)
        else:
            LB_lo += floor_div(2 * Lmax_hi * cf.numerator, cf.denominator)
    for s, cf in parsed['expS']:
        _, _, ie_iv = lap_cache[s]
        LB_lo += iv_mul_q(ie_iv, cf.numerator, cf.denominator)[0]

    # Fourier terms (lc, ls, an, dc, ds)
    for un, cf in parsed['lc']:
        C_min, C_max, _, _, _, _ = fourier_boxes[un]
        bnd = C_min if cf >= 0 else C_max
        LB_lo += iv_from_F(2 * cf * bnd)[0]
    for un, cf in parsed['ls']:
        _, _, S_min, S_max, _, _ = fourier_boxes[un]
        bnd = S_min if cf >= 0 else S_max
        LB_lo += iv_from_F(2 * cf * bnd)[0]
    for un, cf in parsed['an']:
        _, _, _, _, L2, U2 = fourier_boxes[un]
        # E[cos(u*(X-Y))] = |w|^2 in [L2, U2]
        bnd = L2 if cf >= 0 else U2
        LB_lo += iv_from_F(cf * bnd)[0]
    for un, cf in parsed['dc']:
        u_iv = u_iv_from_un(un)
        ic_iv = iv_mul_q(iv_div(sin_iv(u_iv), u_iv), c_F.numerator, c_F.denominator)
        LB_lo += iv_mul_q(ic_iv, cf.numerator, cf.denominator)[0]
    for un, cf in parsed['ds']:
        u_iv = u_iv_from_un(un)
        is_iv = iv_mul_q(iv_div(iv_sub((S, S), cos_iv(u_iv)), u_iv), c_F.numerator, c_F.denominator)
        LB_lo += iv_mul_q(is_iv, cf.numerator, cf.denominator)[0]

    # PSD rank-1 sum-of-squares terms: E[sum_r cf_r * f_r(X)*f_r(Y)] = sum_r cf_r * (E[f_r(X)])^2 >= 0!
    for cf, _ in parsed['psd']:
        assert cf >= 0

    # 3. Certify exact 1D lower bounds on D_diag(t) on [0, 1] and [1, 2]!
    D0_min_lo, d0_cells = certify_D_min_1d(parsed, 0, 1, parsed['z0'])
    D1_min_lo, d1_cells = certify_D_min_1d(parsed, 1, 2, parsed['z1'])

    # Add certified integral of D_diag against r0 (mass in [eps0_lo, eps0_hi]) and r1 (mass in [eps1_lo, eps1_hi]):
    # int_{[0,1]} D_diag dr0 >= D0_min_lo * (eps0_lo if D0_min_lo >= 0 else eps0_hi)
    e0_mult = eps0_lo_F if D0_min_lo >= 0 else eps0_hi_F
    e1_mult = eps1_lo_F if D1_min_lo >= 0 else eps1_hi_F
    LB_lo += floor_div(D0_min_lo * e0_mult.numerator, e0_mult.denominator)
    LB_lo += floor_div(D1_min_lo * e1_mult.numerator, e1_mult.denominator)

    # Available budget for max_{(x,y) in [0,1]^2} (H(x,y) - target(x,y)) is pre_margin = LB_lo - UB_hi!
    pre_margin_S = LB_lo - UB_hi
    if pre_margin_S <= 0:
        return {
            'slice_id': sid, 'passed': False,
            'reason': 'pre_margin_nonpositive',
            'pre_margin_num': pre_margin_S, 'scale': S,
        }

    # 4. Certify exact 2D continuum upper bound vH_hi_S on max_{[0,1]^2} (H - target)
    vH_hi_S, sq_cells = certify_2d_max_violation(parsed, pre_margin_S)

    # Final certified contradiction margin: LB_lo - (UB_hi + vH_hi_S) > 0  <=>  pre_margin_S - vH_hi_S > 0!
    net_margin_S = pre_margin_S - vH_hi_S
    passed = (net_margin_S > 0)

    return {
        'slice_id': sid,
        'th_lo': cert_slice['th_lo'],
        'th_hi': cert_slice['th_hi'],
        'passed': passed,
        'pre_margin_S': pre_margin_S,
        'vH_hi_S': vH_hi_S,
        'net_margin_S': net_margin_S,
        'D0_min_S': D0_min_lo,
        'D1_min_S': D1_min_lo,
        'd0_cells': d0_cells,
        'd1_cells': d1_cells,
        'sq_cells': sq_cells,
        'scale': S,
    }


# ---------------------------------------------------------------------------
# 7. AST Zero-Float Purity Audit & Partition Completeness Check
# ---------------------------------------------------------------------------

def audit_ast_purity(filepath):
    """Self-audit AST: zero floats, zero ast.Div, zero ast.Pow, zero forbidden imports/calls."""
    with open(filepath, 'r', encoding='utf-8') as f:
        src = f.read()
    tree = ast.parse(src, filename=filepath)
    forbidden_imports = {'math', 'cmath', 'numpy', 'scipy', 'decimal', 'mpmath'}
    forbidden_calls = {'float', 'limit_denominator', 'from_float'}
    violations = []
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            violations.append(f"Float literal at line {node.lineno}: {node.value}")
        elif isinstance(node, ast.Div):
            violations.append(f"ast.Div (/) detected")
        elif isinstance(node, ast.Pow):
            violations.append(f"ast.Pow (**) detected")
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split('.')[0] in forbidden_imports:
                    violations.append(f"Forbidden import {alias.name} at line {node.lineno}")
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split('.')[0] in forbidden_imports:
                violations.append(f"Forbidden import from {node.module} at line {node.lineno}")
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id in forbidden_calls:
                violations.append(f"Forbidden call {node.func.id} at line {node.lineno}")
            elif isinstance(node.func, ast.Attribute) and node.func.attr in forbidden_calls:
                violations.append(f"Forbidden method call .{node.func.attr} at line {node.lineno}")
    return violations


def fmt_S(val_S):
    """Format exact integer val_S / S as decimal string with 6 digits using integer math only."""
    sign = '-' if val_S < 0 else '+'
    av = -val_S if val_S < 0 else val_S
    # Round to 6 decimals: av // 10^6
    m = av // 1000000
    whole = m // 1000000
    frac = m % 1000000
    return f"{sign}{whole}.{frac:06d}"


def main():
    # Step 0: Self AST purity check
    ast_errs = audit_ast_purity(os.path.abspath(__file__))
    if ast_errs:
        print("AST PURITY FAILED:", ast_errs)
        sys.exit(1)
    print("C00 AST Zero-Float Purity Audit: PASS (0 floats, 0 ast.Div, 0 ast.Pow, 0 forbidden libs)")

    cert_path = sys.argv[1] if len(sys.argv) > 1 else os.path.join('certificates', 'erdos791_certs.json')
    with open(cert_path, 'rb') as f:
        raw_bytes = f.read()
    cert_sha256 = hashlib.sha256(raw_bytes).hexdigest()
    data = json.loads(raw_bytes.decode('utf-8'))

    # Step 1: Verify exact parameter consistency & record dominance
    eps_F = Fraction(data['eps'][0], data['eps'][1])
    c_F = Fraction(data['c'][0], data['c'][1])
    alpha_F = Fraction(data['alpha'][0], data['alpha'][1])
    assert eps_F == Fraction(23, 250)
    assert c_F == Fraction(1) - eps_F
    assert alpha_F == Fraction(1, 2) * c_F
    assert alpha_F == Fraction(227, 500)
    assert alpha_F < Fraction(45504, 100000) < Fraction(4585, 10000)
    assert Fraction(1, alpha_F) == Fraction(500, 227) > Fraction(100000, 45504) > Fraction(10000, 4585)
    print(f"C01 Exact Record & Parameter Check: PASS (alpha = {alpha_F} < 45504/100000 < 4585/10000)")

    # Step 2: Verify exact continuum partition completeness of [0, 1]
    slices = sorted(data['slices'], key=lambda s: Fraction(s['th_lo'][0], s['th_lo'][1]))
    cur = Fraction(0)
    for sl in slices:
        lo_F = Fraction(sl['th_lo'][0], sl['th_lo'][1])
        hi_F = Fraction(sl['th_hi'][0], sl['th_hi'][1])
        assert lo_F <= cur and hi_F > lo_F
        cur = hi_F
    assert cur == Fraction(1)
    print(f"C02 Exact Partition Completeness of [0, 1]: PASS ({len(slices)} contiguous rational slices)")

    # Step 3: Verify certified pi bounds
    assert PI_IV == (3141592653589, 3141592653590)
    print(f"C03 Exact Machin Pi Enclosure: PASS ({PI_IV[0]}/{S} < pi < {PI_IV[1]}/{S})")

    # Step 4: Verify ALL slices in parallel with live progress!
    n_procs = min(int(os.environ.get('VERIFIER_PROCS', '8')), len(slices))
    tasks = [(sl, data) for sl in slices]
    results = []
    if n_procs > 1:
        with Pool(n_procs) as pool:
            for r in pool.imap_unordered(verify_single_slice, tasks):
                results.append(r)
                sid = r['slice_id']
                if r['passed']:
                    print(
                        f"  [DONE] S{sid:02d} [{r['th_lo'][0]}/{r['th_lo'][1]}, {r['th_hi'][0]}/{r['th_hi'][1]}]: "
                        f"PASS | pre={fmt_S(r['pre_margin_S'])} vH_hi={fmt_S(r['vH_hi_S'])} "
                        f"NET_MARGIN={fmt_S(r['net_margin_S'])} | sq={r['sq_cells']} d={r['d0_cells']}+{r['d1_cells']}",
                        flush=True,
                    )
                else:
                    print(f"  [DONE] S{sid:02d} FAIL: {r}", flush=True)
    else:
        results = [verify_single_slice(t) for t in tasks]

    results.sort(key=lambda r: r['slice_id'])
    all_pass = all(r['passed'] for r in results)
    total_sq = sum(r.get('sq_cells', 0) for r in results if r['passed'])

    if not all_pass:
        print("\nOVERALL VERIFICATION: FAILED (at least one slice did not certify)!")
        sys.exit(2)

    print(f"\nALL {len(results)}/{len(results)} CONTINUUM SLICES CERTIFIED IN PURE EXACT-Q! (total_2d_squares={total_sq})")
    print(f"THEOREM VERIFIED: limsup_{{k->inf}} n(2,k)/k^2 <= 227/500 = 0.4540 (liminf g(n)^2/n >= 500/227)")

    manifest_path = os.path.join(os.path.dirname(cert_path), 'verified_manifest.json')
    manifest = {
        'theorem': 'Erdos Problem #791: limsup n(2,k)/k^2 <= 227/500 = 0.4540',
        'cert_file': os.path.basename(cert_path),
        'cert_sha256': cert_sha256,
        'scale_S': S,
        'pi_iv_S': list(PI_IV),
        'ast_purity_violations': 0,
        'slices_total': len(results),
        'slices_passed': len(results),
        'total_2d_squares': total_sq,
        'results': results,
    }
    with open(manifest_path, 'w', encoding='utf-8') as f:
        json.dump(manifest, f, indent=2)
    print(f"Wrote exact manifest to {manifest_path} (cert_sha256={cert_sha256[:16]}...)")


if __name__ == '__main__':
    main()
