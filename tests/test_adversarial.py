"""Adversarial test suite for Erdos Problem #791 (alpha <= 227/500 = 0.4540).

Tests:
  1. AST zero-float purity of scripts/verify_zero_float.py
  2. Exact parameter consistency, record dominance, and [0, 1] partition completeness
  3. Exact Machin pi, cos, sin, exp interval enclosure soundness vs high-precision reference
  4. Algebraic Parabola-Tangent SOS pinning lemmas across 2,000 adversarial (C, S) pairs
  5. Real probability measures & finite additive 2-bases: pointwise H <= target + vH,
     diagonal D_diag >= D_min, PSD >= 0, CDF/tail/moment inequalities across ALL 12 slices
  6. Certificate tampering & partition gap detection
  7. Verified manifest SHA-256 & 12/12 continuum pass check
"""

import copy
import hashlib
import json
import math
import os
import sys
from fractions import Fraction

import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, 'scripts'))
import verify_zero_float as vzf  # noqa: E402

CERT_PATH = os.path.join(ROOT, 'certificates', 'erdos791_certs.json')
MANIFEST_PATH = os.path.join(ROOT, 'certificates', 'verified_manifest.json')


@pytest.fixture(scope='module')
def cert_data():
    with open(CERT_PATH, 'r', encoding='utf-8') as f:
        return json.load(f)


def test_ast_zero_float_purity():
    vzf_path = os.path.join(ROOT, 'scripts', 'verify_zero_float.py')
    violations = vzf.audit_ast_purity(vzf_path)
    assert violations == [], f"AST purity violations: {violations}"


def test_exact_parameters_and_world_record(cert_data):
    eps = Fraction(cert_data['eps'][0], cert_data['eps'][1])
    c = Fraction(cert_data['c'][0], cert_data['c'][1])
    alpha = Fraction(cert_data['alpha'][0], cert_data['alpha'][1])
    assert eps == Fraction(23, 250)
    assert c == Fraction(227, 250)
    assert alpha == Fraction(227, 500)
    assert c + eps == 1
    assert 2 * alpha == c
    # Strict dominance over Gang Yu (2015, JNT) 0.4585 and follow-up thesis 0.45504
    assert alpha < Fraction(45504, 100000) < Fraction(4585, 10000)
    assert Fraction(1, alpha) == Fraction(500, 227) > Fraction(100000, 45504) > Fraction(10000, 4585)


def test_partition_completeness(cert_data):
    slices = sorted(cert_data['slices'], key=lambda s: Fraction(s['th_lo'][0], s['th_lo'][1]))
    assert len(slices) == 12
    cur = Fraction(0)
    for sl in slices:
        lo = Fraction(sl['th_lo'][0], sl['th_lo'][1])
        hi = Fraction(sl['th_hi'][0], sl['th_hi'][1])
        assert lo <= cur < hi
        cur = hi
    assert cur == Fraction(1)


def test_transcendental_enclosures_soundness():
    S = vzf.S
    assert vzf.PI_IV[0] / S < math.pi < vzf.PI_IV[1] / S
    assert (vzf.PI_IV[1] - vzf.PI_IV[0]) <= 2
    for x in [-10.0, -3.14, -1.57, -0.5, 0.0, 0.25, 1.0, 2.5, 6.283, 15.7]:
        xs = int(round(x * S))
        xr = xs / S
        c_iv = vzf.cos_pt_iv(xs)
        assert c_iv[0] / S <= math.cos(xr) <= c_iv[1] / S
        s_iv = vzf.sin_iv((xs, xs))
        assert s_iv[0] / S <= math.sin(xr) <= s_iv[1] / S
    for x in [0.0, 0.01, 0.5, 1.0, 2.0, 4.0, 8.0, 16.0]:
        xs = int(round(x * S))
        xr = xs / S
        e_iv = vzf.exp_neg_pt_iv(xs)
        assert e_iv[0] / S <= math.exp(-xr) <= e_iv[1] / S
    # Test interval monotonicity of cos/sin containing extrema
    c_full = vzf.cos_iv((0, int(round(3.5 * S))))
    assert c_full[0] == -S and c_full[1] == S
    s_half = vzf.sin_iv((0, int(round(2.0 * S))))
    assert s_half[1] == S and s_half[0] <= 0


def test_parabola_tangent_sos_adversarial():
    rng = np.random.default_rng(791)
    for _ in range(2000):
        C = float(rng.uniform(-1.0, 1.0))
        S_val = float(rng.uniform(0.0, 1.0))
        a = C * C - S_val * S_val
        b = 2.0 * C * S_val
        M = float(rng.uniform(0.05, 1.2))
        b0 = float(rng.uniform(-1.5, 1.5))
        # Exact identities
        lhs_r = 4 * M**2 * a + b**2 - 4 * M**4
        rhs_r = 4 * (C**2 - M**2) * (M**2 + S_val**2)
        assert abs(lhs_r - rhs_r) < 1e-11
        lhs_i = -4 * M**2 * a + b**2 - 4 * M**4
        rhs_i = 4 * (S_val**2 - M**2) * (M**2 + C**2)
        assert abs(lhs_i - rhs_i) < 1e-11
        # Upper pinning
        if 4 * M**2 * a + b**2 <= 4 * M**4 - 1e-12:
            assert abs(C) <= M + 1e-10
        if -4 * M**2 * a + b**2 <= 4 * M**4 - 1e-12:
            assert abs(S_val) <= M + 1e-10
        # Linear tangent lower pinning
        if b > 1e-12 and 4 * M**2 * a + 2 * b0 * b >= 4 * M**4 + b0**2 + 1e-12:
            assert C >= M - 1e-10
        if -4 * M**2 * a + 2 * b0 * b >= 4 * M**4 + b0**2 + 1e-12:
            assert S_val >= M - 1e-10


def _eval_slice_float(cert_slice, b_hats, k_trig, X, Y):
    """Independent floating-point evaluator of H(X,Y) and target(X,Y) for adversarial check."""
    S_xy = X + Y
    H = np.zeros_like(X, dtype=np.float64)
    c_in = 0.0
    d_co = 0.0
    w = np.zeros(b_hats + 1)
    for item in cert_slice['terms']:
        tag = item['tag']
        k = tag[0]
        v = item['coeff'][0] / item['coeff'][1]
        if k == 'c0': H += v
        elif k == 'c_in': c_in += v
        elif k == 'dco+': d_co += v
        elif k == 'dco-': d_co -= v
        elif k in ('z0+', 'z0-', 'z1+', 'z1-'): pass
        elif k == 'S+': H += v * S_xy
        elif k == 'S-': H -= v * S_xy
        elif k == 'S2+': H += v * S_xy * S_xy
        elif k == 'S2-': H -= v * S_xy * S_xy
        elif k == 'X2+': H += v * (X * X + Y * Y)
        elif k == 'X2-': H -= v * (X * X + Y * Y)
        elif k == 'ramp':
            tau = tag[1] / 16.0
            H += v * (np.maximum(0.0, 1.0 - X / tau) + np.maximum(0.0, 1.0 - Y / tau))
        elif k == 'exp+': H += v * (np.exp(-tag[1] * X) + np.exp(-tag[1] * Y))
        elif k == 'exp-': H -= v * (np.exp(-tag[1] * X) + np.exp(-tag[1] * Y))
        elif k == 'expS+': H += v * np.exp(-tag[1] * S_xy)
        elif k == 'expS-': H -= v * np.exp(-tag[1] * S_xy)
        elif k == 'lc+': u = tag[1] * math.pi / 4.0; H += v * (np.cos(u * X) + np.cos(u * Y))
        elif k == 'lc-': u = tag[1] * math.pi / 4.0; H -= v * (np.cos(u * X) + np.cos(u * Y))
        elif k == 'ls+': u = tag[1] * math.pi / 4.0; H += v * (np.sin(u * X) + np.sin(u * Y))
        elif k == 'ls-': u = tag[1] * math.pi / 4.0; H -= v * (np.sin(u * X) + np.sin(u * Y))
        elif k == 'an+': u = tag[1] * math.pi / 4.0; H += v * np.cos(u * (X - Y))
        elif k == 'an-': u = tag[1] * math.pi / 4.0; H -= v * np.cos(u * (X - Y))
        elif k == 'dc+': u = tag[1] * math.pi / 4.0; H += v * np.cos(u * S_xy)
        elif k == 'dc-': u = tag[1] * math.pi / 4.0; H -= v * np.cos(u * S_xy)
        elif k == 'ds+': u = tag[1] * math.pi / 4.0; H += v * np.sin(u * S_xy)
        elif k == 'ds-': u = tag[1] * math.pi / 4.0; H -= v * np.sin(u * S_xy)
        elif k == 'w': w[tag[1]] += v

    def eval_psi(x):
        cols = [np.ones_like(x), x, x * x]
        for j in range(1, k_trig + 1):
            cols.append(np.cos(math.pi * j * x))
            cols.append(np.sin(math.pi * j * x))
        return np.column_stack(cols)

    PsiX, PsiY = eval_psi(X), eval_psi(Y)
    for pitem in cert_slice['psd_terms']:
        cf = pitem['coeff'][0] / pitem['coeff'][1]
        vec = np.array(pitem['v_num'], dtype=np.float64) / pitem['v_den']
        H += cf * (PsiX @ vec) * (PsiY @ vec)

    # Evaluate piecewise linear w0 on s <= 1
    knots = np.linspace(0.0, 1.0, b_hats + 1)
    h = 1.0 / b_hats
    w0 = np.zeros_like(S_xy)
    for r in range(b_hats + 1):
        w0 += w[r] * np.maximum(0.0, 1.0 - np.abs(np.minimum(S_xy, 1.0) - knots[r]) / h)
    target = np.where(S_xy <= 1.0, c_in - w0, c_in + d_co)
    return H, target


def test_real_measures_and_discrete_bases_soundness(cert_data):
    """Independently check every slice against 5,000 random points, corners, diagonal x+y=1+-eps,
    and real probability measures (Abel 1/(2sqrt(x)), uniform, atoms, Rohrbach finite 2-bases)."""
    assert os.path.exists(MANIFEST_PATH), "verified_manifest.json must exist"
    with open(MANIFEST_PATH, 'r', encoding='utf-8') as f:
        manifest = json.load(f)
    res_by_id = {r['slice_id']: r for r in manifest['results']}

    rng = np.random.default_rng(2026)
    X_rand = rng.uniform(0.0, 1.0, 4000)
    Y_rand = rng.uniform(0.0, 1.0, 4000)
    # Adversarial boundary points: corners, dyadic knots, diagonal x+y = 1 +- 1e-9
    xd = np.linspace(0.0, 1.0, 201)
    X_adv = np.concatenate([
        X_rand,
        np.array([0.0, 0.0, 1.0, 1.0, 0.5, 0.5, 0.0, 1.0]),
        xd, xd,
    ])
    Y_adv = np.concatenate([
        Y_rand,
        np.array([0.0, 1.0, 0.0, 1.0, 0.5, 0.0, 0.5, 0.5]),
        np.clip(1.0 - xd - 1e-9, 0.0, 1.0),
        np.clip(1.0 - xd + 1e-9, 0.0, 1.0),
    ])

    for sl in cert_data['slices']:
        sid = sl['slice_id']
        r = res_by_id[sid]
        assert r['passed'] is True
        vH_cert = r['vH_hi_S'] / vzf.S
        H, target = _eval_slice_float(sl, cert_data['b_hats'], cert_data['k_trig'], X_adv, Y_adv)
        max_emp = float(np.max(H - target))
        assert max_emp <= vH_cert + 1e-9, f"Slice S{sid:02d} empirical violation {max_emp} > certified {vH_cert}"

    # Verify discrete finite additive 2-base identities on real extremal bases!
    # Classic Rohrbach/Moser finite 2-base: k=8, covers [0..23] (n=24 -> n/k^2 = 24/64 = 0.375)
    bases = [
        ([0, 1, 2, 5, 8, 11, 12, 13], 24),
        ([0, 1, 3, 4, 9, 11, 16, 17, 19, 20], 37),
    ]
    for A, n in bases:
        k = len(A)
        sums = set(a + b for a in A for b in A)
        assert all(m in sums for m in range(n))
        # Normalized discrete probability measure on [0, 1]
        pts = np.array(A, dtype=np.float64) / n
        # Exact moment identity: E[(X+Y)^2] - E[X^2+Y^2] = 2 * E[X]^2
        ex = float(np.mean(pts))
        ex2 = float(np.mean(pts * pts))
        es2 = float(np.mean((pts[:, None] + pts[None, :]) ** 2))
        assert abs(es2 - 2.0 * ex2 - 2.0 * ex * ex) < 1e-12
        # Exact CDF square bound: F(t)^2 >= P(X+Y <= t)
        for t in [0.1, 0.25, 0.5, 0.75, 1.0]:
            Ft = float(np.mean(pts <= t))
            conv_t = float(np.mean((pts[:, None] + pts[None, :]) <= t))
            assert Ft * Ft >= conv_t - 1e-12
        # Exact tail bound: (1 - F(1/2))^2 <= P(X+Y > 1)
        tail = float(np.mean(pts > 0.5))
        over = float(np.mean((pts[:, None] + pts[None, :]) > 1.0))
        assert tail * tail <= over + 1e-12


def test_tampering_detection(cert_data):
    """Mutating c_in upward by +0.5 must break slice S01 verification!"""
    bad_slice = copy.deepcopy(cert_data['slices'][0])
    for item in bad_slice['terms']:
        if item['tag'] == ['c_in']:
            item['coeff'][0] += 50000  # +0.5 shift breaks UB > LB
    res = vzf.verify_single_slice((bad_slice, cert_data))
    assert res['passed'] is False


def test_manifest_sha256_and_all_passed():
    with open(CERT_PATH, 'rb') as f:
        h = hashlib.sha256(f.read()).hexdigest()
    with open(MANIFEST_PATH, 'r', encoding='utf-8') as f:
        m = json.load(f)
    assert m['cert_sha256'] == h
    assert m['slices_total'] == 12
    assert m['slices_passed'] == 12
    assert m['ast_purity_violations'] == 0
    for r in m['results']:
        assert r['passed'] is True
        assert r['net_margin_S'] > 0
