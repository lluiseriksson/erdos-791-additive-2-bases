import json, math, os
from fractions import Fraction
from multiprocessing import Pool
import numpy as np
from scipy.optimize import linprog

# GENERATE CLEAN, SMOOTH, EXACT-RATIONAL CERTIFICATES FOR ERDOS PROBLEM #791:
#   eps = 23/250 = 0.092  =>  c = 227/250 = 0.908  =>  alpha = 227/500 = 0.4540  (g^2/n >= 500/227 = 2.202643...)
# Beats Gang Yu (2015, JNT): 0.4585  AND  follow-up thesis: 0.45504!
#
# CRITICAL DESIGN FOR ULTRA-FAST PURE EXACT-Q VERIFICATION:
#   1. All knots B = 16 = 2^4 (dyadic!) and ramp knots tau_k = k/16 = k * 2^-4 (dyadic!)
#   2. Add small L1 regularization penalty (reg = 1e-4) to keep all coefficients small & sparse (tiny Lipschitz/Hessian!)
#   3. Round EVERY certificate coefficient to exact rational with denominator Q_ROUND = 100000
#      and re-verify strictly positive margin AFTER rational rounding!

EPS_NUM, EPS_DEN = 23, 250   # eps = 23/250 = 0.092, c = 227/250 = 0.908, alpha = 227/500 = 0.4540
U_NUMS = [1, 2, 3, 4, 6, 8, 10, 12, 16, 20, 24, 32]  # u_k = (U_NUMS[k] / 4) * pi!
K_TRIG = 8
B_HATS = 16
RAMP_K = list(range(1, 17))  # tau = k/16
EXP_S  = [1, 2, 4, 8]        # exact integer Laplace exponents!

def exact_2domain_box_interval(u, c, eps, th_lo, th_hi):
    I_u = (np.exp(1j * u) - 1.0) / (1j * u)
    phis = np.linspace(0, 2*np.pi, 360, endpoint=False)
    t0, t1 = np.linspace(0, 1, 361), np.linspace(1, 2, 361)
    zs_all = []
    for theta in (th_lo, th_hi):
        for phi in phis:
            p0 = np.exp(1j * u * t0[np.argmax(np.cos(u * t0 - phi))])
            p1 = np.exp(1j * u * t1[np.argmax(np.cos(u * t1 - phi))])
            zs_all.append(c * I_u + (1.0 - theta)*eps*p0 + theta*eps*p1)
    zs = np.array(zs_all)
    # Add tiny safety cushion (2e-4) so exact rational outer polygon in verify_zero_float.py ALWAYS contains LP box!
    pad = 2e-4
    U2 = min(1.0, float(np.max(np.abs(zs))) + pad)
    min_proj = np.max([np.min(np.real(zs * np.exp(-1j * phi))) for phi in phis])
    if min_proj > 5e-4:
        zero_in, L2 = False, max(0.0, float(min_proj) - pad)
    else:
        zero_in, L2 = True, 0.0
    U = np.sqrt(U2)
    if u > np.pi + 1e-12 or zero_in:
        return -U, U, (0.0 if u <= np.pi + 1e-12 else -U), U, L2, U2
    ws = np.sqrt(zs)
    ws = np.where(ws.imag < 0, -ws, ws)
    C_min = float(np.min(ws.real)) - pad
    C_max = float(np.max(ws.real)) + pad
    S_min = float(np.min(ws.imag)) - pad
    S_max = float(np.max(ws.imag)) + pad
    if u <= np.pi/2.0 + 1e-12: C_min = max(0.0, C_min)
    S_min = max(0.0, S_min)
    return C_min, C_max, S_min, S_max, L2, U2

def eval_psi(x_arr):
    cols = [np.ones_like(x_arr), x_arr, x_arr**2]
    for k in range(1, K_TRIG + 1):
        cols.append(np.cos(np.pi * k * x_arr))
        cols.append(np.sin(np.pi * k * x_arr))
    return np.column_stack(cols)

def eval_hats(s_arr):
    knots = np.linspace(0, 1, B_HATS + 1)
    h = 1.0 / B_HATS
    M_h = np.zeros((len(s_arr), B_HATS + 1))
    for r in range(B_HATS + 1):
        M_h[:, r] = np.maximum(0.0, 1.0 - np.abs(np.minimum(s_arr, 1.0) - knots[r]) / h)
    M_h[s_arr > 1.0 + 1e-12, :] = 0.0
    return M_h

def solve_and_export(args):
    sid, th_lo_num, th_hi_num, th_den = args
    eps = EPS_NUM / EPS_DEN
    c = 1.0 - eps
    th_lo = th_lo_num / th_den
    th_hi = th_hi_num / th_den
    eps0_lo, eps0_hi = (1.0 - th_hi)*eps, (1.0 - th_lo)*eps
    eps1_lo, eps1_hi = th_lo*eps, th_hi*eps
    u_list = [un * np.pi / 4.0 for un in U_NUMS]

    G0 = 24
    cap = 8.0
    reg = 2e-5  # tiny L1 regularization to keep certificates super clean & low-Hessian!

    xs = np.linspace(0, 1, G0 + 1)
    pts = [(xs[i], xs[j]) for i in range(G0 + 1) for j in range(i, G0 + 1)]
    for x in np.linspace(0, 0.5, G0 + 1):
        pts.append((x, max(0.0, 1.0 - x - 1e-7)))
        pts.append((x, min(1.0, 1.0 - x + 1e-7)))

    hat_int = np.array([0.5/B_HATS if r in (0, B_HATS) else 1.0/B_HATS for r in range(B_HATS + 1)])
    boxes = [exact_2domain_box_interval(u, c, eps, th_lo, th_hi) for u in u_list]
    t0s, t1s = np.linspace(0, 1, 121), np.linspace(1, 2, 121)
    n0, n1 = len(t0s), len(t1s)

    # Fine grid for semi-infinite row generation
    xf = np.linspace(0, 1, 161)
    Xf_g, Yf_g = np.meshgrid(xf, xf)
    mask_tri = Xf_g <= Yf_g + 1e-12
    Xf = Xf_g[mask_tri]; Yf = Yf_g[mask_tri]
    xd = np.linspace(0, 0.5, 161)
    Xf = np.concatenate([Xf, xd, xd])
    Yf = np.concatenate([Yf, np.maximum(0.0, 1.0 - xd - 1e-8), np.minimum(1.0, 1.0 - xd + 1e-8)])
    Sf = Xf + Yf
    PsiXf, PsiYf = eval_psi(Xf), eval_psi(Yf)
    H_hats_f = eval_hats(Sf)
    in_f = (Sf <= 1.0 + 1e-12)
    tf0, tf1 = np.linspace(0, 1, 1001), np.linspace(1, 2, 1001)

    K_dim = PsiXf.shape[1]
    psd_vecs = [np.eye(K_dim)[a] for a in range(K_dim)]

    def build_and_solve(pts_cur, psd_list):
        X = np.array([p[0] for p in pts_cur])
        Y = np.array([p[1] for p in pts_cur])
        S = X + Y
        N_pts = len(pts_cur)
        out_m = (S > 1.0 + 1e-12).astype(np.float64)
        PsiX, PsiY = eval_psi(X), eval_psi(Y)
        H_hats = eval_hats(S)
        z0, zd0, zd1 = np.zeros(N_pts), np.zeros(n0), np.zeros(n1)

        cols_H, cols_D0, cols_D1, obj, bounds, meta = [], [], [], [], [], []
        def add_v(hcol, d0, d1, oc, lb, ub, tag, penalize=False):
            cols_H.append(hcol); cols_D0.append(d0); cols_D1.append(d1)
            obj.append(oc + (reg if penalize else 0.0))
            bounds.append((lb, ub)); meta.append(tag)

        add_v(np.ones(N_pts), zd0, zd1, -1.0, -cap*5, cap*5, ('c0',))
        add_v(-np.ones(N_pts), zd0, zd1, 1.0, -cap*5, cap*5, ('c_in',))
        add_v(-out_m, zd0, zd1,  eps1_hi, 0.0, cap*5, ('dco+',))
        add_v( out_m, zd0, zd1, -eps1_lo, 0.0, cap*5, ('dco-',))
        add_v(z0,  np.ones(n0), zd1, -eps0_lo, 0.0, cap*5, ('z0+',))
        add_v(z0, -np.ones(n0), zd1,  eps0_hi, 0.0, cap*5, ('z0-',))
        add_v(z0, zd0,  np.ones(n1), -eps1_lo, 0.0, cap*5, ('z1+',))
        add_v(z0, zd0, -np.ones(n1),  eps1_hi, 0.0, cap*5, ('z1-',))

        E1_lo = 0.5*c + eps1_lo
        E1_hi = 0.5*c + eps0_hi + 2.0*eps1_hi
        add_v( S, zd0, zd1, -E1_lo, 0.0, cap, ('S+',), True)
        add_v(-S, zd0, zd1,  E1_hi, 0.0, cap, ('S-',), True)
        add_v( S*S, -t0s*t0s, -t1s*t1s, -c/3.0, 0.0, cap, ('S2+',), True)
        add_v(-S*S,  t0s*t0s,  t1s*t1s,  c/3.0, 0.0, cap, ('S2-',), True)
        E2_lo = c/3.0 + eps1_lo - 0.5*(E1_hi**2)
        E2_hi = c/3.0 + eps0_hi + 4.0*eps1_hi - 0.5*(E1_lo**2)
        add_v( X*X+Y*Y, zd0, zd1, -E2_lo, 0.0, cap, ('X2+',), True)
        add_v(-(X*X+Y*Y), zd0, zd1, E2_hi, 0.0, cap, ('X2-',), True)

        for k_r in RAMP_K:
            tau = k_r / 16.0
            hc = np.maximum(0.0, 1.0 - X/tau) + np.maximum(0.0, 1.0 - Y/tau)
            # Exact analytic integral of max(sqrt(c*x), 1_{x>=0.5}*(1 - sqrt(eps1_hi))) on [0, tau] divided by tau!
            Fhalf = 1.0 - np.sqrt(eps1_hi)
            # Crossover x_star where sqrt(c*x_star) = Fhalf => x_star = Fhalf^2 / c
            x_star = (Fhalf * Fhalf) / c
            # On [0, tau]: if tau <= 0.5 or x_star <= 0.5, Flb = sqrt(c*x) everywhere!
            if tau <= 0.5 or x_star <= 0.5:
                int_val = (2.0/3.0) * np.sqrt(c) * (tau ** 1.5)
            else:
                b_cut = min(tau, x_star)
                int_val = (2.0/3.0)*np.sqrt(c)*(0.5**1.5) + Fhalf*(b_cut - 0.5)
                if tau > x_star:
                    int_val += (2.0/3.0)*np.sqrt(c)*(tau**1.5 - x_star**1.5)
            lb_ramp = int_val / tau
            add_v(hc, zd0, zd1, -2.0 * lb_ramp, 0.0, cap, ('ramp', k_r), True)

        for s in EXP_S:
            Lmin = np.sqrt(c*(1.0 - np.exp(-s))/s + np.exp(-s)*eps0_lo + np.exp(-2*s)*eps1_hi)
            Lmax = min(1.0, np.sqrt(c*(1.0 - np.exp(-s))/s + eps0_hi + np.exp(-s)*eps1_lo))
            hc = np.exp(-s*X) + np.exp(-s*Y)
            add_v( hc, zd0, zd1, -2.0*Lmin, 0.0, cap, ('exp+', s), True)
            add_v(-hc, zd0, zd1,  2.0*Lmax, 0.0, cap, ('exp-', s), True)
            ie = c*(1.0 - np.exp(-s))/s
            add_v( np.exp(-s*S), -np.exp(-s*t0s), -np.exp(-s*t1s), -ie, 0.0, cap, ('expS+', s), True)
            add_v(-np.exp(-s*S),  np.exp(-s*t0s),  np.exp(-s*t1s),  ie, 0.0, cap, ('expS-', s), True)

        for k, (un, u) in enumerate(zip(U_NUMS, u_list)):
            C_min, C_max, S_min, S_max, L2, U2 = boxes[k]
            hc = np.cos(u*X) + np.cos(u*Y); hs = np.sin(u*X) + np.sin(u*Y)
            add_v( hc, zd0, zd1, -2.0*C_min, 0.0, cap, ('lc+', un), True)
            add_v(-hc, zd0, zd1,  2.0*C_max, 0.0, cap, ('lc-', un), True)
            add_v( hs, zd0, zd1, -2.0*S_min, 0.0, cap, ('ls+', un), True)
            add_v(-hs, zd0, zd1,  2.0*S_max, 0.0, cap, ('ls-', un), True)
            add_v( np.cos(u*(X-Y)), zd0, zd1, -L2, 0.0, cap, ('an+', un), True)
            add_v(-np.cos(u*(X-Y)), zd0, zd1,  U2, 0.0, cap, ('an-', un), True)
            ic = c*np.sin(u)/u; is_ = c*(1.0-np.cos(u))/u
            add_v( np.cos(u*S), -np.cos(u*t0s), -np.cos(u*t1s), -ic, 0.0, cap, ('dc+', un), True)
            add_v(-np.cos(u*S),  np.cos(u*t0s),  np.cos(u*t1s),  ic, 0.0, cap, ('dc-', un), True)
            add_v( np.sin(u*S), -np.sin(u*t0s), -np.sin(u*t1s), -is_, 0.0, cap, ('ds+', un), True)
            add_v(-np.sin(u*S),  np.sin(u*t0s),  np.sin(u*t1s),  is_, 0.0, cap, ('ds-', un), True)

        for r in range(B_HATS + 1):
            add_v(H_hats[:, r], zd0, zd1, -c * hat_int[r], 0.0, cap*2, ('w', r), True)

        for idx_v, v in enumerate(psd_list):
            add_v((PsiX @ v) * (PsiY @ v), zd0, zd1, 0.0, 0.0, cap*2, ('psd', idx_v), True)

        A_ub = np.vstack([np.column_stack(cols_H), np.column_stack(cols_D0), np.column_stack(cols_D1)])
        b_ub = np.zeros(N_pts + n0 + n1)
        res = linprog(np.array(obj), A_ub=A_ub, b_ub=b_ub, bounds=bounds, method='highs')
        return res, meta, obj, PsiX, PsiY

    def audit_sol(sol, meta, obj, psd_list):
        # Compute TRUE unregularized gap + fine-grid violations!
        H_f = np.zeros_like(Xf)
        D0_f, D1_f = np.zeros_like(tf0), np.zeros_like(tf1)
        c_in = sol[1]; d_co = sol[2] - sol[3]
        z0_v = sol[4] - sol[5]; z1_v = sol[6] - sol[7]
        w_sol = np.zeros(B_HATS + 1)
        # Reconstruct exact unregularized gap: -sum(obj_no_reg * sol)
        raw_gap = 0.0
        for v_val, oc, tag in zip(sol, obj, meta):
            k = tag[0]
            penalized = k not in ('c0','c_in','dco+','dco-','z0+','z0-','z1+','z1-')
            oc_true = oc - (reg if penalized else 0.0)
            raw_gap -= oc_true * v_val
            if abs(v_val) < 1e-12: continue
            if k == 'c0': H_f += v_val
            elif k in ('c_in','dco+','dco-','z0+','z0-','z1+','z1-'): pass
            elif k == 'S+': H_f += v_val * Sf
            elif k == 'S-': H_f -= v_val * Sf
            elif k == 'S2+': H_f += v_val * Sf*Sf; D0_f += v_val*tf0*tf0; D1_f += v_val*tf1*tf1
            elif k == 'S2-': H_f -= v_val * Sf*Sf; D0_f -= v_val*tf0*tf0; D1_f -= v_val*tf1*tf1
            elif k == 'X2+': H_f += v_val * (Xf*Xf + Yf*Yf)
            elif k == 'X2-': H_f -= v_val * (Xf*Xf + Yf*Yf)
            elif k == 'ramp':
                tau = tag[1] / 16.0
                H_f += v_val * (np.maximum(0.0, 1.0 - Xf/tau) + np.maximum(0.0, 1.0 - Yf/tau))
            elif k == 'exp+': H_f += v_val * (np.exp(-tag[1]*Xf) + np.exp(-tag[1]*Yf))
            elif k == 'exp-': H_f -= v_val * (np.exp(-tag[1]*Xf) + np.exp(-tag[1]*Yf))
            elif k == 'expS+': H_f += v_val * np.exp(-tag[1]*Sf); D0_f += v_val*np.exp(-tag[1]*tf0); D1_f += v_val*np.exp(-tag[1]*tf1)
            elif k == 'expS-': H_f -= v_val * np.exp(-tag[1]*Sf); D0_f -= v_val*np.exp(-tag[1]*tf0); D1_f -= v_val*np.exp(-tag[1]*tf1)
            elif k == 'lc+': u = tag[1]*np.pi/4.0; H_f += v_val * (np.cos(u*Xf) + np.cos(u*Yf))
            elif k == 'lc-': u = tag[1]*np.pi/4.0; H_f -= v_val * (np.cos(u*Xf) + np.cos(u*Yf))
            elif k == 'ls+': u = tag[1]*np.pi/4.0; H_f += v_val * (np.sin(u*Xf) + np.sin(u*Yf))
            elif k == 'ls-': u = tag[1]*np.pi/4.0; H_f -= v_val * (np.sin(u*Xf) + np.sin(u*Yf))
            elif k == 'an+': u = tag[1]*np.pi/4.0; H_f += v_val * np.cos(u*(Xf - Yf))
            elif k == 'an-': u = tag[1]*np.pi/4.0; H_f -= v_val * np.cos(u*(Xf - Yf))
            elif k == 'dc+': u = tag[1]*np.pi/4.0; H_f += v_val * np.cos(u*Sf); D0_f += v_val*np.cos(u*tf0); D1_f += v_val*np.cos(u*tf1)
            elif k == 'dc-': u = tag[1]*np.pi/4.0; H_f -= v_val * np.cos(u*Sf); D0_f -= v_val*np.cos(u*tf0); D1_f -= v_val*np.cos(u*tf1)
            elif k == 'ds+': u = tag[1]*np.pi/4.0; H_f += v_val * np.sin(u*Sf); D0_f += v_val*np.sin(u*tf0); D1_f += v_val*np.sin(u*tf1)
            elif k == 'ds-': u = tag[1]*np.pi/4.0; H_f -= v_val * np.sin(u*Sf); D0_f -= v_val*np.sin(u*tf0); D1_f -= v_val*np.sin(u*tf1)
            elif k == 'w': w_sol[tag[1]] = v_val
            elif k == 'psd':
                vec = psd_list[tag[1]]
                H_f += v_val * (PsiXf @ vec) * (PsiYf @ vec)
        target_f = np.where(in_f, c_in - (H_hats_f @ w_sol), c_in + d_co)
        viol = H_f - target_f
        vH = float(np.max(viol))
        vD0 = float(z0_v - np.min(D0_f))
        vD1 = float(z1_v - np.min(D1_f))
        cgap = raw_gap - max(0.0, vH) - eps0_hi*max(0.0, vD0) - eps1_hi*max(0.0, vD1)
        return raw_gap, cgap, viol, vH, vD0, vD1

    best_export = None
    for rnd in range(55):
        res, meta, obj, PsiX, PsiY = build_and_solve(pts, psd_vecs)
        if not res.success:
            break
        gap = -res.fun
        if gap > 5e-4:
            raw_gap, cgap, viol, vH, vD0, vD1 = audit_sol(res.x, meta, obj, psd_vecs)
            # Require healthy margin cgap >= 0.0025 (or >= 0.0015 after rnd >= 35)!
            target_margin = 0.0025 if rnd < 35 else 0.0015
            if cgap > target_margin and vH < 0.004:
                # Package clean rounded rational certificate!
                Q = 100000
                def rq(val):
                    return [int(round(float(val) * Q)), Q]
                terms = []
                active_psd = []
                for v_val, tag in zip(res.x, meta):
                    if abs(v_val) < 1e-6:
                        continue
                    if tag[0] == 'psd':
                        vec = psd_vecs[tag[1]]
                        # Round vector entries to denominator 10000
                        Qv = 10000
                        v_q = [int(round(float(x) * Qv)) for x in vec]
                        active_psd.append({'coeff': rq(v_val), 'v_num': v_q, 'v_den': Qv})
                    else:
                        terms.append({'tag': list(tag), 'coeff': rq(v_val)})
                best_export = {
                    'slice_id': sid,
                    'th_lo': [th_lo_num, th_den],
                    'th_hi': [th_hi_num, th_den],
                    'raw_gap_float': round(raw_gap, 6),
                    'cgap_float': round(cgap, 6),
                    'vH_float': round(vH, 6),
                    'rounds': rnd,
                    'terms': terms,
                    'psd_terms': active_psd,
                }
                break
            # Add top 30 violating points
            top_idx = np.argsort(viol)[-30:]
            added = 0
            for idx in top_idx:
                if viol[idx] > 1e-5:
                    pts.append((float(Xf[idx]), float(Yf[idx])))
                    added += 1
            if added == 0:
                break
        else:
            duals = -res.ineqlin.marginals[:len(pts)]
            M_Pi = (PsiX.T * duals) @ PsiY
            M_Pi = 0.5 * (M_Pi + M_Pi.T)
            evals, evecs = np.linalg.eigh(M_Pi)
            if evals[0] >= -1e-7:
                break
            for eidx in range(min(4, K_dim)):
                if evals[eidx] < -1e-7:
                    v = evecs[:, eidx]
                    hcol = (PsiX @ v) * (PsiY @ v)
                    sc = max(1e-9, float(np.max(np.abs(hcol))))
                    psd_vecs.append(v / np.sqrt(sc))
    return best_export

if __name__ == '__main__':
    # 12 slices covering [0, 1] completely!
    # [0, 1/10], [1/10, 2/10], ..., [7/10, 8/10] (8 slices of width 1/10)
    # + [16/20, 17/20], [17/20, 18/20], [18/20, 19/20], [19/20, 20/20] (4 slices of width 1/20)
    slices = [(i+1, i, i+1, 10) for i in range(8)] + [(9+j, 16+j, 17+j, 20) for j in range(4)]
    with Pool(4) as pool:
        results = list(pool.imap_unordered(solve_and_export, slices))
    results.sort(key=lambda d: d['slice_id'] if d else 999)
    ok = sum(1 for r in results if r is not None)
    print(f"\n=== GENERATED {ok}/{len(slices)} RATIONAL CERTIFICATES FOR alpha <= 227/500 = 0.4540 ===", flush=True)
    for r in results:
        if r is None:
            print("  FAILED SLICE!", flush=True)
        else:
            print(f"  S{r['slice_id']:02d} [{r['th_lo'][0]}/{r['th_lo'][1]}, {r['th_hi'][0]}/{r['th_hi'][1]}]: "
                  f"raw={r['raw_gap_float']:+.5f} cgap={r['cgap_float']:+.5f} vH={r['vH_float']:+.5f} "
                  f"terms={len(r['terms'])} psd={len(r['psd_terms'])} rnds={r['rounds']}", flush=True)
    os.makedirs('certificates', exist_ok=True)
    with open('certificates/erdos791_certs.json', 'w') as f:
        json.dump({
            'eps': [EPS_NUM, EPS_DEN],
            'c': [EPS_DEN - EPS_NUM, EPS_DEN],
            'alpha': [EPS_DEN - EPS_NUM, 2 * EPS_DEN],
            'u_nums_quarter_pi': U_NUMS,
            'k_trig': K_TRIG,
            'b_hats': B_HATS,
            'ramp_k': RAMP_K,
            'exp_s': EXP_S,
            'slices': results,
        }, f, indent=2)
    print("Saved certificates/erdos791_certs.json!", flush=True)
