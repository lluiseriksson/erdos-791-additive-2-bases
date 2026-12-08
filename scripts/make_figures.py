"""Generate 3 publication-grade 300-DPI figures for the Erdos Problem #791 paper."""

import json
import math
import os
import sys
from fractions import Fraction

import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
CERT_PATH = os.path.join(ROOT, 'certificates', 'erdos791_certs.json')
MANIFEST_PATH = os.path.join(ROOT, 'certificates', 'verified_manifest.json')
FIG_DIR = os.path.join(ROOT, 'figures')
os.makedirs(FIG_DIR, exist_ok=True)

plt.rcParams.update({
    'font.family': 'DejaVu Serif',
    'font.size': 9.5,
    'axes.titlesize': 10.5,
    'axes.labelsize': 9.5,
    'xtick.labelsize': 8.5,
    'ytick.labelsize': 8.5,
    'legend.fontsize': 8.2,
    'figure.dpi': 300,
    'savefig.dpi': 300,
    'axes.spines.top': False,
    'axes.spines.right': False,
})


def make_fig1():
    """Fig 1: 89-Year Historical Trajectory (1937-2026) + Ablation Ladder."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={'width_ratios': [1.35, 1.0]})

    records = [
        (1937, 0.4992, 'Rohrbach (1937)'),
        (1960, 0.4903, 'Moser (1960)'),
        (1960.8, 0.4867, 'Riddell (1960)'),
        (1969, 0.4847, 'Moser-Pounder-Riddell (1969)'),
        (1969.8, 0.4802, 'Klotz (1969)'),
        (2006, 0.4789, 'Gunturk-Nathanson (2006)'),
        (2009, 0.46972, 'Yu (2009)'),
        (2015, 0.4585, 'Yu (2015, JNT)'),
        (2016, 0.45504, 'Alzahrani (2016)'),
        (2026, 0.4540, 'This work (2026): 227/500'),
    ]
    yrs = [r[0] for r in records]
    vals = [r[1] for r in records]

    ax1.step(yrs[:-1], vals[:-1], where='post', color='#4C72B0', lw=1.6, alpha=0.85, label='Prior upper bounds')
    ax1.scatter(yrs[:-1], vals[:-1], color='#4C72B0', s=32, zorder=4)
    ax1.plot([yrs[-2], yrs[-1]], [vals[-2], vals[-1]], color='#C44E52', lw=1.8, ls='--')
    ax1.scatter([yrs[-1]], [vals[-1]], color='#C44E52', s=95, marker='*', zorder=6, label='This work: 227/500 = 0.4540')

    # Clean non-overlapping annotations
    annots = [
        (1937, 0.4992, 'Rohrbach 1937\n(0.4992)', (8, -26)),
        (1960.8, 0.4867, 'Moser/Riddell\n1960 (0.4867)', (-46, -28)),
        (1969.8, 0.4802, 'Klotz 1969\n(0.4802)', (6, -20)),
        (2006, 0.4789, 'GN 2006\n(0.4789)', (-32, 10)),
        (2009, 0.46972, 'Yu 2009\n(0.46972)', (-44, -14)),
        (2015, 0.4585, 'Yu 2015\n(0.4585)', (-46, -12)),
        (2026, 0.4540, '227/500\n(0.4540)', (-48, -26)),
    ]
    for x, y, txt, (dx, dy) in annots:
        ax1.annotate(txt, xy=(x, y), xytext=(dx, dy), textcoords='offset points',
                     fontsize=7.6, color='#222222',
                     arrowprops=dict(arrowstyle='-', color='#888888', lw=0.6))

    ax1.axhline(0.4585, color='#8172B3', lw=0.9, ls=':', alpha=0.8, label='Gang Yu (2015) record (0.4585)')
    ax1.set_xlim(1932, 2033)
    ax1.set_ylim(0.444, 0.506)
    ax1.set_xlabel('Year')
    ax1.set_ylabel(r'Upper bound on $\alpha = \limsup_{k\to\infty} n(2,k)/k^2$')
    ax1.set_title('(a) 89-Year Record History on Erdős Problem #791')
    ax1.grid(True, ls=':', alpha=0.35)
    ax1.legend(loc='lower left', frameon=True, framealpha=0.9)

    # Right panel: Methodological ablation ladder
    stages = [
        'Base Fourier +\nmoments',
        '+ Free weight\n$w_0(t) \\geq 0$',
        '+ 2-domain $\\theta$\nslicing + hull',
        '+ Rank-1 PSD\nSOS cuts\n(This work)',
    ]
    stage_vals = [0.4848, 0.4720, 0.4658, 0.4540]
    colors = ['#8C96A5', '#55A868', '#DD8452', '#C44E52']
    bars = ax2.bar(range(len(stages)), stage_vals, color=colors, width=0.58, edgecolor='#222222', lw=0.7)
    ax2.axhline(0.4585, color='#4C72B0', lw=1.2, ls='--', label='Yu (2015) JNT: 0.4585')
    ax2.axhline(0.45504, color='#8172B3', lw=1.1, ls='-.', label='Alzahrani (2016): 0.45504')
    for b, v in zip(bars, stage_vals):
        ax2.text(b.get_x() + b.get_width() / 2.0, v + 0.0011, f'{v:.4f}',
                 ha='center', va='bottom', fontsize=8.5, fontweight='bold')
    ax2.set_xticks(range(len(stages)))
    ax2.set_xticklabels(stages, fontsize=7.8)
    ax2.set_ylim(0.445, 0.493)
    ax2.set_ylabel(r'Certified upper bound on $\alpha$')
    ax2.set_title('(b) Methodological Ablation Progression')
    ax2.grid(True, axis='y', ls=':', alpha=0.35)
    ax2.legend(loc='upper right', frameon=True, framealpha=0.9)

    plt.tight_layout()
    out = os.path.join(FIG_DIR, 'fig1_record_timeline.png')
    plt.savefig(out, bbox_inches='tight')
    plt.close(fig)
    print(f"Wrote {out}")


def make_fig2(cert_data, manifest):
    """Fig 2: Certified exact-Q margins across all 12 slices + optimal w0(t) profiles."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.1), gridspec_kw={'width_ratios': [1.2, 1.0]})

    S = manifest['scale_S']
    results = sorted(manifest['results'], key=lambda r: r['slice_id'])

    # Left panel: exact pre-margin (LB - UB) and guaranteed certified net margin (LB - UB - vH > 0)
    for idx, r in enumerate(results):
        lo = r['th_lo'][0] / r['th_lo'][1]
        hi = r['th_hi'][0] / r['th_hi'][1]
        net = r['net_margin_S'] / S
        pre = r['pre_margin_S'] / S
        col = '#2E8B57' if hi <= 0.8 + 1e-9 else '#D95F02'
        ax1.bar(lo, pre, width=(hi - lo) * 0.92, align='edge', color=col, alpha=0.28,
                edgecolor=col, lw=1.0,
                label=(r'Pre-margin $\mathrm{LB}-\mathrm{UB}$ (S01–S08)' if idx == 0 else (r'Pre-margin $\mathrm{LB}-\mathrm{UB}$ (S09–S12)' if idx == 8 else None)))
        ax1.bar(lo, net, width=(hi - lo) * 0.92, align='edge', color=col, alpha=0.92,
                edgecolor='#222222', lw=0.7,
                label=(r'Certified net margin $> 0$' if idx == 0 else None))

    ax1.axhline(2e-4, color='#333333', lw=0.9, ls='--', alpha=0.8, label=r'Stopping buffer ($2\times 10^{-4}$)')
    ax1.set_yscale('log')
    ax1.set_xlim(-0.01, 1.01)
    ax1.set_ylim(1e-4, 0.35)
    ax1.set_xlabel(r'Overflow fraction $\theta = \varepsilon_1 / \varepsilon \in [0, 1]$')
    ax1.set_ylabel(r'Exact-$\mathbb{Q}$ certified margin (log scale)')
    ax1.set_title(r'(a) Certified Margins Across $[0, 1]$ ($\alpha = 227/500$)')
    ax1.grid(True, which='both', ls=':', alpha=0.35)
    ax1.legend(loc='upper right', frameon=True, framealpha=0.92, fontsize=7.5)

    # Right panel: optimal nonnegative hat-function weights w0(t) on [0, 1]
    B = cert_data['b_hats']
    knots = np.linspace(0.0, 1.0, B + 1)
    chosen = [
        (1, r'S01: $\theta \in [0, 0.1]$', '#1F77B4', '-'),
        (5, r'S05: $\theta \in [0.4, 0.5]$', '#2CA02C', '--'),
        (9, r'S09: $\theta \in [0.80, 0.85]$', '#FF7F0E', '-.'),
        (12, r'S12: $\theta \in [0.95, 1.00]$', '#D62728', ':'),
    ]
    sl_by_id = {s['slice_id']: s for s in cert_data['slices']}
    for sid, lbl, col, ls in chosen:
        sl = sl_by_id[sid]
        w = np.zeros(B + 1)
        for item in sl['terms']:
            if item['tag'][0] == 'w':
                w[item['tag'][1]] += item['coeff'][0] / item['coeff'][1]
        ax2.plot(knots, w, color=col, ls=ls, lw=1.7, marker='o', ms=3.2, label=lbl)

    ax2.set_xlim(0.0, 1.0)
    ax2.set_ylim(bottom=-0.05)
    ax2.set_xlabel(r'Sum coordinate $t = x + y \in [0, 1]$')
    ax2.set_ylabel(r'Nonnegative dual weight $w_0(t) \geq 0$')
    ax2.set_title(r'(b) Dyadic Hat Profiles $w_0(t)$ Smoothing $x+y=1$')
    ax2.grid(True, ls=':', alpha=0.35)
    ax2.legend(loc='upper right', frameon=True, framealpha=0.9)

    plt.tight_layout()
    out = os.path.join(FIG_DIR, 'fig2_theta_margins_and_w0.png')
    plt.savefig(out, bbox_inches='tight')
    plt.close(fig)
    print(f"Wrote {out}")


def _eval_H_target(cert_slice, b_hats, k_trig, X, Y):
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
        return np.stack(cols, axis=-1)

    PsiX, PsiY = eval_psi(X), eval_psi(Y)
    for pitem in cert_slice['psd_terms']:
        cf = pitem['coeff'][0] / pitem['coeff'][1]
        vec = np.array(pitem['v_num'], dtype=np.float64) / pitem['v_den']
        H += cf * (PsiX @ vec) * (PsiY @ vec)

    knots = np.linspace(0.0, 1.0, b_hats + 1)
    h = 1.0 / b_hats
    w0 = np.zeros_like(S_xy)
    for r in range(b_hats + 1):
        w0 += w[r] * np.maximum(0.0, 1.0 - np.abs(np.minimum(S_xy, 1.0) - knots[r]) / h)
    target = np.where(S_xy <= 1.0, c_in - w0, c_in + d_co)
    return H, target


def make_fig3(cert_data, manifest):
    """Fig 3: 2D Master Dual Certificate Slack (S05) + Parabola-Tangent SOS Pinning Geometry."""
    fig, (ax1, ax2) = plt.subplots(1, 2, figsize=(10.5, 4.3), gridspec_kw={'width_ratios': [1.15, 1.0]})

    # Left panel: 2D dual slack target(x,y) + vH - H(x,y) >= 0 on [0, 1]^2 for Slice S05
    sl = [s for s in cert_data['slices'] if s['slice_id'] == 5][0]
    res = [r for r in manifest['results'] if r['slice_id'] == 5][0]
    vH = res['vH_hi_S'] / manifest['scale_S']

    grid = np.linspace(0.0, 1.0, 241)
    X, Y = np.meshgrid(grid, grid)
    H, target = _eval_H_target(sl, cert_data['b_hats'], cert_data['k_trig'], X, Y)
    slack = (target + vH) - H
    # Clip for clean visualization while highlighting near-zero contact regions
    im = ax1.imshow(np.clip(slack, 0.0, 2.5), origin='lower', extent=[0, 1, 0, 1],
                    cmap='viridis', aspect='equal')
    # Mark discontinuity diagonal x + y = 1 and symmetry diagonal x = y
    ax1.plot([0, 1], [1, 0], color='#FF3333', lw=1.6, ls='--', label=r'Boundary $x+y=1$')
    ax1.plot([0, 1], [0, 1], color='#00D4FF', lw=1.2, ls=':', alpha=0.95, label=r'Symmetry $x=y$')
    cbar = fig.colorbar(im, ax=ax1, fraction=0.046, pad=0.04)
    cbar.set_label(r'Certified slack $\mathrm{target}(x,y) + v_H - H(x,y) \geq 0$')
    ax1.set_xlabel('$x$')
    ax1.set_ylabel('$y$')
    ax1.set_title(r'(a) 2D Dual Slack on $[0,1]^2$ (Slice S05, $\theta \in [0.4, 0.5]$)')
    ax1.legend(loc='upper right', frameon=True, framealpha=0.88, fontsize=8.0)

    # Right panel: 2-Domain Minkowski Hull + Parabola-Tangent SOS Pinning at u = pi/2, S05
    c = 227.0 / 250.0
    eps = 23.0 / 250.0
    u = math.pi / 2.0
    Iu = (np.exp(1j * u) - 1.0) / (1j * u)
    phis = np.linspace(0, 2 * math.pi, 360, endpoint=False)
    t0 = np.linspace(0, 1, 361)
    t1 = np.linspace(1, 2, 361)
    # Build convex hull boundary of Z for theta in [0.4, 0.5]
    hull_pts = []
    for phi in phis:
        best_val = -1e9
        best_z = 0j
        for th in (0.4, 0.5):
            p0 = np.exp(1j * u * t0[np.argmax(np.cos(u * t0 - phi))])
            p1 = np.exp(1j * u * t1[np.argmax(np.cos(u * t1 - phi))])
            z = c * Iu + (1.0 - th) * eps * p0 + th * eps * p1
            val = np.real(z * np.exp(-1j * phi))
            if val > best_val:
                best_val = val
                best_z = z
        hull_pts.append(best_z)
    hull_pts.append(hull_pts[0])
    hz = np.array(hull_pts)

    ax2.fill(hz.real, hz.imag, color='#4C72B0', alpha=0.25, label=r'2-domain hull $\mathcal{Z}(\pi/2, [0.4, 0.5])$')
    ax2.plot(hz.real, hz.imag, color='#1F4E79', lw=1.7)
    ax2.scatter([c * Iu.real], [c * Iu.imag], color='#1F4E79', s=36, zorder=5, label=r'Lebesgue center $c I_u$')

    # Compute exact C_min, C_max on hull
    ws = np.sqrt(hz)
    ws = np.where(ws.imag < 0, -ws, ws)
    idx_min = int(np.argmin(ws.real))
    C_min = float(ws[idx_min].real) - 0.002
    C_max = float(np.max(ws.real)) + 0.002
    b0 = float(hz[idx_min].imag)

    # Plot upper parabola: a = M^2 - b^2 / (4 M^2) for M = C_max
    bs = np.linspace(0.35, 0.78, 300)
    a_upper = C_max**2 - (bs**2) / (4.0 * C_max**2)
    a_lower_par = C_min**2 - (bs**2) / (4.0 * C_min**2)
    a_tan = (4.0 * C_min**4 + b0**2 - 2.0 * b0 * bs) / (4.0 * C_min**2)

    ax2.plot(a_upper, bs, color='#D62728', lw=1.6, ls='--',
             label=rf'Upper parabola $C \leq {C_max:.3f}$')
    ax2.plot(a_lower_par, bs, color='#2CA02C', lw=1.2, ls=':', alpha=0.85,
             label=rf'Lower parabola $C \geq {C_min:.3f}$')
    ax2.plot(a_tan, bs, color='#2CA02C', lw=1.8, ls='-',
             label='Linear tangent SOS certificate')

    ax2.set_xlim(0.42, 0.72)
    ax2.set_ylim(0.38, 0.75)
    ax2.set_xlabel(r'$a = \mathrm{Re}(\hat{\mu}(u)^2) = C^2 - S^2$')
    ax2.set_ylabel(r'$b = \mathrm{Im}(\hat{\mu}(u)^2) = 2CS$')
    ax2.set_title(r'(b) Algebraic Parabola-Tangent Pinning ($u = \pi/2$)')
    ax2.grid(True, ls=':', alpha=0.35)
    ax2.legend(loc='lower left', frameon=True, framealpha=0.9, fontsize=7.6)

    plt.tight_layout()
    out = os.path.join(FIG_DIR, 'fig3_2d_duality_surface.png')
    plt.savefig(out, bbox_inches='tight')
    plt.close(fig)
    print(f"Wrote {out}")


def main():
    with open(CERT_PATH, 'r', encoding='utf-8') as f:
        cert_data = json.load(f)
    with open(MANIFEST_PATH, 'r', encoding='utf-8') as f:
        manifest = json.load(f)
    make_fig1()
    make_fig2(cert_data, manifest)
    make_fig3(cert_data, manifest)
    print("ALL 3 FIGURES GENERATED SUCCESSFULLY!")


if __name__ == '__main__':
    main()
