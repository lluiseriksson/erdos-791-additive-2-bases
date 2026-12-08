# Erdős Problem #791 — Two-Domain Pinned-Phase Semidefinite Duality Bound

[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Exact-$\mathbb{Q}$ and Lean 4.36.0 certified proof of a new upper bound for **Erdős Problem #791** (Rohrbach, 1937) on finite additive 2-bases $A \subseteq \{0, 1, \dots, n-1\}$ with $\{0, 1, \dots, n-1\} \subseteq A + A$:

$$\limsup_{k \to \infty} \frac{n(2, k)}{k^2} \;\le\; \frac{227}{500} \;=\; 0.4540 \qquad\Longleftrightarrow\qquad \liminf_{n \to \infty} \frac{g(n)^2}{n} \;\ge\; \frac{500}{227} \;\approx\; 2.20264317\dots$$

This improves Gang Yu's published bound $0.4585$ (*J. Number Theory* **156**, 2015; $g(n)^2/n \ge 2.181025$) and Sultan M. Alzahrani's master's thesis bound $0.45504$ (Kent State University, 2016; $g(n)^2/n \ge 2.197609$).

## Repository Structure

- `certificates/erdos791_certs.json` — 12 compact exact rational dual certificates partitioning the overflow fraction $\theta \in [0, 1]$ (`[0, 1/10] .. [7/10, 8/10]` and `[16/20, 17/20] .. [19/20, 20/20]`).
- `certificates/verified_manifest.json` — SHA-256 checksummed exact-$\mathbb{Q}$ certification manifest output by `verify_zero_float.py`.
- `scripts/verify_zero_float.py` — Standalone, AST-audited zero-float exact-$\mathbb{Q}$ continuum verifier (`0` floats, `0 ast.Div`, `0 ast.Pow`, `0` numeric libraries; scaled-integer directed-rounding interval arithmetic at $S = 10^{12}$, internal $P = 10^{24}$ for Machin $\pi$ and alternating Taylor $\cos/\sin/\exp$, exact Sutherland–Hodgman rational Fourier hulls, algebraic parabola-tangent SOS pinning, and exact 2nd-order Taylor certification on dyadic right triangles).
- `scripts/generate_certificates.py` — Reproducible cutting-plane LP/SDP oracle that discovers the 12 rational certificates (untrusted by the verifier).
- `lean/Erdos791Duality.lean` & `lean/AuditAxioms.lean` — 44 constructive theorems formalized in Lean 4.36.0 (`Init`-only, zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 Classical.choice`, `0 Lean.ofReduceBool`).
- `tests/test_adversarial.py` — Adversarial `pytest` suite checking AST purity, transcendental enclosures, 2,000 random parabola-tangent pinning cases, real probability measures & finite additive 2-bases across all 12 slices, certificate tampering detection, and SHA-256 manifest integrity.
- `scripts/make_figures.py` & `figures/` — 300-DPI manuscript figures.
- `paper/main.tex` & `paper/main.pdf` — Complete self-contained manuscript.

## Reproduction Commands

```bash
# 1. Exact-Q zero-float continuum certification (all 12 slices + AST purity + SHA-256 manifest)
python3 scripts/verify_zero_float.py certificates/erdos791_certs.json

# 2. Lean 4.36.0 constructive kernel & axiom audit (Init-only, zero Classical.choice/sorry)
cd lean && lean -DwarningAsError=true -o Erdos791Duality.olean Erdos791Duality.lean && LEAN_PATH=. lean -DwarningAsError=true AuditAxioms.lean && cd ..

# 3. Adversarial pytest suite
pytest -v tests/test_adversarial.py

# 4. Regenerate 300-DPI figures and compile manuscript
python3 scripts/make_figures.py
cd paper && pdflatex main.tex && pdflatex main.tex
```

## License

MIT License — see [LICENSE](LICENSE).
