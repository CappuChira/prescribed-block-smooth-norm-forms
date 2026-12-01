# Verification Suite Guide

This folder contains the standalone 100% pure-standard-library Python verification suite for:

> *Prescribed-Block Short-Interval Smooth Sums of Two Squares and Binary Norm Forms*

## Requirements

- **Python 3.10+** (100% pure standard library only — zero third-party packages; runs cleanly under `python -I`).
- **Lean 4.36.0** (`lean` on `PATH`) for live kernel verification of `../lean/PrescribedBlockSmoothNormForms.lean`.
- Optional network access for live Crossref DOI verification of every peer-reviewed entry in `../paper/refs.bib` (pass `--offline` to skip network queries while keeping all local algebraic, numerical, precision, static, zero-PII, and Lean 4 checks active).

## Running Verification

From the repository root:

```bash
python -I python/verify_prescribed_block_smooth_norm_forms.py
```

Or run the Lean 4 kernel certificate directly:

```bash
lean lean/PrescribedBlockSmoothNormForms.lean
```

## Scope and Checks Performed

All checks below verify finite algebraic identities, bounded numerical instances, decimal inequality margins in `paper/main.tex`, static integrity, and the finite Lean 4.36.0 kernel certificate. They complement—and do not replace—the infinite analytic proofs in `paper/main.tex`.

1. **Second Moment, Shiu Parseval Bypass & Exact Saddle Factor**: Verifies the exact Euler product of $F_{r_2^2}(s)$, leading constant $4$, finite dyadic difference at $X = 150{,}000$, exact saddle ratio $4 L_y(\alpha, \chi_4)$ at $y = 400$, VK Shiu Parseval margins (`> 43.2x` binary, `> 68.0x` ternary at $\log X = 10^{12}$), and Phase I balance $2(1-\theta) \le \frac{1}{2}$.
2. **Estermann--Hooley--Linnik Local Factors, Split-Prime Primorial Dip & Ternary Stability**: Checks exact circle-method vs $p$-adic equality at general saddle $\alpha \le 1$, direct prime sieve up to $z = 100{,}000$ confirming $C_{\mathrm{EHL}} \approx 0.85117$, $C_{\mathrm{split}} \approx 1.29230$, Chebyshev absorption, uniform full-vs-$Q_0^{\mathrm{CM}}$ tail `< 10^{-9703}`, and ternary uniform bounds $0.788 < \mathfrak{S}_{\mathrm{EHL}}^{\mathrm{tern}}(N; 1) < 1.161$.
3. **Dual-Channel Siegel-Zero Closure**: Checks $4 \mid \mathrm{lcm}(\tilde{q}, \tilde{q}')$ across all three primitive quadratic conductor classes, exact binary $L^2$ orthogonality $\frac{p^2}{(p-1)^3}$, and all 198 brute-force ternary combinations ($p \in \{5, 7, 11, 13, 17, 19\}$, $N \in \{0, 1, 2\}$, all 11 non-main triples) obeying $|\mathcal{T}| \le \frac{p^2}{(p-1)^3}$.
4. **Sharp Three-Tier Binary Norm-Form Classification**: Verifies all 9 Heegner maximal-order forms $Q_{-D}(a,b)$ (`0/250` mismatches), the $h(-4D) = 3$ diagonal trap for $D \in \{11, 19, 43, 67, 163\}$ vs $h(-12)=h(-28)=1$, Tier 2 genus-1 pure-$\mathrm{GL}_1$ decompositions for $D = 5$ (`0/400`) and $D = 6$ (`0/400`), and Tier 3 $d_K = -23$ full ideal norm (`0/120`) vs single-form $\mathrm{GL}_2$ cusp-form separation.
5. **Manuscript Decimal Precision Audit**: Programmatically audits every numerical constant and decimal inequality appearing in `paper/main.tex` against high-precision computations.
6. **Static LaTeX, BibTeX, Live Crossref & Split-Literal Zero-PII Audit**: Verifies 0 undefined labels/citations, 0 unused bib keys, 100% live Crossref `200 OK` peer-reviewed DOIs (0 preprints in `paper/refs.bib`), and 0 raw PII hits across all package files.
7. **Live Lean 4.36.0 Literally Zero-Axiom Kernel Check**: Compiles `lean/PrescribedBlockSmoothNormForms.lean` in `< 15s` and verifies `EXIT=0`, 8/8 theorems, zero forbidden tokens (including `omega`, `rw`, `simp`, `sorry`, `native_decide`, `import`), and literally `does not depend on any axioms` on every theorem.
