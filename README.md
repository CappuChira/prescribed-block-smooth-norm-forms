# Prescribed-Block Short-Interval Smooth Sums of Two Squares and Binary Norm Forms

Self-contained ArXiv manuscript, 100% pure-standard-library Python verification suite, and standalone zero-axiom Lean 4.36.0 kernel certificate establishing unconditional **dual-phase prescribed-block short-interval asymptotics** for binary smooth sums of two squares $N = p + s$ (weighted by $r_2(s)$ with $P^+(s) \le y = X^{1/v}$ and $p \le H = X^\eta$) across connected macroscopic blocks $N \in [X, X + X^\theta]$, **pointwise ternary asymptotics** $N = p_1 + p_2 + s$ ($p_1, p_2 \le N^\eta$) valid for *every* sufficiently large integer $N$, and a **sharp three-tier class-number classification** across all binary norm forms $Q_{-D}(a, b)$ and full ideal norms $r_{\mathcal{O}_K}(s)$ of imaginary quadratic fields $K = \mathbb{Q}(\sqrt{-D})$.

**Zero unrefereed dependencies**: every analytic input in `paper/refs.bib` is strictly peer-reviewed (100% live Crossref `200 OK` journal/book DOIs, zero arXiv preprints in `paper/refs.bib`).

## Main Theorems

1. **Dual-Phase Prescribed-Block Binary Smooth Sums of Two Squares (Theorem 1.1)**: Across the Vinogradov--Korobov range $\exp(C(\log X)^{2/3}(\log\log X)^{4/3}) \le y = X^{1/v} \le 2X$, for every fixed $\theta \in \{\frac{3}{4}\} \cup (\frac{137}{180}, 1]$ and $\eta > \eta^*(\theta, v)$, where
   $$\eta^*(\theta, v) = \min\!\left(\eta_{\mathrm{BigN}}(\theta),\; 1 - \theta + \frac{2}{v}\right) \quad (\theta < 1), \qquad \eta^*(1, v) = \min\!\left(\frac{2}{15},\; \frac{1}{v}\right) \quad (\text{dyadic } [X, 2X]),$$
   the representation count $R_{p + r_2}^{\mathrm{sm}}(N; H, y) = \sum_{p + s = N,\, p \le H,\, P^+(s) \le y} (\log p)\, r_2(s)$ satisfies its expected asymptotic with exact saddle constant $4 L_y(\alpha, \chi_4)$ and Estermann--Hooley--Linnik singular series $\mathfrak{S}_{\mathrm{EHL}}(N; \alpha)$ for all $N \in [X, X + X^\theta]$ outside an exceptional set of size $O_{A,\varepsilon,\theta,\eta}(X^\theta(\log X)^{-A})$.

2. **Pointwise Ternary Smooth Sums of Two Squares (Theorem 1.2)**: For **every** sufficiently large integer $N$ (both even and odd) and every $\eta > \min(\frac{17}{30}, \frac{1}{2} + \frac{1}{v})$ on the Vinogradov--Korobov range,
   $$R_{p_1 + p_2 + r_2}^{\mathrm{sm}}(N; H, y) = 4 L_y(\alpha, \chi_4)\, \mathfrak{S}_{\mathrm{EHL}}^{\mathrm{tern}}(N; \alpha)\, H^2 \frac{\Psi(N, y)}{N}\bigl(1 + O_{A,\eta}((\log N)^{-A})\bigr),$$
   with uniformly non-vanishing singular series $0.788 < \mathfrak{S}_{\mathrm{EHL}}^{\mathrm{tern}}(N; 1) < 1.161$ for every $N \ge 1$.

3. **Five Structural Analytic Mechanisms**:
   - **Shiu (1980) Parseval Bypass**: Dropping $P^+(s) \le y$ and applying Shiu's Brun--Titchmarsh theorem gives $\sum_{N-H < s \le N, P^+(s) \le y} r_2(s)^2 \le \sum_{N-H < n \le N} r_2(n)^2 \ll H \log N$ unconditionally for every $H \ge N^\beta$, bypassing degree-$4$ short-interval $r_2^2$ smooth asymptotics completely (Page minor-arc saving crushes $\rho(v)^{-2}\log X$ by $> 43.2\times$ binary and $> 68.0\times$ ternary at $\log X = 10^{12}$).
   - **Exact Saddle Constant $4 L_y(\alpha, \chi_4)$**: Uses the true Hildebrand--Tenenbaum saddle factor $4 L_y(\alpha, \chi_4)$ when $\alpha(X, y) < 1$, converging to $\pi(1 + O((\log X)^{-1/3}))$ on the Vinogradov--Korobov range.
   - **Split-Prime Primorial Dip Absorption & Uniform Truncation**: Quantifies the exact Mertens dip $\prod_{p\equiv 1(4), p \mid N}(1 - 1/p) \sim C_{\mathrm{split}}(\log\log X)^{-1/2}$ ($C_{\mathrm{split}} \approx 1.29230$, $C_{\mathrm{EHL}} \approx 0.85117$), absorbs the $(\min \mathfrak{S}_{\mathrm{EHL}})^{-2} \asymp \log\log X$ Chebyshev penalty into $(\log X)^{-A}$, and proves the full-vs-$Q_0^{\mathrm{CM}}$ truncation tail is $< 10^{-9703}$ uniformly at $\log X = 10^{12}$.
   - **Dual-Channel Siegel-Zero Closure**: Controls both Channel I ($\chi = \tilde{\psi}$) and Channel II ($\chi = \tilde{\psi}' := (\tilde{\psi}\chi_4)^*$) via Page's theorem up to $4 Q_0^{\mathrm{CM}}$, proving $4 \mid \mathrm{lcm}(\tilde{q}, \tilde{q}')$ across all three primitive quadratic conductor classes (forcing $\mu(q) = 0$ on mixed principal-prime cross terms), exact binary $L^2$ orthogonality $\frac{p^2}{(p-1)^3}$, pointwise ternary bound $\le \frac{p^2}{(p-1)^3}$ across all 11 non-main combinations (even when $p \mid N$), and small-conductor closure via Siegel's theorem.
   - **Sharp Three-Tier Binary Norm-Form Classification (Theorem 1.3)**:
     - **Tier 1 ($h(d_K) = 1$)**: All nine Heegner maximal-order norm forms $Q_{-D}(a, b)$ ($D \in \{1, 2, 3, 7, 11, 19, 43, 67, 163\}$), with an explicit resolution of the **$h(-4D) = 3$ Heegner diagonal trap** showing naive $a^2 + Db^2$ fails pure $\mathrm{GL}_1$ for $D \in \{11, 19, 43, 67, 163\}$ (e.g. $r_{Q_{-11}}(3) = 4$ vs $r_{a^2+11b^2}(3) = 0$) while $a^2 + 3b^2$ [$h(-12)=1$] and $a^2 + 7b^2$ [$h(-28)=1$] remain pure $\mathrm{GL}_1$.
     - **Tier 2 (Genus-1 *numeri idonei* & Universal Full Ideal Norms)**: Pure-$\mathrm{GL}_1$ closure for every single-class-per-genus form (all 65 known Euler *numeri idonei*, illustrated by $a^2 + 5b^2 = (1*\chi_{-20}) + (\chi_{-4}*\chi_5)$ and $a^2 + 6b^2 = (1*\chi_{-24}) + (\chi_{-3}*\chi_8)$) AND full ideal-norm counts $r_{\mathcal{O}_K}(n) = w_K(1*\chi_{d_K})(n)$ for every squarefree $D \ge 1$.
     - **Tier 3 ($\mathrm{GL}_2$ Cusp-Form Boundary at $h_{\mathrm{gen}} \ge 3$)**: Exact boundary at $d_K = -23$ ($h(-23) = 3$) where single-form counts carry an irreducible $\mathrm{GL}_2$ dihedral weight-1 cusp form, while the full ideal-norm sum remains in Tier 2.

## Strict Scope Separation: Machine Checks vs. Analytic Proofs

| Layer | Exact Scope Checked / Proved | Explicitly Outside Scope |
| :--- | :--- | :--- |
| **`lean/PrescribedBlockSmoothNormForms.lean`** | Standalone Lean 4.36.0 (`0` imports, `0` Mathlib, `0` `sorry`, `0` `omega`/`rw`/`simp`, literally `[]` zero axioms on all 8 theorems): proves finite rational identities (residue constant `4`, Euler-factor checks, Phase I balance $2(1-\theta) \le \frac{1}{2}$, EHL VK and smooth-saddle $\alpha < 1$ local factors, $2$-adic closure $4 \mid \mathrm{lcm}(\tilde{q}, \tilde{q}')$ and Siegel weight bounds $\frac{p^2}{(p-1)^3}$, Dirichlet--Dedekind $h(-4D)$ values) and exact finite-$n$ binary quadratic form representation counts across Tiers 1--3. | Does **not** formalize infinite asymptotics ($X \to \infty$), Perron's formula, Shiu's theorem, Guth--Maynard large-value bounds, Page/Siegel zero-free regions, or circle-method integrals. |
| **`python/verify_prescribed_block_smooth_norm_forms.py`** | 100% pure-stdlib (`python -I`, zero third-party packages): runs bounded finite-$X$ checks ($X = 150{,}000$), prime sieves ($z \le 100{,}000$), brute-force character-sum checks ($p \le 19$), norm-form enumerations ($n \le 400$), high-precision decimal inequality audits for `paper/main.tex`, static LaTeX/BibTeX/live-Crossref/zero-PII audits, and live Lean 4.36.0 execution. | Bounded finite checks do **not** prove universal analytic statements for arbitrary $X \to \infty$ or $N \to \infty$. |
| **`paper/main.tex`** | Contains all complete, unconditional human-readable analytic proofs of Theorems 1.1--1.3 built exclusively on peer-reviewed references in `paper/refs.bib`. | External analytic theorems are cited from peer-reviewed journals/books; unrefereed preprints are excluded from `paper/refs.bib`. |

## Repository Layout

- `README.md` — Package overview, main theorems, strict scope separation, and reproduction commands
- `CITATION.cff` — Standard CFF 1.2.0 citation metadata
- `LICENSE` — MIT License
- `paper/main.tex` — Complete self-contained ArXiv LaTeX manuscript
- `paper/refs.bib` — 49 strictly peer-reviewed BibTeX entries (100% live Crossref `200 OK` DOIs, zero preprints)
- `lean/PrescribedBlockSmoothNormForms.lean` — Standalone zero-Mathlib Lean 4.36.0 kernel certificate (8/8 theorems, `< 15s`, literally `[]` zero axioms)
- `python/verify_prescribed_block_smooth_norm_forms.py` — 100% pure-stdlib Python verifier
- `python/README.md` — Verification suite guide

## Quick Reproduction

```bash
lean lean/PrescribedBlockSmoothNormForms.lean
python -I python/verify_prescribed_block_smooth_norm_forms.py
```
