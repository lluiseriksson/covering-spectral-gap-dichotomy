# Spectral Gap Lifting, Collapse, and the First-Betti-Number Dichotomy on Graph Coverings

**Author:** Lluis Eriksson (`editor@airr.science`)  
**AI Assistance Disclosure:** Developed and formally verified with Google Antigravity assistance.  
**Licenses:** Code, Lean 4 proofs, and exact-$\mathbb{Q}$ certificates under **MIT** (`LICENSE`); manuscript (`paper/main.pdf`) and figures (`figures/*.png`) under **CC-BY-4.0**.  
**Origin:** Inspired by MathOverflow Question 306102 (`mo-306102`, tracked via [`lefttosolve-knowledge-hub`](https://github.com/lluiseriksson/lefttosolve-knowledge-hub)).

---

## Key Scientific Results

1. **Universal Bottom-of-Spectrum Lifting:** Exact sqrt-free Cauchy–Schwarz fiber-pushforward Dirichlet contraction proves $\lambda_0(\hat G) \ge \lambda_0(G)$ for *every* graph covering (finite or infinite).
2. **First-Betti-Number Uniform Gap Dichotomy:** A finite connected graph $G$ has $\inf_{\hat G} \lambda_1(\hat G) > 0$ over all connected finite covers **if and only if** $b_1(G) = 0$ ($G$ is a tree). Whenever $b_1(G) \ge 1$, a zero-transcendental exact-integer sawtooth wave on $(4q)$-sheeted cyclic covers proves $\lambda_1(\hat G_{4q}) \le \frac{6}{|V|(2q^2+1)} = \frac{48}{|V|(k^2+8)} \to 0$.
3. **Bilu–Linial 2-Lift Splitting & Exhaustive $K_4$ Census:** Exact per-edge parallelogram decomposition proves $L_{\hat G_s} \cong L_G \oplus L_G^{(s)}$. Exhaustive exact-$\mathbb{Q}$ enumeration of all $2^6 = 64$ signings of $K_4$ partitions them into 3 spectral classes (`8, 48, 8`) and isolates the 3-cube $Q_3$ as the unique optimal Ramanujan 2-lift ($\lambda_0 = 2 > 3-\sqrt{5} > 0$).
4. **Abelian Cyclotomic & Non-Abelian $S_3$ Peter–Weyl Factorizations:** Exact characteristic polynomial block factorizations over $\mathbb{Q}(i)$ ($k=4$), $\mathbb{Q}(\zeta_3)$ ($k=3$), and non-Abelian $S_3$ ($\chi_{L_{\hat G}} = \chi_{\mathrm{triv}}\chi_{\mathrm{sgn}}\chi_{\mathrm{std}}^2$ on an 18-vertex regular cover).
5. **Infinite Covering Dichotomy:** Exact Kesten–McKay discriminant $d^2 - 4(d-1) = (d-2)^2 \ge 1$ ($d \ge 3$) versus amenable $\mathbb{Z}$-cover tent collapse $6/(2R^2+1) \to 0$.

---

## Verification & Reproducibility

| Layer | File | Standard |
|---|---|---|
| **Lean 4.36.0 Formal Kernel** | [`lean/CoveringSpectralGap.lean`](lean/CoveringSpectralGap.lean) | 26 constructive theorems, zero Mathlib, `-DwarningAsError=true`, `0 sorry`, `0 grind`, `0 Classical.choice` |
| **Zero-Float Exact-$\mathbb{Q}$ Engine** | [`verify_covering_spectral_gap.py`](verify_covering_spectral_gap.py) | 16 canonical certificates (`C01`–`C16`) + SHA-256 `certificates/MANIFEST.json`, AST-audited (`0` floats, `0 /`, `0 **`) |
| **Adversarial Test Suite** | [`tests/test_adversarial.py`](tests/test_adversarial.py) | 60 `pytest` checks |
| **Figures & Monograph** | [`paper/main.pdf`](paper/main.pdf), [`figures/`](figures/) | 3 inspected 300-DPI figures, clean 5-page Tectonic PDF (`0 Overfull \hbox`) |
