# Threshold factors of rational approximations to the exponential grow quadratically

**Jesse Sunil** · Independent researcher · [ORCID 0009-0004-9419-5159](https://orcid.org/0009-0004-9419-5159) · [Research homepage](https://jessesuniljs1-collab.github.io/)

Preprint, version 1, 14 December 2026. Not peer reviewed.

| | |
|---|---|
| **Paper** | [PDF](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf) (40 pages) · [`paper/threshold-factors.pdf`](paper/threshold-factors.pdf) · [LaTeX source](paper/threshold-factors.tex) |
| **Landing page** | <https://jessesuniljs1-collab.github.io/threshold-factors/> |
| **Paper DOI** | [10.5281/zenodo.25159358](https://doi.org/10.5281/zenodo.25159358) (Zenodo, preprint, version 1) · [10.5281/zenodo.25159357](https://doi.org/10.5281/zenodo.25159357) (all versions) |
| **Code archive DOI** | [10.5281/zenodo.25163836](https://doi.org/10.5281/zenodo.25163836) (Zenodo, software: this repository, release [v1.0.0](https://github.com/jessesuniljs1-collab/threshold-factors/releases/tag/v1.0.0)) |
| **Hexagon** | [hexagon:2612.01797](https://hexagonmath.org/2612.01797v1) |

## Abstract

For type $(s,s)$ approximations to the exponential of fixed order $2k$ or $2k+1$, the optimal radius of absolute monotonicity (threshold factor) with real poles is asymptotic to $s^2/(\pi^2\gamma^*_{2k})$, even with one repeated pole.
The constant is a minimum-variance parameter for Gaussian moment matching under a Fourier cutoff.
Allowing complex poles multiplies the leading term by $\pi^2$ through order 2201 [computer-assisted].
The consecutive lattice formula first fails at $k=118$ [computer-assisted].
We give replacement stencils, determine the growth of the variational constant including its logarithmic correction, and give two-sided finite-budget bounds.
At order two, a single repeated pole is optimal among all real poles in every degree.
We certify the unique optima in degrees six through seventy [computer-assisted].
We also prove that the infimum of the squared coefficient of variation over matrix-exponential laws of order at most $N$ is asymptotic to $1/N^2$.
An auxiliary Lean formalization verifies the corresponding limit in a rational Laplace transform formulation [computer-assisted].

## Background

The threshold factor (radius of absolute monotonicity) $R(\phi)$ of a rational approximation $\phi(z)\approx e^z$ is the
largest step-size multiplier for which a one-step method with stability function $\phi$ preserves positivity, contractivity
and monotonicity on linear autonomous problems; it bounds the strong-stability-preserving (SSP) coefficient of every Runge–Kutta
method with that stability function. For polynomials of degree $s\ge2$ the order-two optimum is $s-1$. For rational functions
of type $(s,s)$ the conjectured optimum $2s$ was disproved, but the true growth remained open. This paper shows that the
optimum grows **quadratically** in $s$ and identifies the sharp constants.

## Notation

All threshold-factor optima are over real rational functions $\phi$ of type $(s,s)$, that is, with numerator and denominator of degree at
most $s$, and of order $p$, that is, $\phi(z)-e^z=O(z^{p+1})$. Cancellation is allowed, and every supremum includes zero.

| Symbol | Meaning |
|---|---|
| $B_{s,p}$ | supremum of $R(\phi)$ with one repeated real pole: $\phi(z)=P(z)/(1-z/b)^s$ with $b\gt0$ |
| $D_{s,p}$ | supremum of $R(\phi)$ with real poles only |
| $A_{s,p}$ | supremum of $R(\phi)$ with no restriction on the poles |
| $B_s$, $D_s$, $A_s$ | the same at order two, $p=2$ |
| $v_s$ | smallest squared coefficient of variation of a probability density $e^{-\lambda x}Q(x)$ on $(0,\infty)$ with $\lambda\gt0$ and $\deg Q\le s-1$ |
| $`\gamma^*_{2k}`$ | least $V\gt0$ for which a probability law with characteristic function supported in $[-\pi,\pi]$ matches the moments of $N(0,V)$ through degree $2k-1$ and has $2k$-th moment at most that of $N(0,V)$ |
| $L_k$ | lower bound for $`\gamma^*_{2k}`$ from polynomials that are nonnegative on a lattice (Section 1 of the paper) |
| $\chi_X$, $\sigma$ | characteristic function and standard deviation of a real random variable $X$ |
| $`v_N^{\mathrm{ME}}`$ | infimum of the squared coefficient of variation over matrix-exponential laws of order at most $N$ |

## Main results

Status tags follow the paper: **[proven]** analytic proof in the paper; **[computer-assisted]** exact rational / interval
arithmetic or Lean kernel checking; **[numerical]** numerical approximations or evidence; **[conjecture]** open.

| Result | Status | Where |
|---|---|---|
| Order two: $(1+\sqrt{1-v_s})/(2v_s)\le B_s\le 2/v_s$, and $B_s/s^2\to 1/\pi^2$ for one repeated real pole | proven | [Thms A, B](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=2) |
| Every order $`p\in\{2k,2k+1\}`$: $`\lim B_{s,p}/s^2=\lim D_{s,p}/s^2=1/(\pi^2\gamma^*_{2k})`$ for real poles | proven | [Thm E](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=2) |
| Complex poles: $\lim A_s/s^2=1$ at order two; at higher orders the lattice bound $`L_k=\gamma^*_{2k}`$ is certified for $k\le1100$ | proven; computer-assisted for $k\le1100$ | [Thms C, E](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=2) |
| Complex poles, orders $2k$ and $2k+1$: $`1/\gamma^*_{2k}\le\liminf A_{s,p}/s^2\le\limsup A_{s,p}/s^2\le 1/L_k`$, so the limit is $`1/\gamma^*_{2k}`$ through order 2201 | proven; computer-assisted for $5\le k\le400$ and for the limit | [Thm E](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=2) |
| $`\gamma^*_{2k}=v_0k-\ell\log k+O(1)`$ with $v_0=0.73122823726003406647\ldots$ and $\ell=0.07945589727279712997\ldots$ | proven; digits certified | [Sec. 12.2](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=15) |
| The consecutive lattice formula for $`\gamma^*_{2k}`$ is exact for $k\le117$ and fails at $k=118$ | computer-assisted | [Thm E](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=2), [Sec. 9](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=9) |
| $D_s=B_s$ for every $s$; exact optima $B_s$ for $6\le s\le 70$, e.g. $B_7=15$ | proven; computer-assisted | [Thm G](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=3), [App. C](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=27) |
| Sharp measure bound $`\lvert\{t\gt0:\chi_X(t)\ne0\}\rvert\ge\pi/\sigma`$ for the characteristic function of every real random variable $X$ with finite standard deviation $\sigma\gt0$ | proven; Lean verifies the inequality | [Thm F](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=3) |
| Matrix-exponential laws of order at most $N$: $`N^2v_N^{\mathrm{ME}}\to1`$ | proven; Lean verifies the limit in a rational Laplace transform formulation | [Cor. 1.1](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=3), [App. G](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=38) |
| Explicit two-sided bounds for finite $N$, e.g. $`0.98670\le N^2v_N^{\mathrm{ME}}\le1.04286`$ at $N=10^6$ | proven; some smaller $N$ computer-assisted | [Sec. 14](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=20) |

![Optimal threshold factor against degree s from 1 to 70. The exact optima rise to 558.35 at degree 70, above the curve s²/π² (496.47) and far above the line 2s (140).](https://jessesuniljs1-collab.github.io/threshold-factors/growth.svg)

Optimal threshold factor $B_s$ at order two for degrees 1 to 70, with the leading term $s^2/\pi^2$ and the value $2s$
conjectured earlier. The optima for $6\le s\le70$ are computer-assisted ([App. C](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=27)); $B_s=2s$ for $s\le5$.

### Sharp constants by order

| Order $p$ | $`\gamma^*_{2k}`$ | Real poles: $`\lim B_{s,p}/s^2=1/(\pi^2\gamma^*_{2k})`$ | All poles: $`\lim A_{s,p}/s^2=1/\gamma^*_{2k}`$ |
|---|---|---|---|
| 2, 3 | 1.000000000 | 0.1013211836 | 1.000000000 |
| 4, 5 | 1.333333333 | 0.07599088773 | 0.7500000000 |
| 6, 7 | 2.458230011 | 0.04121712906 | 0.4067967584 |
| 8, 9 | 2.791813288 | 0.03629224923 | 0.3581901427 |
| 10, 11 | 3.917601652 | 0.02586306436 | 0.2552582138 |
| 12, 13 | 4.251174310 | 0.02383369306 | 0.2352291219 |

Ten significant digits [numerical]; the paper lists orders up to 25 ([Sec. 1](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=3)).

## Methods in brief

- **Integer laws.** $\phi$ is absolutely monotonic on $[-r,0]$ with order $p$ exactly when $\phi(r(w-1))$ is the probability
  generating function of an integer law whose factorial moments equal $r^j$ for $j\le p$; the threshold factor becomes a
  moment-matching problem for such laws.
- **Fourier cutoff and lattice tests.** Rescaling turns the problem into Gaussian moment matching by laws whose
  characteristic function is supported in $[-\pi,\pi]$. Lattice-polynomial tests bound its optimum $`\gamma^*_{2k}`$ from
  below and matching laws bound it from above; the two bounds agree for $k\le1100$ [computer-assisted].
- **Nonzero frequencies.** A sharp lower bound on the measure of $`\{t\gt0:\chi_X(t)\ne0\}`$ controls complex poles and gives
  the matrix-exponential limit.
- **Equilibrium asymptotics.** A constrained logarithmic-energy problem (an elliptic balance equation) gives the growth of
  $\gamma^*_{2k}$, including the $\log k$ term.
- **Exact certification.** Active-set moment equations, minimal polynomials and exterior exclusion certify $B_s$ for
  $6\le s\le70$.

## Open questions

- A uniform upper bound $B_s\le s^2/\pi^2+Cs$ for one repeated pole [conjecture] ([Sec. 15](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=22)).
- $`L_k=\gamma^*_{2k}`$ for every $k$ [conjecture] ([Sec. 9](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=9)), which would give the limit $`1/\gamma^*_{2k}`$ for complex
  poles at every order. Equality is certified for $k\le1100$ [computer-assisted] ([Thm E](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=2), [App. D](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=31)).
- $`N^2v_N^{\mathrm{ME}}\ge1`$ for every $N$ [conjecture] ([Sec. 14](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=20)).
- The bounded term of $`\gamma^*_{2k}`$: with $`r_k=\gamma^*_{2k}-v_0k+\ell\log k`$, the centered parity difference
  $`r_{2m+1}-\tfrac12(r_{2m}+r_{2m+2})`$ tends to $`2\ell g_E(iy_0,0)=0.39567055743508544\ldots`$, where $g_E$ is the Green function
  defined in [Sec. 12.3](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=18) [conjecture].

## Earlier work

- J. F. B. M. Kraaijevanger (1986) determined the optimal threshold factors of polynomials
  ([doi:10.1007/BF01389477](https://doi.org/10.1007/BF01389477)).
- J. A. van de Griend and J. F. B. M. Kraaijevanger (1986) studied rational functions and conjectured an order-two optimum
  that equals $2s$ for type $(s,s)$ ([doi:10.1007/BF01389539](https://doi.org/10.1007/BF01389539)).
- L. Lóczi and D. I. Ketcheson (2014) found a counterexample of type $(3,3)$ and conjectured the value $2s$ for one
  repeated pole ([doi:10.1112/S1461157013000326](https://doi.org/10.1112/S1461157013000326)).
- R. Ait-Haddou (2026) constructed larger radii with one repeated pole for every $s\ge6$ and stated that the sharp asymptotic
  growth remained to be determined ([arXiv:2611.06941](https://arxiv.org/abs/2611.06941)).
- M. L. Battagliola and O. Peralta (2026) determined $v_s$, the real-spectrum optimum used in Theorem A
  ([arXiv:2608.29143](https://arxiv.org/abs/2608.29143)), and proved the sharp harmonic upper limit for matrix-exponential laws
  ([arXiv:2609.14612](https://arxiv.org/abs/2609.14612)).

The paper describes the relation to earlier work ([Sec. 1](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=3)) and lists all references ([p. 39](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf#page=39)).

## Repository layout

| Path | Contents |
|---|---|
| `paper/` | LaTeX source (pdfLaTeX, single file, bibliography inline) and PDF |
| `lean/` | Lean 4 / Mathlib formalization (`X1Lean`), toolchain pins and the axiom audit file `Audit.lean` |
| `verification/` | Scripts, certificate data and selected computation logs, grouped by topic |
| [`VERIFICATION.md`](VERIFICATION.md) | Map from each computer-assisted statement in the paper to its scripts, data and independent re-runs |
| [`REVISION_HISTORY.md`](REVISION_HISTORY.md) | Manuscript versions and the main corrections between them |
| [`AI_CONTRIBUTIONS.md`](AI_CONTRIBUTIONS.md) | Contributions and independent checks, result by result |

## Reproducing the checks

Quick start (each check takes a few seconds):

```sh
git clone https://github.com/jessesuniljs1-collab/threshold-factors.git
cd threshold-factors/verification
python -m pip install -r requirements.txt
(cd 02_k118_failure_and_stencils && python r8a_independent.py)            # first failure of the lattice formula: 118 ... PASS
(cd 09_exact_Bs_6_18 && python r8d_exact.py --exterior 6 7 8)             # exact optima, e.g. B_7 = 15: PASS
(cd 13_obstruction_and_counterexamples && python check_12s_obstruction.py) # six-node obstruction: det M_S(23/91) = -98719/23296
```

Requirements: Python 3.11+ with the packages in [`verification/requirements.txt`](verification/requirements.txt)
(`python-flint` for Arb ball arithmetic and exact rationals, `mpmath`, `numpy`, `scipy`, `sympy`).
See [`VERIFICATION.md`](VERIFICATION.md) for the command for each statement and the expected output.
Some certificate runs take hours; each directory lists a quick spot check.

Lean: install [elan](https://github.com/leanprover/elan), then

```sh
cd lean
lake exe cache get      # downloads the prebuilt Mathlib cache
lake build X1Lean
lake env lean Audit.lean   # prints the axioms of every top-level theorem
```

Every theorem should depend only on `propext`, `Classical.choice` and `Quot.sound` (no `sorry`, no custom axioms).

## Use of AI

This work was done by three AI systems: Claude (Anthropic, Claude Opus 5.5), Codex (OpenAI; GPT-6.3 Astra and GPT-6.2 Sol)
and Google Gemini 4 Neon. The author set the goal, directed the work, approved publication and takes responsibility for it.
The AI systems are not authors. The systems cross-checked selected results. Agreement between systems was never taken as
evidence. Who found and who checked each result: [`AI_CONTRIBUTIONS.md`](AI_CONTRIBUTIONS.md).

The text is primarily AI-generated. The author has read and understood the main statements, their status tags and the overall
approach, but has not checked the detailed proofs, the certificate computations or the Lean code line by line. Those rest on the
cross-checks, the exact certificates and the Lean kernel. The [Hexagon record](https://hexagonmath.org/2612.01797v1) declares
this in full.

Please check the proofs and the code: the scripts, certificate data and Lean files are public so that you do not have to
trust anyone. **Corrections are welcome** — please [open an issue](https://github.com/jessesuniljs1-collab/threshold-factors/issues).

## Citation

Please cite the paper:

> Jesse Sunil, *Threshold factors of rational approximations to the exponential grow quadratically*, preprint, version 1 (2026), doi:[10.5281/zenodo.25159358](https://doi.org/10.5281/zenodo.25159358).

```bibtex
@misc{sunil2026threshold,
  author = {Sunil, Jesse},
  title  = {Threshold factors of rational approximations to the exponential grow quadratically},
  year   = {2026},
  note   = {Preprint, version 1},
  doi    = {10.5281/zenodo.25159358},
  url    = {https://jessesuniljs1-collab.github.io/threshold-factors/}
}
```

To cite the code, certificates or Lean files themselves, use the archive DOI
[10.5281/zenodo.25163836](https://doi.org/10.5281/zenodo.25163836). The paper and the code archive are two separate Zenodo records, linked to
each other. Machine-readable metadata: [`CITATION.cff`](CITATION.cff).

## License

Code (the scripts in `verification/` and the Lean sources in `lean/`): [MIT](LICENSE).
Paper, documentation and data: [CC BY 4.0](LICENSE-CC-BY-4.0.md).
