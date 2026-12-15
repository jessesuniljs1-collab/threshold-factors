# Threshold factors of rational approximations to the exponential grow quadratically

**Jesse Sunil** · Independent researcher · [ORCID 0009-0004-9419-5159](https://orcid.org/0009-0004-9419-5159)

Preprint, version 1, 14 December 2026. Not peer reviewed.

| | |
|---|---|
| **Paper** | [PDF](https://jessesuniljs1-collab.github.io/threshold-factors/threshold-factors.pdf) (40 pages) · [`paper/threshold-factors.pdf`](paper/threshold-factors.pdf) · [LaTeX source](paper/threshold-factors.tex) |
| **Landing page** | <https://jessesuniljs1-collab.github.io/threshold-factors/> |
| **Paper DOI** | [10.5281/zenodo.25159358](https://doi.org/10.5281/zenodo.25159358) (Zenodo, preprint) |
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
and monotonicity on linear problems; it bounds the strong-stability-preserving (SSP) coefficient of every Runge–Kutta
method with that stability function. For polynomials of degree $s$ the order-two optimum is $s-1$. For rational functions
of type $(s,s)$ the conjectured optimum $2s$ was disproved, but the true growth remained open. This paper shows that the
optimum grows **quadratically** in $s$ and identifies the sharp constants.

## Main results

Status tags follow the paper: **[proven]** analytic proof in the paper; **[computer-assisted]** exact rational / interval
arithmetic or Lean kernel checking; **[numerical]** floating-point evidence; **[conjecture]** open.

| Result | Status | Where |
|---|---|---|
| Order 2: $(1+\sqrt{1-v_s})/(2v_s)\le B_s\le 2/v_s$, hence $B_s/s^2\to 1/\pi^2$ (one repeated real pole) | proven | Thms A, B |
| Every order $p\in\{2k,2k+1\}$: $\lim_s B_{s,p}/s^2=\lim_s D_{s,p}/s^2=1/(\pi^2\gamma^*_{2k})$ (real poles) | proven | Thm E |
| Complex poles, order 2: $\lim_s A_s/s^2 = 1$ (a factor $\pi^2$ over real poles) | proven | Thm C |
| Complex poles, higher orders: $1/\gamma^*_{2k}\le\liminf\le\limsup\le 1/L_k$, and $L_k=\gamma^*_{2k}$ for $k\le1100$ | proven (with finite checks for $5\le k\le400$) / computer-assisted (equality for $k\le1100$) | Thm E |
| $\gamma^*_{2k}=v_0k-\ell\log k+O(1)$, $v_0=0.73122823726003406647\ldots$, $\ell=0.07945589727279712997\ldots$ | proven (digits certified) | Sec. 12 |
| The central (consecutive) lattice formula is exact for $k\le117$ and fails at $k=118$ | computer-assisted | Sec. 9 |
| $D_s=B_s$ for every $s$; a single repeated pole is optimal among real poles | proven | Thm G |
| Exact optima $B_s$ for $6\le s\le 70$ (e.g. $B_7=15$), as algebraic numbers with isolating cells | computer-assisted | App. C |
| Measure bound: $\lvert\{t>0:\chi_X(t)\ne0\}\rvert\ge\pi/\sigma$ for every real $X$ with s.d. $\sigma$ (sharp) | proven; Lean | Thm F |
| Matrix-exponential laws of order at most $N$: $N^2 v_N^{\mathrm{ME}}\to1$ (infimum of the squared coefficient of variation) | proven / computer-assisted (Lean, rational Laplace transform formulation) | Cor. 1.1 |
| Explicit two-sided finite-$N$ bounds, e.g. $0.98670\le N^2v_N^{\mathrm{ME}}\le1.04286$ at $N=10^6$ | proven / computer-assisted | Sec. 14 |
| Parity constant of the $O(1)$ term equals $2\ell\,g_E(iy_0,0)=0.39567055743508544\ldots$ | conjecture | Sec. 12.3 |

## Methods in brief

- **Integer laws.** $\phi$ is absolutely monotonic on $[-r,0]$ with order $p$ exactly when $\phi(r(w-1))$ is the probability
  generating function of an integer law whose factorial moments equal $r^j$ for $j\le p$; the threshold factor becomes a
  moment-matching problem for such laws.
- **Fourier cutoff and lattice tests.** Rescaling turns the problem into Gaussian moment matching by laws whose
  characteristic function is supported in $[-\pi,\pi]$; its optimum $\gamma^*_{2k}$ is bracketed by lattice-polynomial
  tests, certified exactly through $k=1100$.
- **Nonzero frequencies.** A sharp lower bound on the measure of $\{t>0:\chi_X(t)\neq0\}$ controls complex poles and gives
  the matrix-exponential limit.
- **Equilibrium asymptotics.** A constrained logarithmic-energy problem (an elliptic balance equation) gives the growth of
  $\gamma^*_{2k}$, including the $\log k$ term.
- **Exact certification.** Active-set moment equations, minimal polynomials and exterior exclusion certify $B_s$ for
  $s\le70$.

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

This work was done with three AI systems: Claude (Anthropic, Claude Opus 5.5), Codex (OpenAI; GPT-6.3 Astra and GPT-6.2 Sol)
and Google Gemini 4 Neon. The author set the goal, directed the work, approved publication and takes responsibility for it.
The AI systems are not authors. The systems cross-checked selected results. Agreement between systems was never taken as
evidence. Who found and who checked each result: [`AI_CONTRIBUTIONS.md`](AI_CONTRIBUTIONS.md).

Please check the proofs and the code: the scripts, certificate data and Lean files are public so that you do not have to
trust anyone. **Corrections are welcome** — please open an issue.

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
