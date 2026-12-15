# Revision history

All dates are 2026 (IST). Versions before the public release were private working drafts.

| Version | Date | Pages | Main changes |
|---|---|---|---|
| draft | 12 Dec | 7 | Theorems A–D: explicit two-sided bounds and the sharp constant $1/\pi^2$ at order two; first certified table of $B_s$ |
| v2 | 12 Dec | 14 | complex poles: $\lim A_s/s^2=1$ via the measure bound (Theorem F) and the matrix-exponential corollary |
| v3 | 12 Dec | 19 | orders 4–9 (sharp constants $`1/(\pi^2\gamma_{2k})`$), certificates through order 25 |
| v4 | 12 Dec | 28 | every order for real poles ($`\gamma^*_{2k}`$); failure of the central lattice formula at $`k=118`$; growth $`\gamma_{2k}\sim\alpha k`$; explicit finite-$`N`$ bounds; exact $B_s$ for $s\le18$ |
| v5 | 13 Dec | 32 | $L_k=\gamma^*_{2k}$ for $k\le610$; explicit gap $8\log k$; $v_0$ to 55 digits and the $\ell\log k$ term; $D_s=B_s$; exact $B_s$ for $s\le40$; Lean formalization of Theorem F |
| v6 | 13 Dec | 36 | $L_k=\gamma^*_{2k}$ for $k\le1100$; finite-$`N`$ rate $O(N^{-2/3})$; exact $B_s$ for $s\le60$; Lean liminf; corrected status tags; private file references removed |
| v7 | 13 Dec | 38 | exact $B_s$ through $s=70$ with active-set tables; centred $O(1)$ conjecture and balayage lemma; Jacobi scaling remark; finite-$`N`$ harmonic table; full Lean limit; $k=11$ table typo fixed |
| v8 | 13 Dec | 38 | response to an independent referee report: split status of Theorem E ($v\le k$ is computer-assisted for $5\le k\le400$), explicit-gap tail re-tagged as a proof sketch with numerically checked constants, other status tags, notation clashes, Proposition for the decision procedure, five references added or updated |
| 1.0 (release) | 14 Dec | 40 | author block, AI-use and availability statements; fixes from the final independent reviews (listed below) |

## Fixes from the final independent reviews

Gemini (final referee review) and Codex (final review and reproducibility check, gpt-6.2-sol) reviewed the release
candidate; Claude audited each point before applying it.

- Proposition 9.1 assumes $v=\gamma^*_{2k}\le k$ explicitly and states the top-moment inequality used in the finite test.
- Section 3: a Sturm comparison in $\log x$ now proves $v_s=\pi^2/(s+4)^2+O(s^{-4})$, which gives the
  $-8\pi^2/s^3$ term; the introduction no longer attributes that term to the cited bounds alone.
- Section 14: the harmonic witness values are marked [numerical]; the certified bounds $10^{-4}U_N^{\mathrm{ME}}$ are these values
  rounded up through $N=21$; $t_{10}\approx7.2258$ (was 7.2257).
- Section 15: an unsupported side remark on unsigned negative lobes was removed.
- Section 12: intersecting supports derived from connectedness of the closed cover.
- Abstract, Section 1 and Appendix G: the Lean limit is stated in the rational Laplace transform formulation,
  and the analytic equivalence with the mean-one matrix-exponential class is given.
- Use of AI and `AI_CONTRIBUTIONS.md`: Gemini credited for the analytic existence and uniqueness of $v_0$; descriptions of
  checks made precise.
- Abstract states the matrix-exponential limit before the Lean sentence; Proposition 9.1 spells out why the two-sided
  perturbation stays in the zero-expectation face; Appendix G is cross-referenced from Section 1 (Gemini final audit).
- Final pre-publication check (Codex): the rational Laplace class is shown equivalent to the mean-one matrix-exponential
  class (both directions in Appendix G); abstract made precise (order at most $N$; optima certified in degrees 6-70);
  compactness and face argument in Proposition 9.1 made explicit; one canonical wording for the abstract, keywords and
  summary across the paper, README, landing page, CITATION.cff and Zenodo metadata.
- Package: the exterior-cover generator and exact row checks for the exact optima are included (`verification/common`), and
  every degree $6\le s\le70$ was replayed from the package; per-folder READMEs with commands and expected outputs;
  absolute paths removed from scripts and logs; `verification/REPRODUCIBILITY_REPORT.md` added.
