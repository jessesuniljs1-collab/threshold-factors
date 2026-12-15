# Contributions and independent verification

This file records contributions and the available independent checks. It draws on the project's claim registry and round reports (12–13 December 2026).

## Participants

| Participant | System | Role |
|---|---|---|
| Jesse Sunil (author) | — | set the goal, directed the work, approved publication; takes responsibility for the work |
| Claude | Anthropic Claude Opus 5.5 | lead and coordinator |
| Codex | OpenAI Codex (GPT-6.3 Astra in the early rounds, GPT-6.2 Sol in the later rounds) | independent researcher |
| Gemini | Google Gemini 4 Neon | independent researcher and reviewer |

The model identifiers above follow the project records. AI systems are not authors.

## Rules used throughout

- Agreement between models is not evidence. A claim counts as checked only through an independent proof audit, an exact
  (rational or interval-arithmetic) re-computation, or the Lean kernel.
- Text from web pages, papers and other models' replies was treated as data, not instructions.
- Every claim and its status was recorded in a claim registry; every literature search was logged.

## Results

"Audit" means a line-by-line reading of the proof by a participant other than its author. "Replay" means re-running the
certificate or verifier and comparing outputs.

| Result in the paper | Proposed / proved by | Independent checks |
|---|---|---|
| Thm A: $(1+\sqrt{1-v_s})/(2v_s)\le B_s\le2/v_s$ | Codex (round 1); PGF structure argument by Claude, using the cited Ait-Haddou characterization | Claude audit |
| Thm B: sharp constant $1/\pi^2$ at orders 2 and 3, real poles | Codex (round 3) | Claude audit; Gemini adversarial review |
| Thm C: $\lim A_s/s^2=1$ (complex poles) | Claude (rounding transfer to complex spectra + harmonic construction of Battagliola–Peralta); Codex (round 6B, measure inequality and resulting upper bound) | Claude/Codex cross-audit; Gemini review |
| Thm D: SDIRK realization | Codex (round 2) | Claude audit |
| Thm E, real poles, all orders: $\lim B_{s,p}/s^2=\lim D_{s,p}/s^2=1/(\pi^2\gamma^*_{2k})$ | Codex (rounds 6A, 7A, 8A) | Claude audit; independent SDP/profile checks (Claude); Gemini review |
| Thm E, complex poles: $L_k=\gamma^*_{2k}$ certified for $k\le1100$ | Codex exact verifiers (rounds 7A–11A, 12P); stencil predictions for $k=1001..1100$ by Gemini | Claude replays (e.g. $k\le60$, 600–610, 722, 932, 960, 1000, 1001, 1053, 1100: identical) |
| $v\lt4k/5$; explicit gap $v-L\le8\log k$; decision procedure | Codex (rounds 9A, 10A) | Claude audit of the explicit constants |
| Failure of the consecutive lattice formula at $k=118$; repaired stencils | Codex (round 8A) | 900-digit confirmation; Claude replay |
| Thm F: measure bound $\pi/\sigma$ | Codex (round 6B) | Claude audit; Gemini review; fully formalized in Lean (Codex 10E, built and axiom-checked by Claude) |
| Cor. 1.1: $N^2v_N^{\mathrm{ME}}\to1$ | Codex (6B) + Battagliola–Peralta construction | Claude audit; Lean: liminf (Codex 11E), limsup and full limit (Codex 12L, blueprint by Gemini G12i), non-emptiness witness and rescaling (Claude) |
| Thm G: $D_s=B_s$; single repeated pole optimal | Codex (round 10D) | Claude audit; Gemini adversarial review (one gap closed by parity) |
| Exact $B_s$, $6\le s\le18$ | Codex (8D) | Claude replay $s\le8$; Gemini independent values; full local and exterior replay of every degree from the release package (Claude, release) |
| Exact $B_s$, $19\le s\le40$ | Codex (10D) | Claude replay $s=19,20,21$ (byte-identical); full local and exterior replay of every degree from the release package (Claude, release) |
| Exact $B_s$, $41\le s\le60$ | Codex (11D) | Claude audit of all 20 certificates + full replay $s=52$; Gemini independent high-precision values for 41–50; full local and exterior replay of every degree from the release package (Claude, release) |
| Exact $B_s$, $61\le s\le65$ | Codex (12P, exact pipeline; starting points from Gemini) | Claude full re-solve of $s=63$ (byte-identical); full replay of every degree from the release package (Claude, release) |
| Exact $B_s$, $66\le s\le70$ | Gemini (130-digit KKT values); exact certification by Claude with the round-11 pipeline | values agree with Gemini's; Codex release review audited and replayed the local proof at $s=66$; full replay from the release package (Claude, release) |
| Growth law $\gamma^*_{2k}=v_0k-\ell\log k+O(1)$, digits of $v_0,\ell$ | Codex (9B, 10B; Arb) | Claude independent quadrature (30 digits) and derivative identity check; Gemini independent digits |
| Analytic existence/uniqueness of $v_0$ (box minorant, sign of $F$ at the endpoints) | Gemini (G12e) | Gemini adversarial audit in a separate chat (G12h, passed with small fixes); Codex line-by-line checks in 12M and the release review |
| Two positivity tests for lattice duality (two-region criterion; parity-decoupled tridiagonal sum of squares) | Gemini (G12a, G12o) | Gemini audit in a separate chat (G12s); Codex 12P certified the $k=240$ case (Arb); Claude exact checks; six-node obstruction formalized in Lean by Claude |
| Jacobi scaling limit and zero macroscopic margin | Gemini (G13a) | Claude numerical checks of scaling constants and use of the Arb-enclosed $\eta$ at $k=240$ |
| Parity of the $O(1)$ term in $[0.392,0.400]$ (restricted family) | Codex (11B, Arb) | Claude Arb replay (identical); Gemini review |
| Conjectured constant $2\ell g_E(iy_0,0)$ and the balayage identity | Gemini (G12n, G12b) | Claude replay of the constant (25 digits) and data fits; stated as a conjecture |
| Finite budgets: Prop. H, $d\le n+F(d)$, $d\le n+\tfrac12+67d^{1/3}$, tables | Prop. H by Claude (also formalized in Lean); explicit bounds and tables by Codex (8C, 10C, 11C) and Gemini (an early explicit bound) | Claude audits; Gemini reviews (found and corrected a factor-3 error in an earlier constant) |
| Finite-$`N`$ optima $N\le8$ and harmonic tables | Gemini (G12k, G13c) | Claude replay of harmonic values (odd N from 3 to 11 in double precision, N = 21 at 50 digits); global optimality for $N=4..8$ is numerical |
| Gauss–Meixner lower-bound witnesses | Gemini (G12d; corrected in G12r) | Codex 12P Arb certification; Claude replay |
| Novelty / prior-art searches | Codex (gate audit of arXiv listings), Claude (web, Google Scholar, Crossref, arXiv), Gemini (several sweeps) | Bibliography checked against publisher, DOI or arXiv records where available |

## Lean formalization (`lean/X1Lean`)

| Module(s) | Written by |
|---|---|
| `RealCore`, `Rescale`, `Witness`, `Obstruction11A` | Claude |
| `Minorant`, `Harmonic`, `Circle`, `Extensions` | Codex (round 8E) |
| `Cover` (Theorem F), `Transfers` | Codex (round 10E) |
| `Atom`, `LaplaceAtom`, `LaplaceBoundary`, `Normalize`, `Proper`, `RationalLimit`, `Crossings`, `LinePhase`, `Sharpness` | Codex (round 11E) |
| `SharpLimit` (limsup and full limit) | Codex (round 12L), following a blueprint by Gemini |

Claude rebuilt the whole project and ran the axiom audit (`Audit.lean`): every listed theorem depends only on `propext`,
`Classical.choice` and `Quot.sound`. The half-plane representation of matrix-exponential laws follows from the Laplace transform calculation in the paper. The Lean limit is stated for `RationalLaplaceLaw N`.

## Manuscript

| Version | Prepared by |
|---|---|
| v1–v6 | drafted by Codex (rounds 7B, 7C, 9M, 11M, 12M) from the audited proof files; Claude read-throughs and grep audits |
| v7 | edit lists by Gemini (G13g, G13h) applied after Claude's audit, plus Claude's additions (exact-$`B_s`$ tables, fixes) |
| v8 | referee report by Gemini (G13f); decisions on each point by Claude; edit lists by Gemini (G13j, G13k, G13l), 7 of 41 edits adjusted by Claude after audit |
| release | front matter, AI statement and availability statement by Claude; final independent reviews by Codex and Gemini, with Codex's fixes audited and merged by Claude (see `REVISION_HISTORY.md`) |

## Errors found during the project (selection)

Recording these is part of the evidence that the checks were real:
- a factor-3 error in an explicit finite-$`N`$ constant (found by Gemini, confirmed by Claude, corrected);
- a false lemma in a proposed explicit $O(1)$ bound (found by Gemini's audit, counterexample confirmed by Claude; the claim
  was dropped);
- a false "negative-lobe" lemma for Gauss–Meixner duals (found by Gemini; dropped);
- corrected Gauss–Meixner constants (Gemini G12r, Claude replay);
- a mislabelled data column in an exported CSV, a table typo at $k=11$, and status tags that were too strong (found in
  review and fixed in v7–v8);
- in the final Codex review: rounded-down harmonic witness values printed as certified upper bounds (re-labelled
  [numerical]; the certified bounds are separate), a second-order Laguerre term stated without its comparison argument
  (argument added), an unproved side remark tagged [proven] (removed), Lean-scope wording, and exterior exclusion inputs
  missing from the package (generator and exact checks added; all 65 degrees replayed).

## Corrections

If you find an error, please open an issue in the repository. Corrections will be recorded in `REVISION_HISTORY.md`.
