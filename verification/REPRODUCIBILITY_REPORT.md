# Reproducibility report

December 2026. These are representative replays, plus coverage checks on some saved datasets. PASS refers to the stated replay. A saved row count records a historical run. Commands and expected outputs are in the [verification map](../VERIFICATION.md).

Python 3.13.5 on Windows with python-flint 0.9.0, mpmath 1.3.0, NumPy 2.2.6, SciPy 1.16.1 and SymPy 1.14.0. Times are approximate wall-clock measurements or ranges across several commands.

| # | Result | Executed checks and comparison | Runtime |
|---|---|---|---|
| 1 | PASS | Recomputed k = 12 and 60. The gamma prefixes were `8.630028744811` and `43.663446057719`, matching the successful 800-bisection archive. | 0.4 s and 105.7 s |
| 2 | PASS | Exact edge signs at 118, 119 and 150. The central k = 117 and repaired k = 118 stencils passed. The central root brackets at 117 and 118 matched the archived 65-place decimals. | ~3 s |
| 3 | PASS | Replayed endpoint signs through 400 and full stencil checks at 5, 151 and 400. Compared all 250 saved k = 151–400 cases against the separate bracket log. The k = 151 and 400 lines ended in `835 PASS` and `2080 PASS`. | Seconds for coverage and endpoints, tens of seconds for the largest stencil |
| 4 | PASS | Replayed k = 401 with exact integers and 650, 787, 921, 932, 1001 and 1100 with Arb and the verifier's exact fallback as applicable. All returned the logged integers. The k = 1100 floor was `803936056003887242231535515`. Checked all 700 manuscript gap rows against the saved PASS data. | ~20 s across selected replays |
| 5 | PASS | At k = 240, both LDL sequences were interval-certified positive. The lower endpoint values were near `5.50867434217e-66` and `1.06506772586e-63` in units of the variance. After integrating the saturated core explicitly, the numerical scaling check reproduced `x*=0.7960961265` and the displayed increment constant. | ~9 s |
| 6 | PASS | Arb reproduced the opposing stationarity residual signs and the v₀ and ℓ prefixes in `r10b_arb.txt`. The rational-grid margins matched `r9b_bound.txt`. Finite replays matched the successful k = 118 and 420 rows. | ~2 s for Arb, tens of seconds for the grid and finite stencils |
| 7 | PASS | Arb reproduced the transfer window and the harmonic-measure model values. The numerical fit and 390 edge checks agreed with the manuscript, including the outer margin rounded to `-4.040`. The fit and model calculation leave the conjecture open. | Seconds for Arb and fits, tens of seconds for edge checks |
| 8 | PASS for the cited certified bounds spot checks. NOT-RUN for historical large-order candidates. | Exact sign-tree values at 10 and 60 were `722581729` and `700010643` in units of 10⁻⁸. The rational witness table, two-sided table and HSTZ rounding boxes matched. The numerical N = 21 value was reproduced at 50 digits. Searches at 61 and 81 gave alternative enclosed witnesses near `1.780700` and `1.695820`; coefficients for the original historical candidates were unavailable. The non-harmonic optimization and global optimality searches were outside these replays. | <1 s for the witness summary, several seconds each for the table and Arb checks, longer for the high-precision numerical diagnostic |
| 9 | PASS (local and exterior) | Re-solved 6, 7 and 8 and matched the saved decimal and polynomial fields, including exact B₇ = 15. Reproduced all nine endpoint dual margins in the notes. Exterior: see below. | ~4 s; exterior seconds |
| 10 | PASS (local and exterior) | Re-solved 19 and 30, and audited the primitive polynomial and isolating cells at 19. The s = 30 local result matched `r10d_30log.txt` and the JSON after the overflow recorded in `r10d_log.txt`. | ~5 s for 19 and its audit, ~10 s for 30; exterior: see below |
| 11 | PASS (local and exterior) | Audited the saved polynomials and cells at 41, 63 and 66 and re-solved their local proofs. Matched the saved radius, pole and polynomial fields. Exterior: see below. | Tens of seconds depending on case; ~21 s for 63; exterior 1–7 min per degree |
| 12 | PASS for the three certified witnesses. NOT-RUN for the broader numerical sweep. | Arb and the floating-point replay agreed on 60.53869, 170.73382 and 416.50750, matching the corrected values printed in the paper. | Seconds for Arb; longer for the numerical search |
| 13 | PASS | The exact determinant at the largest feasible gauge parameter is `-98719/23296`. The fixed-parity rounding counterexample has no admissible integer sequence for shift zero. | A few seconds |
| L | PASS | All 25 packaged sources and pins match the checked project up to line endings, including the renamed audit file. Lean 4.36.0 and Mathlib 4.36.0 built successfully. Each of the 224 distinct audited declarations uses only `propext`, `Classical.choice` and `Quot.sound`. | ~164 s for the build and ~39 s for the axiom audit |

## Successful runs after retries

- For k = 650 use `r11a_cert_retry.txt`. For k = 787 use `r11a_cert_787_787.txt`. For k = 921 and 932 use `r11a_cert_retry.txt` or the matching final rows in `r11a_cert_901_940.txt`. The older FAIL records document unsuccessful attempts.
- The growth sweep's `r9b_cert.txt` includes failed candidates. Use `r9b_pass.txt` for the final stencil rows. The k = 500 and 501 exploratory entries in `r10b_extend.txt` list bad nodes; the corresponding final certificates are in `r10a_cert_403_610.txt`.
- For s = 30 the historical successful run is `r10d_30log.txt`. The 14R replay checked the local proof for that case.

## Exterior exclusion replay for the exact optima (rows 9–11)

The release replay ran every degree 6 ≤ s ≤ 70 with `--exterior` from this package, with the shared modules in
[`common/`](common/README.md). For each degree the driver re-derived the local proof, regenerated the exterior exclusion
rows and re-checked every row in exact rational arithmetic. All 65 degrees passed. Each regenerated row count equals the
archived count, giving 389 rows for s = 6–18 and 1,743 for s = 19–40, as stated in the paper. Runtimes ranged from
under a second for small s to about seven minutes for s near 70, on six parallel processes. Per-degree log:
[`common/exterior_replay_release.txt`](common/exterior_replay_release.txt).
