# Exact B_s, s = 41–70 (local proof and exterior exclusion)

The exact solver checks local moment and sign conditions. The audit checks primitive irreducible polynomials and rational isolating intervals. The replay drivers use the saved active sets as seeds.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r11d_audit.py 41 63 66` | audit 41: y degree 99, r degree 198, 108 exterior rows, local replay False | tens of seconds |
| `python r11d_exact.py 41` | 41 209.089133549293184284331853895680 PASS local proof | tens of seconds |
| `python r11d_exact.py --exterior 41` | 41 209.089133549293184284331853895680 PASS local proof and exterior cover, 108 rows; archived run 108 rows | a few minutes |
| `python replay_13d_bs66_70.py 66` | audit 66: y degree 121, r degree 121, 157 exterior rows, local replay True | tens of seconds or longer |

Compare with `r11d_41.json`, `r11d_63.json`, `r11d_66.json` and `replay_13d_bs66_70_output.txt`. With `--exterior` the driver regenerates the exterior exclusion rows with the shared generator in [`../common`](../common/README.md) and re-checks every row in exact arithmetic. The release replay (December 2026) ran `--exterior` for every s = 41–70. All passed, with the same row count per degree as the archived runs; each degree took from about one to seven minutes.
