# Exact repeated-pole radii B_s, s = 6–18 (local proof and exterior exclusion)

The active-set calculation recomputes the root, resultant and local signs. The second command checks nine historical unequal-pole optimizer endpoints using exact rational arithmetic.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r8d_exact.py 6 7 8` | 7 15.000000000000000000000000000000 PASS local proof | a few seconds |
| `python r8d_exact.py --exterior 6 7 8` | 7 15.000000000000000000000000000000 PASS local proof and exterior cover, 16 rows; archived run 16 rows | about 2 seconds |
| `python r8d_check.py` | 7 410504 units of 1e-20 | about 2 seconds |

Compare with `r8d_run.txt`, `r8d_replay.txt` and `r8d_notes.md`. With `--exterior` the driver also regenerates the exterior exclusion rows with the shared generator in [`../common`](../common/README.md) and re-checks every row in exact arithmetic. The release replay (December 2026) ran `--exterior` for every s = 6–18: all passed, with 389 rows in total, the same count per degree as the archived run (log: [`../common/exterior_replay_release.txt`](../common/exterior_replay_release.txt)).
