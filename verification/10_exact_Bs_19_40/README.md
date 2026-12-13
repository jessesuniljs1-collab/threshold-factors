# Exact B_s, s = 19–40 (local proof and exterior exclusion)

The exact solver recomputes local moment and sign checks starting from the saved active sets. The audit checks primitive irreducible polynomials and the rational isolating intervals.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r10d_exact.py 19` | 19 57.351136592530364867485507468588 PASS local proof | a few seconds |
| `python r10d_exact.py --exterior 19` | 19 57.351136592530364867485507468588 PASS local proof and exterior cover, 68 rows; archived run 68 rows | under a minute |
| `python r10d_audit.py 19` | Recorded exterior rows: 68. | a few seconds |

Compare with `r10d_19.json` and the successful row in `r10d_log.txt`. The s = 30 retry is recorded in `r10d_30log.txt` after the overflow in the first run. With `--exterior` the driver regenerates the exterior exclusion rows with the shared generator in [`../common`](../common/README.md) and re-checks every row in exact arithmetic. The release replay (December 2026) ran `--exterior` for every s = 19–40: all passed, with 1,743 rows in total, the same count per degree as the archived runs.
