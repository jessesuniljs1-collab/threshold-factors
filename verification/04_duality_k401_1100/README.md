# Duality certificates for k = 401–1100

Saved stencils are checked by the integer verifier for the first range and by Arb with exact fallback for the later ranges. Each returned integer is the lower endpoint in units of 10⁻²⁴.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r10a_cert.py 401` | 401 293273846353898754810139691 PASS | a few seconds |
| `python r11a_replay.py 650 787 921 932 1001 1100` | 1100 803936056003887242231535515 PASS | about 15 seconds |
| `python r11a_check.py` | coverage 611 1000 390 superseded failures | under 1 second |

For k = 650 use `r11a_cert_retry.txt`; for k = 787 use `r11a_cert_787_787.txt`; for k = 921 and 932 use `r11a_cert_retry.txt` or the identical final rows of `r11a_cert_901_940.txt`. The named `FAIL` rows are superseded. The k ≥ 1001 reference data are the `r12p_duality_*.txt` PASS rows. `r12p_duality.py` is the full generator and rewrites those files.
