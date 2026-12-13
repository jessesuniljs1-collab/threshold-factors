# Finite lattice certificates through k = 400

The stencil and endpoint signs supply the finite checks behind the strict 4k/5 bound, with the 5k/6 endpoint at k = 3. Earlier stencils are covered in rows 1 and 2.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r9a_bound.py` | 2..400 PASS at 4k/5 except k=3 at 5k/6 | about 7 seconds |
| `python r9a_cert.py 5 '151,299' '400,788,794,800'` | 151 [299] 835 PASS and 400 [788, 794, 800] 2080 PASS | tens of seconds |
| `python r9a_check.py` | All 250 cases match the bracket run. | under 1 second |

The cover check reads `r9a_log.txt`, `r9a_repair.txt` and `r9a_brackets.txt`. The manuscript supplies the analytic tail for k ≥ 401.
