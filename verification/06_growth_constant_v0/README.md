# Growth constant and logarithmic correction

The Arb check brackets the elliptic balance and encloses v₀ and ℓ. The rational-grid script checks the wider sign enclosure using the error estimates of the paper. Other scripts replay selected finite stencils.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r10b_arb.py` | v [0.73122823726003406647… and L [0.07945589727279712997… | about 2 seconds |
| `python r9b_bound.py` | max grid R+2 … margin 99908963123367 and min grid R+2 … margin 421543916253009 | tens of seconds |
| `python r9b_sweep.py 118 118 --replay` | 118 PASS | a few seconds |

Compare with `r10b_arb.txt`, `r9b_bound.txt` and `r9b_pass.txt`. Use `r9b_pass.txt` for successful finite stencils; `r9b_cert.txt` includes earlier failed guesses. The eventual slope result is analytic; the finite calculations supply brackets and examples.
