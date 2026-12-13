# First failure of the central stencil

The exact edge test establishes strict failure of the consecutive stencil at k = 118. The stencil test verifies selected central and repaired stencils. The root test checks rational brackets for the central polynomial.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r8a_independent.py` | 118 232 … PASS | under 2 seconds |
| `python r8a_stencil.py 117 '118,232'` | 117 [] 665 PASS and 118 [232] 670 PASS | under 2 seconds |
| `python r8b_roots.py 117 118` | 118 85.995788393859326… PASS | under 1 second |

The archived central root in `r8b_roots.txt` is distinct from the repaired root. The exact k = 118 sign test is independent of the historical 900-digit confirmation.
