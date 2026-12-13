# Jacobi and sum-of-squares check at k = 240

Arb encloses the Jacobi parameters, weights and both LDL pivot sequences at one multi-hole stencil. The scaling constants and cover indices are numerical checks.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r12p_sos_arb.py` | All LDL pivots certified positive. | about 5 seconds |
| `python check_13a.py` | x* = 0.7960961265 … 4x*^2/v0 = 3.46687401; m_cover=331; m*=354 | a few seconds |

The pivot bounds match the manuscript and the scale check uses closed-form integration on the saturated core.
