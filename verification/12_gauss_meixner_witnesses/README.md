# Gauss–Meixner lower witnesses

Arb encloses the finite Jacobi roots and geometric moments, then brackets the equality parameter with the tail polynomial fixed.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r12p_meixner_arb.py` | radius balls around 60.53869181446821, 170.7338217532771, 416.5075003984930 | a few seconds |

`check_12r_meixner.py` is the floating-point search replay for the three corrected witnesses. It takes longer and its output rounds to 60.53869, 170.73382, 416.50750.
