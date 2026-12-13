# Shared modules for the exact repeated-pole optima (folders 09–11)

| File | Role |
|---|---|
| `x1lp.py` | exact finite-grid simplex used by the cover generator (rational arithmetic, no floating point) |
| `x1upper.py` | `tryone`: proposes one exterior exclusion row (an integer node set and a tangent point $t$) for a slab of pole parameters. **Untrusted**: it only proposes rows. |
| `x1verify.py` | exact checks (`monic`, `geom`, `dot`, `certify_upper`) using integer and `fractions.Fraction` arithmetic only |

The drivers `r8d_exact.py`, `r10d_exact.py` and `r11d_exact.py` add this folder to `sys.path`. With `--exterior` they
generate the exterior rows that exclude every pole parameter outside the local cell and re-check every generated row in
exact arithmetic before accepting it: integrality and distinctness of the nodes, the moment identity, the sign of each
Lagrange weight at the nodes, and the strict inequality at both radius endpoints. Only these checks are trusted; the
generator's heuristics are not.
