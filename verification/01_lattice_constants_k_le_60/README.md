# Central lattice constants through k = 60

The exact lattice checks construct rational positivity certificates for the central stencil. The manuscript handles k = 1 analytically.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r7cert_extend_b.py 12 12` | k=12 PASS gamma=8.630028744811 | under 1 second |

`r7cert_extend_2_60.txt` is the successful 800-bisection run. Substitute `60 60` for an endpoint check (roughly two minutes).
