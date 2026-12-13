# Restricted-family parity transfer

Arb encloses the transfer bounds and evaluates the conjectural harmonic-measure model. The fit and edge scripts use the saved exact stencil data for numerical comparisons.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r11b_transfer_arb.py` | bounds for transfer split [0.3921738753 …] [0.3990932868 …] | under 2 seconds |
| `python r12p_transfers_arb.py` | Eeo - v endpoint balls [0.39367132579 …] [0.39752781901 …] | a few seconds |
| `python check_13b_parity.py` | fit a + b/k on 611..999: a - C = -6.513e-05, b = +0.1320 | under 1 second |

`check_13b_edges.py` additionally reports 390 stencils, zero holes below the inner edge and zero outer sites beyond the outer edge. The limit formula remains conjectural.
