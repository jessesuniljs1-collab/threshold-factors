# Finite budgets and harmonic witnesses

The sign-tree check and local rational witnesses verify the certified columns. Separate calculations evaluate harmonic candidates and the printed HSTZ rounding boxes.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python r8c_check.py 10` | 10 722581729 | a few seconds |
| `python r10c_check.py 60` | 60 700010643 | a few seconds |
| `python r10c_summary.py` | row 3: `221/50`, `0.2009015635006`, `1.8081140715051` | about 1 second |
| `python r11c_bounds.py` | 10000 0.75438 1.15545 0.86546 1.32559 | a few seconds |
| `python r11c_hstz.py` | 43 nominal [0.001022124810105… | a few seconds |
| `python check_13c_harmonic_mp.py` | 0.691278484 2.05982923174995 | several seconds |

Compare with `r10c_summary.txt`, `r10c_table.txt` and Sections 14–15. The float64 harmonic diagnostic gives a less accurate N = 21 value. The reported historical N = 61 and 81 candidate values lack their original coefficients here. `python r11c_harmonic.py 61` and `python r11c_harmonic.py 81` produce independently interval-checked alternative witnesses; these searches do not establish optimality.
