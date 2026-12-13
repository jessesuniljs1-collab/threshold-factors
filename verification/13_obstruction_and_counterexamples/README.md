# Six-node obstruction and rejected auxiliary lemma

The obstruction check verifies the signed determinant on the allowed gauge interval. The auxiliary check exhausts the fixed-parity rounding counterexample in integer arithmetic.

Run these commands from this directory with assertions enabled.

| Command | Expected output | Typical spot-check runtime |
|---|---|---|
| `python check_12s_obstruction.py` | det M_S(23/91) = -98719/23296 | about 1 second |
| `python check_12p_lemma13.py` | c_par 0 admissible strictly increasing sequences: [] | under 1 second |

The second check concerns a fixed parity. The alternate parity admits (2, 5, 6). The discarded lemma is unrelated to the formal proof of the six-node obstruction.
