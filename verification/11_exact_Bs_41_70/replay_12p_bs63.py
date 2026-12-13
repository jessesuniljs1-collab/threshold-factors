"""Recompute local certificates for the recorded replay cases."""
import sys
from r11d_audit import audit

CASES = [63]

if __name__ == "__main__":
    for degree in (list(map(int, sys.argv[1:])) or CASES):
        assert degree in CASES
        audit(degree, local=True)
