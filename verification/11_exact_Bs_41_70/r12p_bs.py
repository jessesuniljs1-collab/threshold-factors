"""Audit saved stages 61 through 65. Use --local to re-solve their local certificates."""
import argparse
from r11d_audit import audit


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('stages', type=int, nargs='*', choices=range(61, 66))
    parser.add_argument('--local', action='store_true')
    args = parser.parse_args()
    for stage in args.stages or range(61, 66):
        audit(stage, args.local)
