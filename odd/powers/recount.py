"""Independent exact two-digit check. Run with python -I -B recount.py."""

from collections import Counter
from itertools import product

ALPHABET = (0, 4, 8, 15, 16, 17, 30)
SIGNS = tuple(product((-1, 1), repeat=3))
MIDPOINT = (1, 1, -2)


def counts(values, coeff):
    """Enumerate all ordered triples, including those with repeated entries."""
    a, b, c = coeff
    return Counter(a*x + b*y + c*z for x, y, z in product(values, repeat=3))


def audit(base):
    values = tuple(lo + base*hi for lo, hi in product(ALPHABET, repeat=2))
    assert len(set(values)) == len(values) == 49
    print(f"Base {base}, {len(values)} distinct inputs, {len(values)**3} triples per form")
    print("coefficients    targets   at zero   maximum   first maximizer   merged targets")
    best_sign = 0
    for coeff in SIGNS + (MIDPOINT,):
        direct = counts(values, coeff)
        assert sum(direct.values()) == 117649
        peak = max(direct.values())
        first = min(k for k, mass in direct.items() if mass == peak)

        # Independently combine one-digit counts. Keep every collision.
        digit = counts(ALPHABET, coeff)
        grouped = Counter()
        for lo, hi in product(digit, repeat=2):
            grouped[lo + base*hi] += digit[lo] * digit[hi]
        assert direct == grouped
        merged = len(digit)**2 - len(direct)
        print(f"{str(coeff):15} {len(direct):7} {direct[0]:9} {peak:9} {first:17} {merged:16}")

        if coeff in SIGNS:
            best_sign = max(best_sign, peak)
        else:
            midpoint_zero = direct[0]
        if base == 256:
            assert merged == 0 and peak == max(digit.values())**2
            if coeff == MIDPOINT:
                assert direct[0] == peak == 289
            elif len(set(coeff)) == 1:
                assert peak == 225
            else:
                assert direct[0] == peak == 256
        else:
            # Two distinct output digit pairs can encode the same integer.
            assert merged > 0

    print(f"Midpoint at zero {midpoint_zero}, best sign {best_sign}")
    if base == 256:
        assert (midpoint_zero, best_sign) == (289, 256)
    else:
        assert (midpoint_zero, best_sign) == (403, 483)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O to enable all checks.")
    audit(256)
    audit(10)  # Negative control. Input labels remain distinct.
