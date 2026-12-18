"""Integer certificates for arXiv:1912.08770, section 5, Conjecture 1.

Run python -I -B odd/ie_recount.py. Uses only Python's standard library.
All triples of support points are ordered and include equal entries.
Each histogram records every attained target. All omitted targets have
count zero, including all nonintegers since all coefficients are integral.
"""
from collections import Counter
from itertools import product
from pathlib import Path
import json


EXAMPLES = {'uniform7': {x: 1 for x in (0, 4, 8, 15, 16, 17, 30)}}
# (total single-draw weight, count for X+Y=2Z, peak ++-, peak +++)
EXPECTED = {'uniform7': (7, 17, 16, 15)}
SIGNS = list(product((-1, 1), repeat=3))
ALT = (1, 1, -2)


def check_short_proof():
    a = sorted(EXAMPLES['uniform7'])
    sums = [x+y for x in a for y in a if x < y]
    assert len(set(sums)) == len(sums) == 21
    t = sorted(set(sums).intersection(2*x for x in a))
    assert t == [8, 16, 30, 32, 34]
    triples = [(x, y, z) for x in a for y in a for z in a if x < y < z and x+z == 2*y]
    assert sorted(2*y for _, y, _ in triples) == t
    for sign, exceptional in [(1, 0), (-1, 38)]:
        frequency = Counter(v-sign*x for v in t for x in a)
        assert {k: m for k, m in frequency.items() if m > 2} == {exceptional: 3}


def count(w, coeff):
    a, b, c = coeff
    counts = Counter()
    for x, y, z in product(w, repeat=3):
        counts[a*x+b*y+c*z] += w[x]*w[y]*w[z]
    assert sum(counts.values()) == sum(w.values())**3
    # Second computation, adding one independent summand at a time.
    prev = Counter({0: 1})
    for d in coeff:
        nxt = Counter()
        for v, n in prev.items():
            for x, wx in w.items():
                nxt[v+d*x] += n*wx
        prev = nxt
    assert counts == prev
    return counts


def record(w, name):
    assert all(isinstance(k, int) and isinstance(v, int) and v > 0 for k, v in w.items())
    n = sum(w.values())
    rows = {a: count(w, a) for a in SIGNS + [ALT]}
    same = max(rows[(1, 1, 1)].values())
    mixed = max(rows[(1, 1, -1)].values())
    best = max(max(rows[s].values()) for s in SIGNS)
    candidate = rows[ALT][0]
    assert best == max(same, mixed)
    assert (n, candidate, mixed, same) == EXPECTED[name]
    assert candidate > best
    for s in SIGNS:
        assert rows[tuple(-a for a in s)] == {-v: k for v, k in rows[s].items()}
        assert rows[s] == rows[tuple(sorted(s))]
    histograms = []
    for s, r in rows.items():
        peak = max(r.values())
        histograms.append(dict(coefficients=s, maximum=peak,
                               maximizing_targets=sorted(t for t in r if r[t] == peak),
                               target_count_pairs=sorted(r.items())))
    return dict(support_mass_pairs=sorted(w.items()), denominator=n**3,
                x_plus_y_equals_twice_z=candidate, best_sign=best, margin=candidate-best,
                refutes=candidate > best, histograms=histograms)


def main():
    if not __debug__:
        raise RuntimeError('Run without -O to retain the checks.')
    check_short_proof()
    evidence = {name: record(w, name) for name, w in EXAMPLES.items()}
    for name, item in evidence.items():
        print(name, item['x_plus_y_equals_twice_z'], item['best_sign'], item['denominator'])
    out = dict(note='All probabilities are counts over that example denominator. '
                    'Each target absent from a histogram has count zero.',
               examples=evidence)
    saved = Path(__file__).with_name('ie_evidence.json').read_bytes()
    assert json.loads(saved) == json.loads(json.dumps(out)), 'histograms differ'
    print('All nine one-digit histograms match.')


if __name__ == '__main__':
    main()
