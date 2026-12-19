#!/usr/bin/env python3
"""Exhaustive checks of the general construction on colour SETS, independent of Lean."""
from itertools import combinations
from sys import argv
from play import clique_guess, endpoint_guesses


def reduction(word, used):
    closes, opens = [], []
    for c in word:
        if c in used:
            if opens:
                opens.pop()
            else:
                closes.append(c)
        else:
            opens.append(c)
    return closes, opens


def guesses(k, used):
    n = 2*k + 2
    # Independent characterization: a survivor sees no negative prefix
    # when reading the other colours clockwise starting just after it.
    survivors = []
    for c in range(n):
        if c in used:
            continue
        height = 0
        for offset in range(1, n):
            height += -1 if (c + offset) % n in used else 1
            if height < 0:
                break
        else:
            survivors.append(c)
    a, b = survivors
    return (a, b) if b-a <= k+1 else (b, a)


def deletion(k, a, b, used, stats):
    n = 2*k + 2
    whole = list(range(a+1, n)) + list(range(a))
    if a == b:
        stats['equal'] += 1
        return reduction(whole, used)[0][-1]
    p = whole.index(b)
    P, Q = whole[:p], whole[p+1:]
    if p < k or (p == k and a < b):
        stats['near'] += 1
        return reduction(P + Q, used)[0][-1]
    ell = k if k % 2 else (k-1 if Q else k+1)
    (X, U), (Y, V), (Z, W) = [reduction(block, used) for block in (P[:ell], P[ell:], Q)]
    x, u, y, v, z, w = map(len, (X, U, Y, V, Z, W))
    i, j, r = x+u, y+v, z+w
    if j == i+r:
        stats['rectangle'] += 1
        if x == i and z > 0:
            return Z[-1]
        if z == 0 and x > 1:
            return X[-1]
        assert (x, z) != (1, 0)
        return Y[-1]
    stats['ordinary'] += 1
    if w > x + max(y-u, 0):
        return Z[-1]
    if y > u:
        return Y[-1]
    return X[-1]


def verify(k):
    colours = range(2*k + 2)
    pairs = {frozenset(s): None for s in combinations(colours, k)}
    for used in pairs:
        pairs[used] = guesses(k, used)
        assert pairs[used] == endpoint_guesses(k, used)
    stats = dict(equal=0, near=0, rectangle=0, ordinary=0)
    cases = 0
    for a in colours:
        for b in colours:
            seen = {}
            for used, (g, h) in pairs.items():
                if a in used or b in used:
                    continue
                cases += 1
                if g == a or h == b:
                    continue
                c = deletion(k, a, b, used, stats)
                assert c in used
                view = used - {c}
                assert view not in seen, (a, b, used, seen[view])
                seen[view] = c
                assert clique_guess(k, a, b, view) == c, (k, a, b, view, c)
    assert cases == len(pairs) * (k+2)**2
    assert sum(stats.values()) == len(pairs) * (k+1)**2
    print(f"n={k+2} q={2*k+2} checked {cases} cases, {sum(stats.values())} deletions", stats, flush=True)


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Run without -O so all checks are active.')
    for k in range(1, (int(argv[1]) if len(argv) > 1 else 8)-1):
        verify(k)
