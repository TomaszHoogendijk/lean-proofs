#!/usr/bin/env python3
"""Evaluate the general strategy on one legal colouring, with no precomputed tables."""
from sys import argv


def unmatched(block, used):
    closes, opens = [], []
    for c in block:
        if c not in used:
            opens.append(c)
        elif opens:
            opens.pop()
        else:
            closes.append(c)
    return closes, opens


def endpoint_guesses(k, used):
    """Both endpoints see exactly the k clique colours."""
    m = 2*k + 2
    _, opens = unmatched(range(m), used)
    a, b = opens[:2]  # later free opens cancel across the seam
    return (a, b) if b-a <= k+1 else (b, a)


def clique_guess(k, a, b, others):
    """Only the ordered endpoints and the k−1 other clique hats are inputs."""
    m = 2*k + 2
    after = list(range(a+1, m)) + list(range(a))
    if a == b:
        return unmatched(after, others)[1][0]
    p = after.index(b)
    P, Q = after[:p], after[p+1:]
    if p < k or (p == k and a < b):
        return unmatched(P + Q, others)[1][0]
    ell = k if k % 2 else (k-1 if Q else k+1)
    left, middle = P[:ell], P[ell:]
    X, U = unmatched(left, others)
    Y, V = unmatched(middle, others)
    Z, W = unmatched(Q, others)
    i, j, r = len(X)+len(U), len(Y)+len(V), len(Z)+len(W)
    if j != i+r:
        return unmatched(P + Q, others)[1][0]
    # Invert the path in the exceptional rectangle.
    if len(X) == i and len(Z) < r:
        return W[0]
    if not Z and 1 <= len(X) < i:
        return U[0]
    return V[0] if V else 0  # default on an unused view


def play(colours):
    k = len(colours) - 2
    if k < 1 or any(c < 0 or c >= 2*k + 2 for c in colours):
        raise ValueError("use n ≥ 3 hats labelled from 0 to 2n−3")
    a, b = colours[:2]
    used = set(colours[2:])
    if len(used) != k or a in used or b in used:
        raise ValueError("only vertices 0 and 1 may have the same hat")
    guesses = list(endpoint_guesses(k, used))
    for j in range(2, len(colours)):
        others = set(colours[2:j]) | set(colours[j+1:])
        guesses.append(clique_guess(k, a, b, others))
    return guesses


if __name__ == "__main__":
    try:
        hats = list(map(int, argv[1:]))
        answers = play(hats)
    except ValueError as error:
        raise SystemExit(f"{error}. Example: python3 play.py 0 3 2")
    print("Vertex   Hat   Guess")
    for v, (c, guess) in enumerate(zip(hats, answers)):
        print(f"{v:6} {c:5} {guess:7}  {'correct' if c == guess else ''}".rstrip())
