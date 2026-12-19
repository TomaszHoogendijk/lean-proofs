"""Find a second counterexample by testing symmetric eight-element supports."""

from itertools import combinations

p = 61
cubes = {pow(x, 3, p) for x in range(1, p)}

# Try only messages supported on ±{1, a, b, c}. One example suffices.
for a, b, c in combinations(range(2, 31), 3):
    message = {1, a, b, c, p - 1, p - a, p - b, p - c}
    parity = set()
    for i in message:
        # Row i is supported on i + H. Adding over F₂ toggles those positions.
        parity.symmetric_difference_update({(i + h) % p for h in cubes})
    if len(parity) == 6:
        print("Message", sorted(message))
        print("Parity ", sorted(parity))
        print("Weight ", len(message) + len(parity))
        break
else:
    raise SystemExit("No witness found")
