#!/usr/bin/env python3
"""Find strategies by SAT, then check every proper colouring independently.

Run with Python 3 and cadical on PATH, or pass its path via CADICAL.
With --check only the standard library and the two stored tables are used.
"""
from itertools import product, combinations
import json
from pathlib import Path
import os
import subprocess
import sys

HERE = Path(__file__).resolve().parent


def neighbours(n, v):
    return [u for u in range(n) if u != v and u + v != 1]


def solve(n):
    q = 2 * n - 2
    vertices = range(n)
    views = [neighbours(n, v) for v in vertices]
    clauses, ids = [], {}
    for c in product(range(q), repeat=n):
        if any(c[v] == c[u] for v in vertices for u in views[v]):
            continue
        win = []
        for v in vertices:
            view = tuple(c[u] for u in views[v])
            key = (v, view)
            if key not in ids:
                options = {}
                for g in range(q):
                    if g not in view:
                        options[g] = sum(map(len, ids.values())) + len(options) + 1
                ids[key] = options
                clauses.append(list(options.values()))
                clauses.extend([-x, -y] for x, y in combinations(options.values(), 2))
            win.append(ids[key][c[v]])
        clauses.append(win)
    count = sum(map(len, ids.values()))
    cnf = f"p cnf {count} {len(clauses)}\n" + "".join(
        " ".join(map(str, clause)) + " 0\n" for clause in clauses)
    out = subprocess.run([os.environ.get("CADICAL", "cadical"), "-q"],
                         input=cnf, text=True, capture_output=True)
    if out.returncode != 10 or "s SATISFIABLE" not in out.stdout:
        raise RuntimeError(out.stdout + out.stderr)
    print(f"n={n} q={q} SAT, {count} variables, {len(clauses)} clauses")
    yes = {int(x) for line in out.stdout.splitlines() if line.startswith("v ")
           for x in line.split()[1:] if int(x) > 0}
    rows = []
    for (v, view), options in sorted(ids.items()):
        g, = [g for g, var in options.items() if var in yes]
        rows.append([v, list(view), g])
    return rows


def verify(n, rows):
    q = 2 * n - 2
    table = {(v, tuple(view)): g for v, view, g in rows}
    assert len(table) == len(rows) and all(0 <= g < q for g in table.values())
    checked, equal = 0, 0
    used = set()
    for c in product(range(q), repeat=n):
        # Equivalent independent test for K_n minus edge 01.
        if len(set(c[2:])) < n - 2 or set(c[:2]) & set(c[2:]):
            continue
        checked += 1
        equal += (c[0] == c[1])
        keys = [(0, c[2:]), (1, c[2:])] + [
            (v, c[:v] + c[v+1:]) for v in range(2, n)]
        used.update(keys)
        guesses = [table[key] for key in keys]
        assert any(x == y for x, y in zip(guesses, c)), (c, guesses)
    assert used == set(table)
    print(f"n={n} q={q} verified {len(rows)} rules, {checked} proper colourings"
          f" ({equal} equal-endpoint, {checked-equal} distinct-endpoint)")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so all checks are active.")
    for size in (3, 4):
        path = HERE / f"strategy{size}.json"
        if "--check" not in sys.argv:
            candidate = solve(size)
            verify(size, candidate)
            path.write_text("[\n" + ",\n".join(map(json.dumps, candidate)) + "\n]\n")
        else:
            verify(size, json.loads(path.read_text()))
