"""Named forms on the two-move space Fin 6 → G and the transposition.

Coordinates: X = 0, Y = 1, C = 2, C' = 3, E = 4, E' = 5.  The transposition exchanges the
two endpoints and the two moves: X ↔ Y, C ↔ E, C' ↔ E'.
"""

TAU = [1, 0, 4, 5, 2, 3]


def tvec(v):
    return tuple(v[TAU[i]] for i in range(6))


# (p-name, vector, description, transposed name, transposed description)
P_FORMS = [
    ("rX", (1, 0, 0, 0, 0, 0), "X", "rY", "Y"),
    ("rC", (0, 0, 1, 0, 0, 0), "C", "rE", "E"),
    ("rCp", (0, 0, 0, 1, 0, 0), "C'", "rEp", "E'"),
    ("rp", (0, 0, 1, -1, 0, 0), "p = C - C'", "rq", "q = E - E'"),
    ("rXp", (1, 0, -1, 1, 0, 0), "X' = X - p", "rYp", "Y' = Y - q"),
    ("rD0", (1, -1, 0, 0, 0, 0), "D₀ = X - Y", "rmD0", "Y - X"),
    ("rF", (1, 0, -1, 0, 0, 0), "F = X - C", "rFY", "Y - E"),
    ("rL", (-1, 1, 1, 0, 0, 0), "L = C + Y - X", "rLY", "E + X - Y"),
    ("rS0", (1, 1, 0, 0, 0, 0), "X + Y", "rS0", "X + Y"),
    ("rU", (1, 0, 0, 0, 1, -1), "U = X + q", "rH0", "H₀ = Y + p"),
    ("rV", (1, -1, 0, 0, 1, -1), "V = X - Y'", "rtV", "Y - X'"),
    ("rW", (0, -1, -1, 1, 1, -1), "W = -Y' - p", "rtW", "-X' - q"),
    ("rNn", (1, -1, 0, 1, 1, -1), "N = W + X + C = X + C' - Y'", "rtNn", "Y + E' - X'"),
    ("rR", (1, 0, 0, 1, 1, -1), "R = U + C'", "rtR", "H₀ + E'"),
    ("rK1", (1, 0, 0, 1, 0, 0), "X + C' = X' + C", "rtK1", "Y + E' = Y' + E"),
    ("rWX", (1, -1, -1, 1, 1, -1), "W + X = X' - Y'", "rmWX", "Y' - X'"),
    ("rWC", (0, -1, 0, 1, 1, -1), "W + C = C' - Y'", "rtWC", "E' - X'"),
    ("rJ", (0, -1, 0, 1, 0, 0), "J = C' - Y", "rtJ", "E' - X"),
    ("rP", (1, -1, -1, 1, 0, 0), "P = X' - Y", "rtP", "Y' - X"),
    ("rDC", (0, -1, 1, 0, 0, 0), "D_C = C - Y", "rtDC", "E - X"),
    ("rLb", (1, 1, -1, 0, 0, 0), "L̄ = X - C + Y", "rtLb", "Y - E + X"),
    ("rmp", (0, 0, -1, 1, 0, 0), "-p", "rmq", "-q"),
    ("rZ0", (0, 0, 0, 0, 0, 0), "0", "rZ0", "0"),
]

# forms that take values in A, and the Lean lemma that says so
A_KIND = {(1, 0, 0, 0, 0, 0): "X", (0, 1, 0, 0, 0, 0): "Y", (0, 0, 1, 0, 0, 0): "C",
          (0, 0, 0, 1, 0, 0): "Cp", (1, 0, -1, 1, 0, 0): "Xp", (0, 0, 0, 0, 1, 0): "E",
          (0, 0, 0, 0, 0, 1): "Ep", (0, 1, 0, 0, -1, 1): "Yp"}

# the seven edges of `edgeL6`, as (first, second)
EDGES = [((1, 0, 0, 0, 0, 0), (0, 1, 0, 0, 0, 0)), ((0, 0, 1, 0, 0, 0), (0, 1, 0, 0, 0, 0)),
         ((0, 0, 0, 1, 0, 0), (0, 1, 0, 0, 0, 0)), ((1, 0, -1, 1, 0, 0), (0, 1, 0, 0, 0, 0)),
         ((1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0)), ((1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 0, 1)),
         ((1, 0, 0, 0, 0, 0), (0, 1, 0, 0, -1, 1))]

THETA = {
    "Xa": [(1, 0, -1, 1, 0, 0), (0, 1, 0, 0, 0, 0), (0, 0, 0, 1, 0, 0), (0, 0, 1, 0, 0, 0),
           (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1)],
    "Xb": [(0, 0, 1, 0, 0, 0), (0, 1, 0, 0, 0, 0), (1, 0, 0, 0, 0, 0), (1, 0, -1, 1, 0, 0),
           (0, 0, 0, 0, 1, 0), (0, 0, 0, 0, 0, 1)],
    "Ya": [(1, 0, 0, 0, 0, 0), (0, 1, 0, 0, -1, 1), (0, 0, 1, 0, 0, 0), (0, 0, 0, 1, 0, 0),
           (0, 0, 0, 0, 0, 1), (0, 0, 0, 0, 1, 0)],
    "Yb": [(1, 0, 0, 0, 0, 0), (0, 0, 0, 0, 1, 0), (0, 0, 1, 0, 0, 0), (0, 0, 0, 1, 0, 0),
           (0, 1, 0, 0, 0, 0), (0, 1, 0, 0, -1, 1)],
}


def img(v, kind):
    Th = THETA[kind]
    return tuple(sum(v[i] * Th[i][j] for i in range(6)) for j in range(6))


class Registry:
    def __init__(self):
        self.names, self.vecs, self.docs = [], [], []
        self.byvec = {}
        self.tname = {}
        for n, v, d, tn, td in P_FORMS:
            self.add(n, v, d)
            self.add(tn, tvec(v), td)
        for n, v, d, tn, td in P_FORMS:
            self.tname[n] = self.byvec[tvec(v)]
            self.tname[self.byvec[tvec(v)]] = n
        self.auto = 0

    def add(self, name, v, doc=""):
        v = tuple(v)
        if v in self.byvec:
            return self.byvec[v]
        self.names.append(name)
        self.vecs.append(v)
        self.docs.append(doc)
        self.byvec[v] = name
        return name

    def name_of(self, v):
        v = tuple(v)
        if v not in self.byvec:
            self.auto += 1
            self.add(f"rf{self.auto}", v, "auto")
        return self.byvec[v]

    def vec(self, n):
        return self.vecs[self.names.index(n)]

    def t(self, n):
        if n not in self.tname:
            tn = self.name_of(tvec(self.vec(n)))
            self.tname[n] = tn
            self.tname[tn] = n
        return self.tname[n]
