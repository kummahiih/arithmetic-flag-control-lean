#!/usr/bin/env python3
"""Additional exact, finite controls for Arithmetic Control, revision 3.

Run with Python 3.10+ and the standard library. Matrices are tuples of rows.
All checks use explicit exceptions, including under python -O.
"""

from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd, lcm


def check(ok, message):
    if not ok:
        raise AssertionError(message)


def diagonals(n, m):
    """All ordered factorizations, with no restriction on relative sizes."""
    if n == 1:
        yield (m,)
        return
    for d in range(1, m + 1):
        if m % d == 0:
            for tail in diagonals(n - 1, m // d):
                yield (d,) + tail


def shears(d):
    n = len(d)
    positions = tuple(combinations(range(n), 2))
    rows = [[x if i == j else 0 for j in range(n)] for i, x in enumerate(d)]
    for entries in product(*(range(d[i]) for i, _ in positions)):
        for (i, j), x in zip(positions, entries):
            rows[i][j] = x
        yield tuple(map(tuple, rows))


def hnfs(n, m):
    for d in diagonals(n, m):
        yield from shears(d)


def cubic_metric(h):
    """Test successive squared lengths by leading Gram determinants.

    Fraction-free elimination gives consecutive leading determinants D_i.
    The squared quotient lengths are D_i / D_(i-1), with D_0 = 1.
    """
    columns = tuple(zip(*h))
    g = [[sum(a*b for a, b in zip(x, y)) for y in columns] for x in columns]
    determinants = [1]
    for i in range(4):
        pivot = g[i][i]
        check(pivot > 0, "positive leading Gram determinant")
        for j in range(i + 1, 4):
            for k in range(j, 4):
                value = pivot * g[j][k] - g[i][j] * g[i][k]
                g[j][k], rem = divmod(value, determinants[-1])
                check(rem == 0, "inexact Gram elimination")
        determinants.append(pivot)
    d = determinants
    return d[4], all(d[i]**2 < d[i-1] * d[i+1] for i in (1, 2, 3))


def cubic_four():
    hits = set()
    tested = tuples = 0
    for m in range(1, 25):
        for d in diagonals(4, m):
            tuples += 1
            for h in shears(d):
                tested += 1
                determinant, passes = cubic_metric(h)
                check(determinant == m*m, "cubic Gram determinant")
                if passes:
                    hits.add((m, h))
    check((tuples, tested) == (408, 201677), "incomplete cubic traversal")
    expected = {(24, h) for h in shears((1, 2, 3, 4))}
    check(hits == expected and len(hits) == 12, "cubic winners")
    print("Cubic flag: 408 diagonals, 201677 HNFs, 12 winners at index 24")


def plane():
    # For columns (m,0), (s,1), take the shortest representative of
    # (s,1) modulo the first column. Any |y| >= 2 costs at least 16.
    for m, target in ((3, (4, 5, 5)), (4, (4, 5, 8, 5))):
        for s, expected in enumerate(target):
            x = s if 2*s <= m else s-m
            check((x-s) % m == 0 and x*x + 4 == expected, "shear witness")
            shortest = min(m*m, x*x + 4)
            check((shortest == 2*m) == ((m, s) == (4, 2)), "plane tie")
            check(shortest <= 2*m, "strict plane instability or tie")
    print("Plane: seven shear witnesses, one tie at (4, 2)")


INDICES = (1, 2, 3, 4, 8)
MOD = lcm(*INDICES)


def identity(n):
    return tuple(tuple(int(i == j) for j in range(n)) for i in range(n))


def intersection(h, embedding):
    """Congruences on z for membership of E z in H Z^n.

    Every sampled determinant divides MOD. Thus B = MOD H^(-1) E is integral,
    and membership means B z = 0 modulo MOD. Equal row spans imply exactly
    the same membership test. No columns of H are presumed to lie in E Z^k.
    """
    n, k = len(h), len(embedding[0])
    rows = [None] * n
    for i in reversed(range(n)):
        residual = [MOD * x for x in embedding[i]]
        for j in range(i + 1, n):
            if h[i][j] != 0:
                for t in range(k):
                    residual[t] -= h[i][j] * rows[j][t]
        check(all(x % h[i][i] == 0 for x in residual), "nonintegral inverse")
        rows[i] = tuple(x // h[i][i] for x in residual)

    span = {(0,) * k}
    for row in rows:
        step = tuple(x % MOD for x in row)
        if step in span:
            continue
        # The old span and its successive translates partition the new one.
        old = tuple(span)
        delta = step
        while delta not in span:
            span.update(tuple((a + b) % MOD for a, b in zip(x, delta))
                        for x in old)
            delta = tuple((a + b) % MOD for a, b in zip(delta, step))
    return frozenset(span)


@lru_cache(maxsize=None)
def short_candidates(a):
    """All strictly destabilizing ambient grid points for a rank-three block.

    The primal lattice lies in Z^3. Its dual (in the pairing of coefficient
    vectors and covectors) lies in (1/a) Z^3 since a Z^3 lies in the lattice.
    The Gram matrices are diag(1,1,2) and diag(1,1,1/2), respectively.
    On a dual candidate w/a, the test is
       ((2 w_1^2 + 2 w_2^2 + w_3^2) / (2 a^2))^3 < 1 / (2 a^2).
    All weights are >= 1, so a coordinate's sixth power bounds the
    corresponding cubed norm from below.
    """
    def vectors(weights, bound):
        radius = 0
        while (radius + 1)**6 < bound:
            radius += 1
        for w in product(range(-radius, radius+1), repeat=3):
            norm = sum(c*x*x for c, x in zip(weights, w))
            if 0 < norm**3 < bound:
                yield w

    return (tuple(vectors((1, 1, 2), 2*a*a)),
            tuple(vectors((2, 2, 1), 4*a**4)))


def semistable(h, key, a):
    primal, dual = short_candidates(a)
    for x in primal:
        if all(sum(c*t for c, t in zip(row, x)) % MOD == 0 for row in key):
            return False
    columns = tuple(zip(*h))
    for w in dual:
        if all(sum(c*t for c, t in zip(col, w)) % a == 0 for col in columns):
            return False
    return True


def kernel_table():
    # Build independent catalogues of subgroups in the stage and the kernel.
    # Restricting the congruences to z_4 = 0 identifies the actual first stage.
    stages = {}
    kernels = {}
    for u in INDICES:
        for h in hnfs(3, u):
            key = intersection(h, identity(3))
            check(key not in stages, "duplicate stage membership test")
            stages[key] = (u, semistable(h, key, u))
    check([sum(ok for a, ok in stages.values() if a == m) for m in INDICES]
          == [0, 2, 0, 1, 1], "rank-three semistability counts")
    for u in INDICES:
        for h in hnfs(4, u):
            key = intersection(h, identity(4))
            check(key not in kernels, "duplicate kernel membership test")
            stage = frozenset(row[:3] for row in key)
            a, stable = stages[stage]
            check(u % a == 0, "stage index")
            # D_stage = 2 a^2, D_kernel = 2 u^2. The projected line has
            # squared length D_kernel / D_stage, with strict comparison.
            kernels[key] = (u, stable and 2*a*a < (u // a)**6)
    check([sum(m == u for u, _ in kernels.values()) for m in INDICES]
          == [1, 15, 40, 155, 1395], "kernel totals")
    check([sum(m == u and ok for u, ok in kernels.values()) for m in INDICES]
          == [0, 0, 0, 4, 8], "kernel flag counts")
    return kernels


def ambient():
    kernels = kernel_table()
    for name, t in (("Coordinate", 0), ("Tilted", 1)):
        # In y coordinates the metric and maps are those of Section 8.2.
        # y = (x_1,...,x_4, x_5 + t*(x_1+...+x_4)). Enumerate HNFs in x.
        embedding = identity(4) + ((-t,) * 4,)
        for m, total, hits in zip(INDICES, (1, 31, 121, 651, 11811),
                                  (0, 0, 0, 16, 80)):
            fibres = Counter()
            accepted = 0
            for h in hnfs(5, m):
                key = intersection(h, embedding)
                u, good = kernels[key]
                v = gcd(*(col[4] + t*sum(col[:4]) for col in zip(*h)))
                check(u*v == m, "index of intersection times index of image")
                fibres[key, v] += 1
                accepted += good
            expected = {(key, m//u): u for key, (u, _) in kernels.items()
                        if m % u == 0}
            check(fibres == expected, "individual ambient lift families")
            check((sum(fibres.values()), accepted) == (total, hits),
                  "ambient HNF counts")
        print(f"{name} kernel: 12615 ambient HNFs, flag counts 0, 0, 0, 16, 80")


if __name__ == "__main__":
    cubic_four()
    plane()
    ambient()
    print("PASS — finite flag and intersection checks")
