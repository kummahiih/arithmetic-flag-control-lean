#!/usr/bin/env python3
"""Independent finite checks for Arithmetic Control of Canonical Filtrations.

Standard library only. Fixed fixtures, no imports from the research library,
no network, no files written. Finite evidence, not a proof of the paper.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import combinations, product
from math import gcd, prod


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def diag(*values):
    return tuple(tuple(F(x if i == j else 0) for j in range(len(values)))
                 for i, x in enumerate(values))


def tr(a):
    return tuple(zip(*a))


def mm(a, b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b))
                 for row in a)


def gram(g, h):
    return mm(tr(h), mm(g, h))


def minor(a, rows, cols):
    return tuple(tuple(a[i][j] for j in cols) for i in rows)


@lru_cache(maxsize=4096)
def det(a):
    n = len(a)
    if n == 0:
        return F(1)
    if n == 1:
        return F(a[0][0])
    return sum((-1)**j*a[0][j]*det(minor(a,range(1,n),
               tuple(k for k in range(n) if k != j))) for j in range(n))


@lru_cache(maxsize=4096)
def inverse(a):
    n = len(a)
    d = det(a)
    return tuple(tuple((-1)**(i+j)*det(minor(a,
                 tuple(k for k in range(n) if k != j),
                 tuple(k for k in range(n) if k != i)))/d
                 for j in range(n)) for i in range(n))


def projected(g, s, t):
    q = minor(g,range(s,t),range(s,t))
    if not s:
        return q
    v = minor(g,range(s,t),range(s))
    correction = mm(mm(v,inverse(minor(g,range(s),range(s)))),tr(v))
    return tuple(tuple(a-b for a,b in zip(x,y)) for x,y in zip(q,correction))


def hnfs(n, m):
    # Independent exhaustive enumeration of positive diagonals and all
    # row residues; suitable only for these fixed small fixtures.
    for d in product(range(1,m+1),repeat=n):
        if prod(d) != m:
            continue
        pos = tuple((i,j) for i in range(n) for j in range(i+1,n))
        for entries in product(*(range(d[i]) for i,j in pos)):
            h = [list(row) for row in diag(*d)]
            for (i,j), x in zip(pos,entries):
                h[i][j] = x
            yield tuple(tuple(int(x) for x in row) for row in h)


def form(g, w):
    return sum(w[i]*g[i][j]*w[j] for i in range(len(w)) for j in range(len(w)))


def bound(x, p):
    b = 0
    while (b+1)**p <= x:
        b += 1
    return b


def grade_test(g, k):
    """Complete finite box, ranks <=4; Plucker relation for grade two in 4D."""
    n = len(g)
    require(1 <= k < n <= 4, "unsupported grade")
    d = det(g)
    s = tuple(combinations(range(n),k))
    c = tuple(tuple(det(minor(g,i,j)) for j in s) for i in s)
    inv = inverse(c)
    radii = [bound(d**k*inv[i][i]**n,2*n) for i in range(len(s))]
    strict,tie = False,False
    for w in product(*(range(-r,r+1) for r in radii)):
        if gcd(*w) != 1 or next(x for x in w if x) < 0:
            continue
        if n == 4 and k == 2 and w[0]*w[5]-w[1]*w[4]+w[2]*w[3]:
            continue
        z = form(c,w)**n
        strict |= z < d**k
        tie |= z == d**k
    return strict,tie


@lru_cache(maxsize=4096)
def stable(g):
    n = len(g)
    if n == 1:
        return True
    # Independent alternative for ranks 2 and 3: direct line tests,
    # including the dual line test for saturated hyperplanes in rank 3.
    require(n in (2,3), "unsupported local rank")
    return not any(grade_test(a,1)[0] for a in ((g,inverse(g)) if n==3 else (g,)))


@lru_cache(maxsize=4096)
def flag(g, ranks):
    q = tuple(projected(g,s,t) for s,t in zip(ranks,ranks[1:]))
    if not all(stable(a) for a in q):
        return False
    return all(det(a)**len(b) < det(b)**len(a) for a,b in zip(q,q[1:]))


def count(g, ranks, m, kernel_rank=None):
    total = 0
    hits = []
    n = len(g)
    k = n if kernel_rank is None else kernel_rank
    for h in hnfs(n,m):
        total += 1
        # The first k columns of the full HNF generate its intersection
        # with the first k coordinate directions.
        a = tuple(row[:k] for row in h)
        if flag(gram(g,a),ranks):
            hits.append(h)
    return total,hits


def plane_checks():
    q = diag(1,4)
    require([sum(stable(gram(q,h)) for h in hnfs(2,m))
             for m in (3,4)] == [0,1], "projected plane counts")
    good = [h for h in hnfs(2,4) if stable(gram(q,h))]
    require(good == [((4,2),(0,1))], "projected plane HNF")
    require(gram(q,good[0]) == ((16,8),(8,8)), "projected Gram")
    g = ((4,2,0),(2,2,0),(0,0,4))
    require(projected(g,1,3) == q, "oblique projection")
    require([len(count(g,(0,1,3),m)[1]) for m in range(1,5)] == [0,0,0,1],
            "partial flag minimum")
    print("Oblique (1,2) flag: minimum 4, one minimizer")


def complete_and_planar_checks():
    # Complete cubic flag: strict integer slope order, all HNF shears.
    g = diag(1,1,1)
    hits = [len(count(g,(0,1,2,3),m)[1]) for m in range(1,7)]
    require(hits == [0,0,0,0,0,2], "cubic complete flag")
    # Three primitive target directions in a nonorthogonal metric.
    # Columns of U are a primitive direction and a unimodular complement.
    g = ((3,1),(1,5))
    for u in (((1,0),(0,1)),((0,-1),(1,0)),((2,1),(1,1))):
        require(det(u) == 1, "adapted basis")
        a = gram(g,u)
        d = det(a)
        for m in range(1,13):
            expected = sum(k for k in range(1,m+1)
                           if m%k == 0 and k**4*a[0][0]**2 < m*m*d)
            require(len(count(a,(0,1,2),m)[1]) == expected,
                    "planar direction divisor formula")
    print("Complete cubic flag: minimum 6, two minimizers; 36 planar direction counts")


def rank_three_checks():
    g = diag(1,1,2)
    good = []
    for m,expected in enumerate(((1,0),(7,2),(13,0),(35,1)),1):
        total,hits = count(g,(0,3),m)
        require((total,len(hits)) == expected, "rank-three count")
        good.append(hits)
    require(good[1] == [((2,1,0),(0,1,0),(0,0,1)),
                        ((2,1,1),(0,1,0),(0,0,1))], "index-two witnesses")
    require(good[3] == [((2,0,1),(0,2,1),(0,0,1))], "index-four witness")
    # Cross-check primal/dual lines against actual exterior minors.
    for m in range(1,5):
        for h in hnfs(3,m):
            a = gram(g,h)
            require(stable(a) == (not any(grade_test(a,k)[0] for k in (1,2))),
                    "rank-three exterior/dual disagreement")
    print("Rank-three block: semistable counts 0,2,0,1; 56 HNF controls")


def ambient_checks():
    g = diag(1,1,2,1)
    p = diag(1,1,2,1,9)
    ranks = (0,3,4)
    expected = ((1,0,1,0),(15,0,31,0),(40,0,121,0),(155,4,651,16))
    kernel_counts = {}
    for m, row in enumerate(expected,1):
        kt,kh = count(g,ranks,m)
        at,ah = count(p,ranks,m,4)
        kernel_counts[m] = len(kh)
        require((kt,len(kh),at,len(ah)) == row, "ambient table")
        require(len(ah) == sum(kernel_counts[u]*u for u in range(1,m+1)
                              if m%u==0), "ambient convolution")
        if m == 4:
            lifts = {}
            for h in ah:
                k = tuple(row[:4] for row in h[:4])
                lifts[k] = lifts.get(k,0)+1
                require(h[4][:4] == (0,0,0,0) and h[4][4] == 1,
                        "agreement kernel and full complement image")
            require(set(lifts) == set(kh) and set(lifts.values()) == {4},
                    "four distinct lifts of each minimizing kernel")
    h = ((2,1,0,0,0),(0,1,0,0,0),(0,0,1,0,0),
         (0,0,0,2,0),(0,0,0,0,1))
    require(det(h)==4 and flag(gram(g,tuple(row[:4] for row in h[:4])),ranks),
            "congruence witness flag")
    inv = inverse(h)
    accepted = 0
    for x in product(range(2),repeat=5):
        membership = all(y[0].denominator == 1 for y in mm(inv,tuple((z,) for z in x)))
        congruences = (x[0]-x[1])%2==0 and x[3]%2==0
        require(membership == congruences, "congruence membership")
        accepted += membership
    require(accepted == 8, "residue index")
    # Actual coefficient maps f,g agree on all four generators of K intersect R.
    for x in tr(h)[:4]:
        require(x[:4] == (x[0]+x[4],*x[1:4]), "restricted map equality")
    print("Ambient table: 211 kernel HNFs, 804 ambient HNFs; 4 and 16 minima")
    # Nonminimum index: check actual convolution at index 8 including
    # contributions from a proper divisor, not just the minimum.
    kt,kh = count(g,ranks,8)
    at,ah = count(p,ranks,8,4)
    require((kt,len(kh),at,len(ah)) == (1395,8,11811,80),
            "index-eight table")
    require(len(ah) == 4*4+len(kh)*8, "index-eight convolution")
    # Group lifts by actual kernel HNF and complement index, not just totals.
    by_kernel = {}
    for h in ah:
        a = tuple(row[:4] for row in h[:4])
        u = int(det(a))
        require(u*h[4][4] == 8, "ambient index product")
        key = a,h[4][4]
        by_kernel[key] = by_kernel.get(key,0)+1
    _,minimal = count(g,ranks,4)
    expected_lifts = {(a,2):4 for a in minimal}
    expected_lifts.update({(a,1):8 for a in kh})
    require(by_kernel == expected_lifts, "index-eight lift fibres")
    print("Index 8: kernel realizations",len(kh),"ambient realizations",len(ah),
          "ambient HNFs",at)


def stability_checks():
    for n in (2,3,4):
        t = tuple(tuple(1+int(i==j) for j in range(n)) for i in range(n))
        require(det(t)==n+1 and all(grade_test(t,k)==(False,False)
                                   for k in range(1,n)), "A_n strict stability")
    require(grade_test(diag(1,1,1),1)==(False,True), "semistable equality")
    # Explicit integer restriction of the cubic lattice with a root bound.
    h = tuple(tuple(1+3*int(i==j) for j in range(4)) for i in range(4))
    t = tuple(tuple(1+int(i==j) for j in range(4)) for i in range(4))
    a = gram(diag(1,1,1,1),h)
    require(det(h)==189 and det(a)==35721, "root witness index")
    require(all(a[i][j]-9*t[i][j]==1 for i in range(4) for j in range(4)),
            "rank-one positive semidefinite root bound")
    require(all(9**(4*k)*(k+1)**4>det(a)**k for k in range(1,4)),
            "strict root margin")
    require(all(grade_test(a,k)==(False,False) for k in range(1,4)),
            "root witness exterior cross-check")
    g = ((2,1,0,0),(1,2,0,0),(0,0,F(5,2),F(5,4)),(0,0,F(5,4),F(5,2)))
    require(det(g)==F(225,16), "middle-rank determinant")
    require(tuple(grade_test(g,k) for k in (1,2,3)) ==
            ((False,False),(True,False),(False,False)), "middle-rank witness")
    require(det(minor(g,(0,1),(0,1)))==3, "plane determinant")
    print("A2/A3/A4 strict, cube ties, rank-four middle-grade instability")


def main():
    plane_checks()
    complete_and_planar_checks()
    rank_three_checks()
    ambient_checks()
    stability_checks()
    print("PASS — independent finite checks; no general proof or novelty claim")


if __name__ == "__main__":
    main()
