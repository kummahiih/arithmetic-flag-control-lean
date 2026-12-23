#!/usr/bin/env python3
"""Exact finite checks of category-equation roots and two lattice costs.

Only ordinary terms on one connector occur. A state records the left ports
(sinks), right ports (sources) and frozen arrows. Contextual equality in
this fragment compares all three entries. No identity or zero dispatch.
Run with Python 3.10+ and the standard library.
"""

from collections import Counter
from itertools import combinations, product
from math import prod
from typing import NamedTuple


def check(ok, message):
    if not ok:
        raise AssertionError(message)


class State(NamedTuple):
    left: frozenset
    right: frozenset
    edges: frozenset

    def __add__(self, other):
        return State(self.left | other.left, self.right | other.right,
                     self.edges | other.edges)

    def __sub__(self, other):
        return State(self.left - other.left, self.right - other.right,
                     self.edges - other.edges)

    def __mul__(self, other):
        cross = frozenset(product(self.right, other.left))
        return State(self.left, other.right, self.edges | other.edges | cross)


def C(labels):
    ports = frozenset(labels)
    return State(ports, ports, frozenset())


Z = C(())


def word_term(frame, word):
    if not word or frozenset(word) != frozenset(frame):
        raise ValueError("The word must cover the nonempty frame exactly")
    term = C(word[:1])
    for v in word[1:]:
        term = term * C((v,))
    return Z * term * Z


def graph_term(edges):
    """Seal the union of arrows (u, v) meaning that v requires u."""
    term = Z
    for u, v in edges:
        term = term + C((u,)) * C((v,))
    return Z * term * Z


def equation(U, X, H):
    P = (U - X) * X
    return P - (P - H)


def subsets(items):
    for k in range(len(items) + 1):
        yield from map(frozenset, combinations(items, k))


def solve_by_subsets(frame, H):
    """Reference oracle only. Compare the entire equation against Z."""
    U = C(frame)
    return tuple(s for s in subsets(frame) if equation(U, C(s), H) == Z)


def scan(word):
    """Return pairs of cut positions and the corresponding prefix sets."""
    last = {v: i for i, v in enumerate(word, 1)}
    seen = set()
    end = 0
    cuts = [(0, frozenset())]
    for i, v in enumerate(word, 1):
        seen.add(v)
        end = max(end, last[v])
        if i == end:
            cuts.append((i, frozenset(seen)))
    return tuple(cuts)


def encode(frame, stages):
    """Use one cycle for each tied block and connect consecutive pieces."""
    word = []
    for before, after in zip(stages, stages[1:]):
        block = [v for v in frame if v in after - before]
        if not block or not before < after:
            raise ValueError("Blocks must be nonempty and nested by stage")
        word.extend(block)
        if len(block) > 1:
            word.append(block[0])
    if not word or stages[0] or stages[-1] != frozenset(frame):
        raise ValueError("The chain must go from empty to full")
    return tuple(word)


def principal_roots(frame, H):
    """For each v, collect all vertices reaching v, including v itself."""
    incoming = {v: set() for v in frame}
    if not incoming or len(incoming) != len(frame):
        raise ValueError("The frame needs distinct labels and positive size")
    for u, v in H.edges:
        if u not in incoming or v not in incoming:
            raise ValueError("Arrow outside the frame")
        incoming[v].add(u)
    roots = {}
    for v in frame:
        seen, todo = {v}, [v]
        while todo:
            for u in incoming[todo.pop()]:
                if u not in seen:
                    seen.add(u)
                    todo.append(u)
        roots[v] = frozenset(seen)
    return roots


def from_graph(frame, H):
    """Use only the arrow relation. Reject incomparable principal roots."""
    roots = set(principal_roots(frame, H).values())
    chain = (frozenset(), *sorted(roots, key=len))
    for a, b in zip(chain, chain[1:]):
        if not a < b:
            raise ValueError(a, b)
    return chain


def word_checks():
    shortest = {}
    count = covering = 0
    for length in range(1, 8):
        for word in product("abcd", repeat=length):
            count += 1
            frame = tuple(sorted(set(word)))
            H = word_term(frame, word)
            check(H == State(Z.left, Z.right, frozenset(zip(word, word[1:]))),
                  "sealed product or arrow orientation")
            cuts = scan(word)
            direct = tuple((i, frozenset(word[:i])) for i in range(length + 1)
                           if set(word[:i]).isdisjoint(word[i:]))
            check(cuts == direct, "last-occurrence scan")
            chain = tuple(root for _, root in cuts)
            check(solve_by_subsets(frame, H) == chain, "word equation")
            check(from_graph(frame, H) == chain, "word predecessor sets")
            if len(frame) == 4:
                covering += 1
                shortest.setdefault(chain, length)
    check(count == 21844 and covering == 10224, "word coverage")
    check(Counter(shortest.values()) == {4: 24, 5: 45, 6: 6}, "shortest words")
    print(f"Words of lengths 1 to 7: {count} on their supports, "
          f"{covering} covering abcd")
    return shortest


def graph_checks(shortest):
    tested = rejected = loop_free_four = 0
    for n in range(1, 5):
        frame = "abcd"[:n]
        minima = {}
        for edges in subsets(tuple(product(frame, repeat=2))):
            tested += 1
            if n == 4 and all(u != v for u, v in edges):
                loop_free_four += 1
            H = graph_term(edges)
            check(H == State(Z.left, Z.right, edges), "graph union or sealing")
            roots = solve_by_subsets(frame, H)
            for v, pred in principal_roots(frame, H).items():
                forced = frozenset.intersection(*(s for s in roots if v in s))
                check(pred == forced, "reachability versus implied requirements")
            nested = all(a < b for a, b in zip(roots, roots[1:]))
            try:
                chain = from_graph(frame, H)
            except ValueError as exc:
                a, b = exc.args
                check(not nested and a in roots and b in roots
                      and not a <= b and not b <= a, "invalid rejection")
                rejected += 1
                continue
            check(nested and chain == roots, "principal chain incomplete")
            minima[chain] = min(minima.get(chain, len(edges)), len(edges))
        check(len(minima) == (1, 3, 13, 75)[n-1], "number of chains")
        for chain, m in minima.items():
            word = encode(frame, chain)
            H = word_term(frame, word)
            ties = sum(len(b - a) > 1 for a, b in zip(chain, chain[1:]))
            check(len(word) == n + ties and len(H.edges) == m == len(word)-1,
                  "cycle and bridge minima")
            check(solve_by_subsets(frame, H) == chain, "chain round trip")
            if n == 4:
                check(shortest[chain] == len(word), "word minimum")
    check((tested, rejected, loop_free_four) == (66066, 11268, 4096),
          "graph coverage or rejection count")
    print(f"Directed graphs on 1 to 4 labels including loops: {tested}, "
          f"{rejected} rejected with incomparable roots")
    print(f"Four labels: {loop_free_four} loop-free graphs, 75 chains, "
          "shortest lengths 4, 5, 6 attained by 24, 45, 6 chains")


def lattice_costs(word, projected_determinants):
    """Use local counts supplied by the rank-three table and rank-one rule.

    The word provides stages only. For these fixtures the first acceptable
    index in each block is at most four. The comparisons use integer powers.
    """
    frame = "abcd"
    chain = tuple(s for _, s in scan(word))
    ranks = tuple(map(len, chain))
    widths = tuple(b-a for a, b in zip(ranks, ranks[1:]))
    check(chain == solve_by_subsets(frame, word_term(frame, word)), "cost roots")
    check(len(widths) == len(projected_determinants), "missing metric")
    counts = {(1, 1): (1, 1, 1, 1), (3, 2): (0, 2, 0, 1)}
    previous, r = 0, 1
    indices, multiplicity = [], 1
    for i, (s, D) in enumerate(zip(widths, projected_determinants), 1):
        for q, local in enumerate(counts[s, D], 1):
            if local and previous**s < (q*q*D)**r:
                indices.append(q)
                multiplicity *= local * q**(len(frame) - ranks[i])
                previous, r = q*q*D, s
                break
        else:
            raise AssertionError("fixture index bound exhausted")
    return ranks, tuple(indices), prod(indices), multiplicity


def choice_codes(radices):
    """Solve on a separate frame of path vertices, including isolated ones.

    Digit i selects its path's first d_i vertices. Radix one needs none.
    Compare literal roots to the product of digit ranges in both directions.
    """
    if any(r < 1 for r in radices):
        raise ValueError("A path needs a positive radix")
    paths = [tuple((i, j) for j in range(r-1)) for i, r in enumerate(radices)]
    frame = tuple(v for path in paths for v in path)
    H = graph_term(e for path in paths for e in zip(path, path[1:]))
    codes = {}
    for root in solve_by_subsets(frame, H):
        digits = tuple(sum(v in root for v in path) for path in paths)
        check(root == frozenset((i, j) for i, d in enumerate(digits)
                                for j in range(d)), "prefix orientation")
        # The first digit is the least significant.
        index = 0
        for r, d in reversed(tuple(zip(radices, digits))):
            index = r*index + d
        check(index not in codes, "two different roots with the same code")
        codes[index] = digits
    check(set(codes) == set(range(prod(radices))), "incomplete code interval")
    check(set(codes.values()) == set(product(*(range(r) for r in radices))),
          "missing digit vector")
    return codes


def choice_checks():
    check(choice_codes(()) == {0: ()} and choice_codes((1,)) == {0: (0,)},
          "empty product and one choice")
    check(choice_codes((1, 2, 1)) == {0: (0, 0, 0), 1: (0, 1, 0)},
          "a single isolated vertex")
    # A zero-count family requires a different, inconsistent equation.
    check(all(C(s) - C(s) != C("a") for s in subsets("a")), "no solutions")

    # Four choice labels for the three nontrivial upper residues.
    cubic = {((1, 0, 0, 0), (0, 2, x, y), (0, 0, 3, z), (0, 0, 0, 4))
             for x, y, z in choice_codes((2, 2, 3)).values()}
    check(len(cubic) == 12, "cubic residue choices")

    # First digit chooses one of the two supplied index-two ternary forms.
    # The second chooses the residue in the fourth column.
    def kernel(a, b):
        return ((2, 1, a, b), (0, 1, 0, 0), (0, 0, 1, 0), (0, 0, 0, 2))

    kernels = {kernel(a, b) for a, b in choice_codes((2, 2)).values()}
    ambient = set()
    for a, b, d in choice_codes((2, 2, 4)).values():
        # The last column has two binary residues in rows one and four.
        column = (d % 2, 0, 0, d // 2)
        rows = tuple(row + (x,) for row, x in zip(kernel(a, b), column))
        ambient.add(rows + ((0, 0, 0, 0, 1),))
    fibres = Counter(tuple(row[:4] for row in h[:4]) for h in ambient)
    check(len(kernels) == 4 and fibres == {k: 4 for k in kernels},
          "four distinct lifts of each kernel minimizer")
    for forms, index in ((cubic, 24), (kernels, 4), (ambient, 4)):
        for h in forms:
            check(prod(row[i] for i, row in enumerate(h)) == index, "HNF index")
            check(all(not any(row[:i]) and row[i] > 0 and
                      all(0 <= x < row[i] for x in row[i+1:])
                      for i, row in enumerate(h)), "column HNF residues")
    print("Disjoint paths: 12 cubic, 4 kernel and 16 ambient HNFs")
    return cubic, kernels, ambient


def examples():
    # The same arrows with open ports can change the equation.
    U = C("ab")
    open_term = C("a") * C("b")
    H = Z * open_term * Z
    check(H.edges == open_term.edges and H != open_term, "ports matter")
    check(equation(U, Z, H) == Z and equation(U, Z, open_term) != Z,
          "sealing matters")
    # Sealing alone is insufficient if X is allowed to be non-flat.
    H = word_term("abcd", "abcdb")
    check(equation(C("abcd"), C("ac"), H) != Z and
          equation(C("abcd"), C("a") * C("c"), H) == Z, "flat domain")
    ranks, g, index, number = lattice_costs("abcad", (2, 1))
    check((ranks, g, index, number) == ((0, 3, 4), (2, 2), 4, 4), "tied block")
    ambient = number * index**(5-4)
    check(ambient == 16, "ambient minimum count")
    print(f"abcad: ranks {ranks}, tuple {g}, index {index}, "
          f"{number} kernel and {ambient} ambient minimizers")
    ranks, g, index, number = lattice_costs("abcd", (1, 1, 1, 1))
    check((ranks, g, index, number) == ((0, 1, 2, 3, 4), (1, 2, 3, 4), 24, 12),
          "cubic flag")
    print(f"abcd: ranks {ranks}, tuple {g}, index {index}, {number} minimizers")


if __name__ == "__main__":
    examples()
    choice_checks()
    graph_checks(word_checks())
    print("PASS — finite category equations, word and graph algorithms, flag costs")
