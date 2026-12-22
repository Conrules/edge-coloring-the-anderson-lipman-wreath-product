"""Finite checks for the edge-colouring construction. Python >= 3.10.

This program enumerates its own equitable partitions, checks the odd-set
inequalities by counting edges and uses a small exact search for the
specific colourings in three families of examples. No graph packages.
Run with assertions enabled. All vertices and block labels are zero-based.
"""
from collections import Counter
from itertools import combinations, product
from pathlib import Path
import json


def partitions(n):
    if n == 0:
        yield ()
        return
    for p in partitions(n - 1):
        for i, b in enumerate(p):
            yield p[:i] + (b + (n - 1,),) + p[i + 1:]
        yield p + ((n - 1,),)


def equitable(part, adj):
    for b in part:
        for c in part:
            if len({len(adj[i].intersection(c)) for i in b}) != 1:
                return False
    return True


def adjacency(n, edges):
    adj = [set() for _ in range(n)]
    for x, y in edges:
        assert 0 <= x < y < n and y not in adj[x]
        adj[x].add(y)
        adj[y].add(x)
    return adj


def components(adj, part):
    aug = [a.copy() for a in adj]
    for b in part:
        for v in b:
            aug[v].update(b)
    unseen = set(range(len(adj)))
    while unseen:
        q = {min(unseen)}
        comp = set()
        while q:
            v = q.pop()
            comp.add(v)
            q.update(aug[v] - comp)
        unseen -= comp
        yield tuple(sorted(comp))


def shifts(s, h):
    assert 0 <= h <= s - 1 and h % 2 == 0
    k = s - 1 - h
    r = k // 2
    out = [j for j in range(1, s)
           if r < min(j, s - j) and 2 * j != s]
    assert len(out) == h and set(out) == {s - j for j in out}
    return out


def cut_test():
    count = 0
    for s in range(2, 17):
        for h in range(0, s, 2):
            missing = shifts(s, h)
            edges = [(x, y) for x, y in combinations(range(s), 2)
                     if y - x not in missing]
            assert 2 * len(edges) == s * (s - 1 - h)
            for mask in range(1, (1 << s) - 1, 2):
                crossing = sum(((mask >> x) ^ (mask >> y)) & 1 for x, y in edges)
                assert crossing >= (s - 1 - h) - 1
                count += 1
    return count


def prepare(n, edges, part, t, stats, adj=None):
    if adj is None:
        adj = adjacency(n, edges)
        assert equitable(part, adj)
    assert t >= 1 and sorted(v for b in part for v in b) == list(range(n))
    block = {v: b for b in part for v in b}
    total = [len(adj[v]) + t * len(block[v]) for v in range(n)]
    D = max(total)
    specs = []
    for U in components(adj, part):
        blocks = [b for b in part if b[0] in U]
        h = 0
        if len(U) % 2 == 1 and all(total[v] == D for v in U):
            h = max(D - t * len(U), 0)
        assert h % 2 == 0 and h <= min(map(len, blocks)) - 1
        M = [(x, y, 0) for x, y in edges if x in U]
        N = M.copy()
        for b in blocks:
            s = len(b)
            rem = set(shifts(s, h))
            for i, j in combinations(range(s), 2):
                for a in range(1, t + 1):
                    e = (b[i], b[j], a)
                    M.append(e)
                    if a != 1 or j - i not in rem:
                        N.append(e)
        assert len(M) - len(N) == len(U) * h // 2
        deg = Counter(v for x, y, a in N for v in (x, y))
        assert all(deg[v] == total[v] - t - h for v in U)
        old_bad = []
        for z in range(3, len(U) + 1, 2):
            for A in combinations(U, z):
                S = set(A)
                old = sum(x in S and y in S for x, y, _ in M)
                if 2 * old > D * (z - 1):
                    old_bad.append(A)
                new = sum(x in S and y in S for x, y, _ in N)
                assert 2 * new <= (D - h) * (z - 1)
                stats['odd_sets'] += 1
        assert old_bad == ([U] if h else [])
        stats['components'] += 1
        stats['reserve_components'] += int(h > 0)
        specs.append((U, blocks, h, N))
    return D, specs


def all_small():
    stats = Counter()
    for n in range(1, 6):
        pairs = list(combinations(range(n), 2))
        parts = list(partitions(n))
        for mask in range(1 << len(pairs)):
            edges = [e for i, e in enumerate(pairs) if mask & (1 << i)]
            adj = adjacency(n, edges)
            stats['labelled_graphs'] += 1
            for part in parts:
                stats['partitions_tested'] += 1
                if equitable(part, adj):
                    stats['equitable_pairs'] += 1
                    for t in (1, 2, 3):
                        prepare(n, edges, part, t, stats, adj)
                        stats['instances'] += 1
    return dict(stats)


def exact_colouring(U, N, palette):
    """Find an edge colouring with a branching search on the small N."""
    available = {x: (1 << palette) - 1 for x in U}
    m = len(N)
    order = list(range(m))
    colours = [None] * m
    calls = 0

    def solve(pos, used):
        nonlocal calls
        calls += 1
        if pos == m:
            return True
        best = palette + 1
        for i in range(pos, m):
            x, y, _ = N[order[i]]
            mask = available[x] & available[y]
            if not mask:
                return False
            if mask.bit_count() < best:
                best, ix, choices = mask.bit_count(), i, mask
        order[pos], order[ix] = order[ix], order[pos]
        k = order[pos]
        x, y, _ = N[k]
        # All unused colours are equivalent. Try just the first one.
        choices &= (1 << (used + 1)) - 1
        while choices:
            a = choices & -choices
            choices ^= a
            available[x] ^= a
            available[y] ^= a
            colours[k] = a.bit_length()
            if solve(pos + 1, max(used, colours[k])):
                return True
            available[x] ^= a
            available[y] ^= a
        order[pos], order[ix] = order[ix], order[pos]
        return False

    assert solve(0, 0)
    result = {e: c for e, c in zip(N, colours)}
    assert len(result) == len(N)
    for v in U:
        used = [result[e] for e in N if v in e[:2]]
        assert len(used) == len(set(used))
        assert all(1 <= a <= palette for a in used)
    return result, calls


def lift(g_order, outer, n, edges, part, save=False):
    t = max(Counter(i for g, h, _ in outer for i in (g, h)).values())
    assert all(1 <= label <= t for g, h, label in outer)
    for v in range(g_order):
        labels = [a for g, h, a in outer if v in (g, h)]
        assert len(labels) == len(set(labels))
    stats = Counter()
    D, specs = prepare(n, edges, part, t, stats)
    colours, sources = {}, Counter()
    certificates = []
    def paint(g, x, gp, y, colour, source):
        e = tuple(sorted((g * n + x, gp * n + y)))
        assert e not in colours
        colours[e] = colour
        sources[source] += 1

    for U, blocks, h, N in specs:
        palette = D - h
        sol, calls = exact_colouring(U, N, palette)
        stats['search_nodes'] += calls
        certificates.append({'component': U, 'reserved': h, 'auxiliary':
                             [[x, y, a, sol[x, y, a]] for x, y, a in N]})
        free = {v: set(range(1, palette + 1)) for v in U}
        for (x, y, a), c in sol.items():
            free[x].remove(c)
            free[y].remove(c)
            if a == 0:
                for g in range(g_order):
                    paint(g, x, g, y, c, 'original')
            else:
                for g, gp, j in outer:
                    if j == a:
                        paint(g, x, gp, y, c, 'paired')
                        paint(g, y, gp, x, c, 'paired')
        for g, gp, j in outer:
            for v in U:
                paint(g, v, gp, v, sorted(free[v])[j - 1], 'diagonal')
            if j == 1:
                for b in blocks:
                    for c, shift in enumerate(shifts(len(b), h), palette + 1):
                        for i, x in enumerate(b):
                            paint(g, x, gp, b[(i + shift) % len(b)], c, 'reserved')
    # Independent adjacency check on every pair of product vertices.
    E = set(edges)
    F = {tuple(sorted((g, gp))) for g, gp, j in outer}
    used = [set() for _ in range(n * g_order)]
    for x, y in combinations(range(n * g_order), 2):
        a, b = divmod(x, n)
        c, d = divmod(y, n)
        yes = ((a == c and (b, d) in E) or
               ((a, c) in F and any(b in B and d in B for B in part)))
        assert yes == ((x, y) in colours)
        if yes:
            colour = colours[x, y]
            assert 1 <= colour <= D
            for v in (x, y):
                assert colour not in used[v]
                used[v].add(colour)
    assert max(map(len, used)) == D
    if save:
        export = {'order_G': g_order, 'G_labelled': outer, 'order_H': n,
                  'H': edges, 'blocks': part, 'D': D, 'auxiliary': certificates,
                  'product_edges': [[x, y, c] for (x, y), c in sorted(colours.items())]}
        Path(__file__).with_name('example14.json').write_text(
            json.dumps(export, indent=1) + '\n', encoding='utf-8')
    print('order', g_order*n, 'edges', len(colours), 'D', D,
          'h', [e['reserved'] for e in certificates], dict(sources), dict(stats))


def main():
    print('nontrivial cuts up to complement', cut_test())
    print('all labelled simple graphs through order 5', all_small())
    # K3 joined with C4. The first clique has degree 6, the cycle degree 5.
    e7 = [e for e in combinations(range(7), 2) if e not in [(3, 5), (4, 6)]]
    part = ((0, 1, 2), (3, 4, 5, 6))
    lift(2, [(0, 1, 1)], 7, e7, part, save=True)
    # The same input next to a singleton. The palettes are componentwise.
    lift(3, [(1, 0, 1)], 8, e7, part + ((7,),))
    # H is a star. The outer graph is a path with an isolated vertex.
    lift(5, [(0, 1, 1), (1, 2, 2), (3, 2, 1)],
         5, [(0, i) for i in range(1, 5)], ((0,), (1, 2, 3, 4)))
    # A three-edge-colouring of K4 and H = C3 give h=2 with t=3.
    outer = [(0, 1, 1), (2, 3, 1), (0, 2, 2), (1, 3, 2),
             (0, 3, 3), (1, 2, 3)]
    lift(4, outer, 3, list(combinations(range(3), 2)), ((0, 1, 2),))
    # Equitable partition which is not an orbit partition.
    lift(2, [(0, 1, 1)], 7,
         [(0, 1), (0, 2), (1, 2), (3, 4), (4, 5), (5, 6), (3, 6)],
         (tuple(range(7)),))


if __name__ == '__main__':
    main()
