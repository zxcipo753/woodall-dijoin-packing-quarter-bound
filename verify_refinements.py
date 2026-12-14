"""Exact finite checks for the refined charging argument and the ring of blocks.

Run with Python 3.8 or later. The only local dependency is the accompanying
verify_woodall_quarter_bound.py. No external packages or network are needed.
"""

import importlib.util
from collections import Counter, defaultdict
from itertools import product
from pathlib import Path

spec = importlib.util.spec_from_file_location(
    "checks", Path(__file__).with_name("verify_woodall_quarter_bound.py"))
base = importlib.util.module_from_spec(spec)
spec.loader.exec_module(base)


def require(ok, description):
    if not ok:
        raise ValueError(description)


def ring_family(tau, length, blocks):
    """Return labeled arcs and the layers in each block of Proposition 9."""
    d = tau - 2
    b = d % 2
    q = (d + b) // 2
    order = q * (length - 1) + 2
    layers, arcs = [], []
    for i in range(blocks):
        source = i * order
        sink = source + order - 1
        a = [[source] * q]
        for j in range(length - 1):
            a.append([source + 1 + j*q + h for h in range(q)])
        a.append([sink] * q)
        layers.append(a)
        colors = list(range(d))
        for k, (left, right) in enumerate(zip(a, a[1:]), 1):
            # Route the same d labels by pairing at each intermediate vertex.
            arrivals = defaultdict(list)
            for j in range(q):
                targets = [j] if b and j == 0 else [j, j]
                if b and k % 2 == 0:
                    targets[0] = (j+1) % q
                for v in targets:
                    c = colors.pop(0)
                    arcs.append((left[j], right[v], c))
                    arrivals[v].append(c)
            require(not colors, "stage has incorrect width")
            colors = sum([arrivals[j] for j in range(q)], [])
            if b and k % 2 == 0:
                arcs.append((left[0], right[0], None))
        require(sorted(colors) == list(range(d)), "lost path color")
        for c in (d, d+1):
            arcs.append((source, ((i+1) % blocks + 1) * order - 1, c))
    return order, layers, arcs


def ring(tau, length, blocks, exhaustive):
    order, layers, arcs = ring_family(tau, length, blocks)
    n = order * blocks
    edges = [(x, y) for x, y, c in arcs]
    packing = [[j for j, (_, _, label) in enumerate(arcs) if label == c]
               for c in range(tau)]
    base.check_pack(n, edges, tau, packing)
    require(len(base.cut(edges, 1)[0]) == tau, "source star")
    total = 0
    if exhaustive:
        ec, minimum, ideals = base.graph_data(n, edges)
        require(ec == 4 - tau % 2 and minimum == tau, "ring connectivity")
        for _, cut in ideals:
            require(all(set(f).intersection(cut) for f in packing), "missed color")
        total = len(ideals)
    # All roots in the same omitted block give the same list of rows.
    for omitted in range(blocks):
        red, blue = Counter(), Counter()
        for i, a in enumerate(layers):
            if i == omitted:
                continue
            for k in range(1, length + 1):
                left = set(sum(a[:k], []))
                right = set(sum(a[k:], []))
                for e, (x, y) in enumerate(edges):
                    require(y not in left or x in left, "prefix has an entrance")
                    require(x not in right or y in right, "suffix has an exit")
                    if x in left and y not in left:
                        red[e] += 1
                    if x not in right and y in right:
                        blue[e] += 1
        w = [max(red[e], blue[e]) for e in range(len(edges))]
        tree = base.kruskal(n, edges, w)
        budget = sum(w) - sum(w[e] for e in tree)
        require(2*budget == (blocks-1)*(tau*length+tau-4)+4*length,
                "tree complement weight")
    return total


def charge(n, edges, root, tau, rows, stats, reverse_order):
    """Mark individual copies at increasing integer thresholds."""
    base.validate_rows(n, edges, root, rows)
    copies = [(c, u, cut) for c, u, cut, m in rows for _ in range(m)]
    pools = defaultdict(list)
    for i, (c, u, cut) in enumerate(copies):
        for e in cut:
            pools[c, e].append(i)
    w = [max(len(pools[0, e]), len(pools[1, e])) for e in range(len(edges))]
    private = 0
    for key, pool in pools.items():
        extra = w[key[1]] - len(pool)
        pool.extend(range(-private-extra, -private))
        private += extra
        require(len(pool) == w[key[1]], "pool size")
    labels = defaultdict(list)
    graph = [edges, [(y, x) for x, y in edges]]
    life = base.cluster_profile(n, edges, w, root)[0]
    eta = min(v for v in w if v)
    for t in range(1, max(w)+1):
        for Q, (a, b, c) in life.items():
            if not a < t <= b:
                continue
            exits = base.cut(graph[c], Q)[0]
            candidates = [f for f in exits if all(
                i < 0 or all(not (copies[i][1] >> graph[c][g][1] & 1) for g in exits)
                for i in pools[c, f])]
            require(len(exits) == 2 and candidates, "no permitted exit")
            f = candidates[-1 if reverse_order else 0]
            x = graph[c][f][0]
            pool = pools[c, f]
            available = [i for i in pool if not any(
                P >> x & 1 for P, _, _ in labels[i])]
            require(len(pool)-len(available) < t <= len(pool), "forbidden positions")
            i = available[-1 if reverse_order else 0]
            labels[i].append((Q, f, t))
            stats["occurrences"] += 1
    for i, marks in labels.items():
        if not marks:
            continue
        if i < 0:
            require(len(marks) == 1, "private place reused")
            stats["private"] += 1
            continue
        c, u, cut = copies[i]
        a = graph[c]
        base.check_point(a, tau, u, cut, [(Q, f) for Q, f, t in marks])
        if len(marks) <= len(cut)-tau:
            continue
        whole = [(Q, f, t) for Q, f, t in marks if not u & ~Q]
        require(len(whole) == 1, "missing unique whole-shore mark")
        Q, f, t = whole[0]
        rest = u
        for P, _, _ in marks:
            if P != Q:
                rest &= ~P
        out, inc = base.cut(a, rest)
        require(t > eta and rest and rest != Q and not (rest >> root & 1),
                "improper extra unit")
        require(not inc and len(out) == tau, "remainder is not a minimum ideal")
        require(set(out).intersection(base.cut(a, Q)[0]) == {f},
                "exit tails not separated")
        stats["extra"] += 1
    stats["trials"] += 1


def charging_tests():
    stats = Counter()
    for width, reflected, order in product((3, 4, 7), (0, 1), (False, True)):
        e = [(0, 5), (1, 5), (4, 3)] + [(4, 5)]*width
        e += [(j, j+1) for j in range(3) for _ in range(width)]
        edges = [(y, x) for x, y in e] if reflected else e
        tau, _ = base.reserve_graph(6, edges)
        for masses in product((1, 2, 4), repeat=4):
            rows = [(reflected, u, base.cut(e, u)[0], m)
                    for u, m in zip((1, 3, 7, 16), masses)]
            charge(6, edges, 5, tau, rows, stats, order)
    # At the middle vertex only the other color has positive load.
    e = [(0, 1), (1, 2), (1, 2)] + [(0, 2)]*3
    for c, order in product((0, 1), (False, True)):
        graph = e if c else [(y, x) for x, y in e]
        tau, _ = base.reserve_graph(3, graph)
        rows = [(c, u, base.cut(e, u)[1], 2) for u in (4, 6)]
        charge(3, graph, 0, tau, rows, stats, order)
    require(stats["extra"] and stats["private"], "missing test branch")
    print("integer marking", dict(stats))


def path_tests():
    for g, doubled in product((2, 6, 8), (False, True)):
        q, t = 4*g, 4*g+1
        arcs = [(q, t, j) for j in range(7)]
        for i in range(g):
            a = 4*i
            arcs.extend((x, x+1, j) for x in range(a, a+3) for j in range(7))
            arcs.extend([(a, t, 7), (a if doubled else a+1, t, 7), (q, a+3, 7)])
        edges = [(x, y) for x, y, _ in arcs]
        base.check_pack(t+1, edges, 8, [
            [j for j, (_, _, c) in enumerate(arcs) if c == i] for i in range(8)])
        for i in range(g):
            Q = 15 << (4*i)
            exits, enters = base.cut(edges, Q)
            require((len(exits), len(enters)) == (2, 1), "path boundary")
            require(len({edges[j][0] for j in exits}) == 2 - doubled, "tail count")
            require(len(base.cut(edges, 1 << (4*i+3))[1]) == 8, "sink degree")
    print("path variants", 6)


def main():
    charging_tests()
    path_tests()
    cases = [(t, 3, 2) for t in range(4, 9)] + [(4, 3, 3), (5, 3, 3), (4, 3, 4)]
    counts = [ring(*case, True) for case in cases]
    require(counts == [21, 77, 117, 396, 837, 108, 700, 525], "ideal counts")
    print("rings with exhaustive cut tests", len(cases), counts)
    for t in range(4, 14):
        ring(t, 7, 4, False)
    print("larger rings with packing and tree tests", 10)
    print("PASS")


if __name__ == "__main__":
    main()
