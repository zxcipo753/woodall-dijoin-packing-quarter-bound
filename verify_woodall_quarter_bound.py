"""Integer checks for the quarter bound and the prescribed-repeat example."""

from itertools import combinations, combinations_with_replacement, product, permutations


def size(bits):
    return bin(bits).count("1")


def total(values, indices):
    return sum(values[i] for i in indices)


def check_graph(n, edges):
    if n < 2:
        raise RuntimeError("the test graph needs two vertices")
    for x, y in edges:
        if min(x, y) < 0 or max(x, y) >= n:
            raise RuntimeError("endpoint outside the graph")
        if x == y:
            raise RuntimeError("discard loops before the test")


def cut(edges, shore):
    out = []
    inc = []
    for j, (x, y) in enumerate(edges):
        if (shore >> x ^ shore >> y) & 1:
            (out if shore >> x & 1 else inc).append(j)
    return tuple(out), tuple(inc)


def connected(edges, mask):
    part = mask & -mask
    while True:
        old = part
        for x, y in edges:
            pair = (1 << x) | (1 << y)
            if pair & part:
                part |= pair & mask
        if part == old:
            return part == mask


def graph_data(n, edges):
    check_graph(n, edges)
    full = (1 << n) - 1
    if not connected(edges, full):
        raise RuntimeError("weak connectivity is required")
    ideals = []
    ec = len(edges)
    for mask in range(1, full):
        out, inc = cut(edges, mask)
        ec = min(ec, len(out) + len(inc))
        if not inc:
            ideals.append((mask, out))
    if not ideals:
        raise RuntimeError("no nonempty dicut")
    return ec, min(len(row) for _, row in ideals), ideals


def reserve_graph(n, edges):
    ec, tau, ideals = graph_data(n, edges)
    if ec < 3:
        raise RuntimeError("a small undirected cut remains")
    if tau < 4:
        raise RuntimeError("a directed cut has fewer than four edges")
    return tau, ideals


def row_list(n, edges, root, ideals):
    rows = []
    for mask, row in ideals:
        blue = mask >> root & 1
        shore = mask ^ (((1 << n) - 1) if blue else 0)
        if connected(edges, shore):
            rows.append((blue, shore, row))
    return rows


def laminar(i, j):
    return i & j in (0, i, j)


def validate_rows(n, edges, root, rows):
    if root < 0 or root >= n:
        raise RuntimeError("root outside the graph")
    if not rows:
        raise RuntimeError("empty mass support")
    seen = ([], [])
    for color, shore, row, mass in rows:
        if color not in (0, 1):
            raise RuntimeError("unknown rooted family")
        if not 0 < shore < (1 << n) - 1:
            raise RuntimeError("row is not a shore")
        if shore >> root & 1:
            raise RuntimeError("row contains the root")
        if type(mass) is not int or mass <= 0:
            raise RuntimeError("row mass must be positive integral")
        out, inc = cut(edges, shore)
        if color == 0 and inc:
            raise RuntimeError("red row is not an ideal")
        if color == 1 and out:
            raise RuntimeError("blue row is not a filter")
        if tuple(row) != (inc if color else out):
            raise RuntimeError("wrong boundary in the row")
        if not connected(edges, shore):
            raise RuntimeError("positive shore is disconnected")
        if shore in seen[color]:
            raise RuntimeError("combine repeated row masses")
        if any(not laminar(shore, u) for u in seen[color]):
            raise RuntimeError("crossing positive rows of one color")
        seen[color].append(shore)


def tree_check(n, edges, tree):
    if len(tree) != n - 1:
        raise RuntimeError("tree size mismatch")
    if len(set(tree)) != len(tree):
        raise RuntimeError("tree repeats an edge")
    if any(j < 0 or j >= len(edges) for j in tree):
        raise RuntimeError("tree edge index outside the graph")
    if not connected([edges[j] for j in tree], (1 << n) - 1):
        raise RuntimeError("tree misses a component")


def kruskal(n, edges, weights):
    names = list(range(n))
    tree = []
    for j in sorted(range(len(edges)), key=weights.__getitem__):
        x, y = edges[j]
        u, v = names[x], names[y]
        if u != v:
            names = [u if a == v else a for a in names]
            tree.append(j)
    tree_check(n, edges, tree)
    return tree


def qualifying(edges, mask, blue, root):
    if size(mask) < 2:
        return False
    # Largest predecessor-closed part of the block avoiding the root.
    a = mask & ~(1 << root)
    while a:
        old = a
        for x, y in edges:
            if blue:
                x, y = y, x
            if not a >> x & 1:
                a &= ~(1 << y)
        if old == a:
            return True
    return False


def cluster_profile(n, edges, weights, root=0):
    # This implementation merges vertex masks separately from Kruskal's run.
    lifetime = {}
    low = 0
    integral = 0
    cubic = excess = eligible = most = 0
    blocks = [1 << i for i in range(n)]
    for level in sorted(set(weights)):
        if level:
            active = sum(a >= level for a in weights)
            count = len(blocks)
            integral += (level - low) * (active - count + 1)
            three = live = 0
            if count > 1:
                for mask in blocks:
                    out, inc = cut(edges, mask)
                    if len(out) + len(inc) < 3:
                        raise RuntimeError("small component boundary")
                    if len(out) + len(inc) != 3:
                        continue
                    if not out or not inc:
                        raise RuntimeError("directed cubic component")
                    if not connected(edges, mask):
                        raise RuntimeError("disconnected threshold component")
                    three += 1
                    if low and qualifying(edges, mask, len(inc) == 2, root):
                        live += 1
                    birth = lifetime[mask][0] if mask in lifetime else low
                    lifetime[mask] = (birth, level, int(len(inc) == 2))
            if 2 * active - 4 * count + 4 < 2 - three:
                raise RuntimeError("failed endpoint estimate")
            cubic += (level - low) * three
            eligible += (level - low) * live
            most = max(most, live)
            excess += (level - low) * (2 * active - 4 * count + 4 + three)
        for j, (x, y) in enumerate(edges):
            if weights[j] == level:
                both = (1 << x) | (1 << y)
                merged = 0
                rest = []
                for b in blocks:
                    if b & both:
                        merged |= b
                    else:
                        rest.append(b)
                blocks = rest + [merged]
        low = level
    if sum(b - a for a, b, _ in lifetime.values()) != cubic:
        raise RuntimeError("inconsistent component lifetimes")
    return lifetime, integral, cubic, excess, eligible, most


def check_point(edges, tau, shore, row, marks):
    tails = []
    for block, f in marks:
        if f not in row:
            raise RuntimeError("mark outside row")
        if not block >> edges[f][0] & 1 or block >> edges[f][1] & 1:
            raise RuntimeError("mark not an exit")
        if edges[f][0] in tails:
            raise RuntimeError("marked tail used twice")
        tails.append(edges[f][0])
        out, inc = cut(edges, block)
        if len(out) != 2 or len(inc) != 1:
            raise RuntimeError("wrong directed type of mark")
        if any(shore >> edges[e][1] & 1 for e in out):
            raise RuntimeError("an exit head is in the ideal")
        if sum(block >> edges[e][0] & 1 for e in row) < 2:
            raise RuntimeError("mark lacks second edge")
    inner = [q for q, _ in marks if shore & ~q]
    if len(marks) - len(inner) > 1:
        raise RuntimeError("multiple exhausted marks")
    top = [q for q in inner if not any(q != u and q & u == q for u in inner)]
    rem = shore
    total_paid = 0
    for q in top:
        rem &= ~q
        paid = sum(q >> edges[e][0] & 1 for e in row)
        total_paid += paid
        if sum(z & q == z for z, _ in marks) >= paid:
            raise RuntimeError("no free edge under a maximal mark")
    if not rem or cut(edges, rem)[1]:
        raise RuntimeError("removal did not leave an ideal")
    rem_out = len(cut(edges, rem)[0])
    if rem_out < tau:
        raise RuntimeError("smaller dicut found by removal")
    if rem_out > len(row) - total_paid + len(top):
        raise RuntimeError("removal exceeded boundary upper bound")
    if len(marks) > 1 + len(row) - tau:
        raise RuntimeError("too many marks at one point")
    return (len(marks) - len(inner), len(inner) - len(top))


def charge(edges, tau, rows, weights, life, color, load):
    arcs = tuple((y, x) for x, y in edges) if color else edges
    points = [(u, r, []) for col, u, r, m in rows if col == color for _ in range(m)]
    deficit = [0] * len(edges)
    blocked = switches = 0
    for q in sorted(life, key=lambda b: (size(b), b)):
        a, b, typ = life[q]
        if typ != color:
            continue
        exits, enters = cut(arcs, q)
        if len(exits) != 2 or len(enters) != 1:
            raise RuntimeError("wrong cluster after reversal")
        f, g = exits
        if any(f in r and u >> arcs[g][1] & 1 for u, r, _ in points):
            f, g = g, f
            switches += 1
        pool = []
        for u, r, labels in points:
            if f in r:
                if u >> arcs[g][1] & 1:
                    raise RuntimeError("laminar head rule failed")
                if not any(old >> arcs[f][0] & 1 for old, _ in labels):
                    pool.append(labels)
        if min(weights[e] for e in exits + enters) < b:
            raise RuntimeError("lifetime exceeds boundary weight")
        skip = load[f] - len(pool)
        if skip < 0 or skip > a:
            raise RuntimeError("forbidden length exceeds birth")
        blocked += skip
        need = max(0, min(b, load[f]) - a)
        if len(pool) < need:
            raise RuntimeError("insufficient marking pool")
        for labels in pool[:need]:
            labels.append((q, f))
        deficit[f] += b - a - need
    if any(z > w - t for z, w, t in zip(deficit, weights, load)):
        raise RuntimeError("unpaid lifetime exceeds load deficit")
    marked = exhausted = nested = 0
    for u, r, labels in points:
        if labels:
            k, j = check_point(arcs, tau, u, r, labels)
            exhausted += k
            nested += j
            marked += len(labels)
    return marked, sum(deficit), exhausted, nested, blocked, switches


def add_counts(stats, row):
    for i, value in enumerate(row):
        stats[i] += value


def test_masses(n, edges, root, tau, rows, stats):
    validate_rows(n, edges, root, rows)
    loads = [[0] * len(edges) for _ in range(2)]
    mass = 0
    for color, _, row, count in rows:
        mass += count
        for j in row:
            loads[color][j] += count
    w = tuple(map(max, *loads))
    life, integral, h, excess, eligible, most = cluster_profile(n, edges, w, root)
    cost = sum(w) - total(w, kruskal(n, edges, w))
    if cost != integral:
        raise RuntimeError("Kruskal disagrees with thresholds")
    if 4 * cost < 2 * sum(w) - h + 2 * max(w):
        raise RuntimeError("integrated tree estimate")
    tally = [0] * 6
    for col in range(2):
        add_counts(tally, charge(edges, tau, rows, w, life, col, loads[col]))
    if tally[0] + tally[1] != h:
        raise RuntimeError("lost lifetime")
    if h > 2 * sum(w) - (tau - 1) * mass:
        raise RuntimeError("combined charging inequality")
    if 4 * cost < (tau - 1) * mass + 2 * max(w):
        raise RuntimeError("quarter inequality")
    if tally[2] > eligible:
        raise RuntimeError("exhaustion exceeds eligible time")
    if 4*cost < tau*mass - tally[2] + excess:
        raise RuntimeError("refined marginal inequality")
    eta = min(a for a in w if a)
    if most <= 4 and 4*cost < tau*mass + 2*eta:
        raise RuntimeError("strict four-shore margin")
    add_counts(stats, [1, h] + tally)
    return most


def small_graphs(n, cap):
    pairs = list(combinations(range(n), 2))
    for mult in product(range(cap + 1), repeat=len(pairs)):
        if sum(mult[:n-1]) < 4 or sum(
                mult[i] for i, (_, y) in enumerate(pairs) if y == n - 1) < 4:
            continue
        degree = [0] * n
        for (x, y), k in zip(pairs, mult):
            degree[x] += k
            degree[y] += k
        if min(degree) < 3:
            continue
        edges = tuple(e for e, k in zip(pairs, mult) for _ in range(k))
        full = (1 << n) - 1
        ideals = []
        for mask in range(1, full):
            out, inc = cut(edges, mask)
            if len(out) + len(inc) < 3 or (not inc and len(out) < 4):
                break
            if not inc:
                ideals.append((mask, out))
        else:
            yield edges, min(len(r) for _, r in ideals), ideals


def census():
    for n, cap, expected in ((3, 4, 46), (4, 2, 85), (5, 1, 4), (6, 1, 394)):
        graphs = 0
        stats = [0] * 8
        for edges, tau, ideals in small_graphs(n, cap):
            graphs += 1
            for root in range(n):
                rows = row_list(n, edges, root, ideals)
                for i, left in enumerate(rows):
                    test_masses(n, edges, root, tau, (left + (1,),), stats)
                    for right in rows[i+1:]:
                        if left[0] == right[0] and not laminar(left[1], right[1]):
                            continue
                        test_masses(n, edges, root, tau, (left + (1,), right + (3,)), stats)
        if graphs != expected:
            raise RuntimeError("graph census changed")
        print("topological", n, cap, graphs, stats)


def stress():
    stats = [0] * 8
    # Replacing a cubic vertex by a triangle gives nested three-edge blocks.
    small = ((0, 1), (1, 3), (1, 2), (2, 4), (2, 3), (3, 4))
    deep = ((0, 1), (1, 5), (1, 2), (2, 4), (2, 3),
            (3, 6), (3, 4), (4, 5), (5, 6))
    fork = ((0, 1), (1, 2), (1, 3), (2, 6), (2, 4), (3, 5),
            (3, 4), (4, 5), (5, 6))
    side = ((0, 1), (1, 6), (1, 4), (1, 2), (2, 3), (2, 4),
            (3, 4), (3, 5), (4, 5), (5, 6))
    for skeleton in (small, deep, fork, side):
        n = max(y for _, y in skeleton) + 1
        for d in (3, 8, 10):
            edges = skeleton + ((0, n-1),) * d
            tau, ideals = reserve_graph(n, edges)
            if tau != d+1:
                raise RuntimeError("wrong stress minimum")
            for root in range(n):
                chain = [u for u in row_list(n, edges, root, ideals)
                         if u[1] in ((1 << size(u[1])) - 1,
                                     (1 << n) - (1 << (n-size(u[1]))))]
                if len(chain) != n-1:
                    raise RuntimeError("missing prefix or suffix")
                for k in range(48):
                    rows = tuple(row + (1 + ((k+1)*(j+3)**2 + k*k*j + j) % 11,)
                                 for j, row in enumerate(chain))
                    test_masses(n, edges, root, tau, rows if k % 2 else rows[::-1], stats)
    edges = side + ((0, 6),)*8
    tau, ideals = reserve_graph(7, edges)
    for i in range(1, 9):
        rows = tuple((0, u, cut(edges, u)[0], m)
                     for u, m in zip((7, 1, 3, 15, 31, 63), (i, 30, i, 1, 1, 30)))
        test_masses(7, edges, 6, tau, rows, stats)
    for width in (4, 9, 11):
        edges = ((0, 5), (1, 5), (4, 3)) + ((4, 5),)*width
        edges += tuple((j, j+1) for j in range(3) for _ in range(width))
        tau, ideals = reserve_graph(6, edges)
        for rev in (0, 1):
            graph = tuple((y, x) for x, y in edges) if rev else edges
            for loads in product((1, 2, 4), repeat=4):
                rows = tuple((rev, u, cut(edges, u)[0], m)
                             for u, m in zip((1, 3, 7, 16), loads))
                test_masses(6, graph, 5, tau, rows, stats)
    print("nested and exhausted", stats)
    if not all(stats):
        raise RuntimeError("stress tests did not exercise a payment case")


def boundary(n, edges, x):
    ans = [0] * n
    for (u, v), k in zip(edges, x):
        ans[u] += k
        ans[v] -= k
    return tuple(ans)


def marginal(n, edges, trees):
    if not trees:
        raise RuntimeError("tree distribution is empty")
    p = [0] * len(edges)
    for tree in trees:
        tree_check(n, edges, tree)
        for j in tree:
            p[j] += 1
    return tuple(p)


def bounds(q, p, a, b):
    if q <= 0:
        raise RuntimeError("nonpositive scale")
    if len(a) != len(p) or len(b) != len(p):
        raise RuntimeError("reserve dimension mismatch")
    if any(z < 0 or z > q for z in p):
        raise RuntimeError("tree marginal out of range")
    if any(z < 0 for z in a):
        raise RuntimeError("negative red reserve")
    if any(z < 0 for z in b):
        raise RuntimeError("negative blue reserve")
    if any(r + s + z != q for r, s, z in zip(a, b, p)):
        raise RuntimeError("tree and reserves do not sum to one")


def box_check(n, edges, q, a, b, x):
    if len(x) != len(edges):
        raise RuntimeError("fractional vector length")
    if any(v < r for v, r in zip(x, a)):
        raise RuntimeError("red reserve breached")
    if any(v > q - s for v, s in zip(x, b)):
        raise RuntimeError("blue reserve breached")
    if any(z % q for z in boundary(n, edges, x)):
        raise RuntimeError("fractional divergence")


def integer_boundary_point(n, edges, q, p, a, b):
    bounds(q, p, a, b)
    tree = kruskal(n, edges, [-z for z in p])
    chords = [i for i in range(len(edges)) if i not in tree]
    order = []
    while tree:
        deg = [0] * n
        for j in tree:
            u, v = edges[j]
            deg[u] += 1
            deg[v] += 1
        u = deg.index(1)
        j = next(i for i in tree if u in edges[i])
        order.append((u, j))
        tree.remove(j)
    for shifts in product(*(range(p[i] + 1) for i in chords)):
        x = list(a)
        for i, v in zip(chords, shifts):
            x[i] += v
        net = list(boundary(n, edges, x))
        for leaf, j in order:
            u, v = edges[j]
            z = (-net[leaf] if leaf == u else net[leaf]) % q
            if z > p[j]:
                break
            x[j] += z
            net[u] += z
            net[v] -= z
        else:
            box_check(n, edges, q, a, b, x)
            return x
    raise RuntimeError("no integer-boundary box point")


def round_check(n, edges, q, x, y):
    if len(y) != len(edges):
        raise RuntimeError("rounded vector length")
    if any(v not in (0, 1) for v in y):
        raise RuntimeError("nonbinary rounding")
    if boundary(n, edges, x) != boundary(n, edges, [q*z for z in y]):
        raise RuntimeError("divergence lost in rounding")


def round_cycles(n, edges, q, x):
    z = list(x)
    moves = 0
    while any(v % q for v in z):
        adj = [[] for _ in range(n)]
        for j, (u, v) in enumerate(edges):
            if z[j] % q:
                adj[u].append((v, j, 1))
                adj[v].append((u, j, -1))
        start = next(i for i, a in enumerate(adj) if a)
        path = []
        first = {}
        prev = -1
        while start not in first:
            first[start] = len(path)
            ways = [item for item in adj[start] if item[1] != prev]
            if not ways:
                raise RuntimeError("leaf in fractional support")
            start, prev, sign = ways[0]
            path.append((prev, sign))
        cycle = path[first[start]:]
        d = min(q - z[j] if s == 1 else z[j] for j, s in cycle)
        for j, sign in cycle:
            z[j] += d * sign
        moves += 1
    y = tuple(v // q for v in z)
    round_check(n, edges, q, x, y)
    return y, moves


def box_tests():
    count = moves = different = 0
    for n, edges in ((4, tuple(combinations(range(4), 2))),
                     (3, ((0, 1), (1, 0), (2, 1), (2, 0), (0, 2)))):
        spans = [indices for indices in combinations(range(len(edges)), n-1)
                 if connected([edges[j] for j in indices], (1 << n)-1)]
        for q in (2, 3):
            for trees in combinations_with_replacement(spans, q):
                p = marginal(n, edges, trees)
                for trial in range(3):
                    a = tuple((trial + j*j + 2*j) % (q-v+1) for j, v in enumerate(p))
                    b = tuple(q-r-z for r, z in zip(a, p))
                    x = integer_boundary_point(n, edges, q, p, a, b)
                    y, num = round_cycles(n, edges, q, x)
                    moves += num
                    different += int(num > 0)
                    count += 1
                    for mask in range(1, (1 << n)-1):
                        pos, neg = cut(edges, mask)
                        if total(x, pos) - total(x, neg) != q*(total(y, pos)-total(y, neg)):
                            raise RuntimeError("rounding changed a signed cut")
    print("tree boxes, nonintegral points, cycle moves", count, different, moves)


def hits(n, edges, selected):
    for reverse in (False, True):
        adj = [[] for _ in range(n)]
        for j, (x, y) in enumerate(edges):
            if reverse:
                x, y = y, x
            adj[x].append(y)
            if j in selected:
                adj[y].append(x)
        seen = {0}
        stack = [0]
        while stack:
            for y in adj[stack.pop()]:
                if y not in seen:
                    seen.add(y)
                    stack.append(y)
        if len(seen) < n:
            return False
    return True


def check_pack(n, edges, k, pack):
    if len(pack) != k:
        raise RuntimeError("wrong number of dijoins")
    used = set()
    for color in pack:
        if len(set(color)) != len(color):
            raise RuntimeError("duplicate arc within a dijoin")
        if any(j < 0 or j >= len(edges) for j in color):
            raise RuntimeError("unknown arc in a dijoin")
        if used.intersection(color):
            raise RuntimeError("arc in two dijoins")
        if not hits(n, edges, set(color)):
            raise RuntimeError("missed dicut by reachability")
        used.update(color)


def requested(ideals, root, k, y):
    for mask, row in ideals:
        if mask >> root & 1:
            if len(row) - total(y, row) < k:
                raise RuntimeError("too few requested blue arcs")
        elif total(y, row) < k:
            raise RuntimeError("too few requested red arcs")


def check_trees(n, root, aug, k, trees):
    if len(trees) != k:
        raise RuntimeError("branching count mismatch")
    used = set()
    for tree in trees:
        if len(tree) != n-1:
            raise RuntimeError("branching size mismatch")
        reached = {root}
        for j in tree:
            if j in used:
                raise RuntimeError("auxiliary copy reused")
            if not 0 <= j < len(aug):
                raise RuntimeError("unknown auxiliary copy")
            x, y, _ = aug[j]
            if x not in reached:
                raise RuntimeError("branching tail not reached")
            if y in reached:
                raise RuntimeError("branching head already reached")
            used.add(j)
            reached.add(y)


def branchings(n, edges, root, k, y, blue):
    aug = []
    for j, (u, v) in enumerate(edges):
        if blue:
            u, v = v, u
        aug.extend([(u, v, -1)] * k)
        if y[j] != blue:
            aug.append((v, u, j))
    copies = [(1 << u, 1 << v) for u, v, _ in aug]
    used = set()
    trees = [[] for _ in range(k)]
    full = (1 << n) - 1
    reach = [1 << root] * k
    entering = [set(j for j, (a, b) in enumerate(copies) if b & mask and not a & mask)
                for mask in range(full+1)]
    for i in range(k):
        while reach[i] != full:
            tight = []
            for mask in range(1, full+1):
                slack = len(entering[mask] - used) - sum(not mask & r for r in reach)
                if slack < 0:
                    raise RuntimeError("negative extension slack")
                if slack == 0 and reach[i] & mask and mask & ~reach[i]:
                    tight.append(mask)
            block = min(tight, key=size)
            options = [j for j, (a, b) in enumerate(copies)
                       if j not in used and a & block & reach[i] and b & block & ~reach[i]]
            if not options:
                raise RuntimeError("missing extension arc")
            j = options[0]
            trees[i].append(j)
            used.add(j)
            reach[i] |= copies[j][1]
    check_trees(n, root, aug, k, trees)
    return [tuple(aug[j][2] for j in tree if aug[j][2] >= 0) for tree in trees]


def paired(n, edges, root, k, y, ideals):
    requested(ideals, root, k, y)
    red = branchings(n, edges, root, k, y, 0)
    blue = branchings(n, edges, root, k, y, 1)
    pack = [a+b for a, b in zip(red, blue)]
    check_pack(n, edges, k, pack)
    if any(not set(row).intersection(j) for j in pack for _, row in ideals):
        raise RuntimeError("pairing missed an explicit cut")
    return tuple(map(len, pack))


def strip(p, length):
    t = 1+p*(length-1)
    root = t+1
    edges = []
    for j in range(p):
        edges.extend([(0, 1+j)] * 2)
    for i in range(length-2):
        a = 1+p*i
        for j in range(p):
            edges.extend(((a+j, a+p+j), (a+j, a+p+(j+1) % p)))
    for j in range(p):
        edges.extend([(t-p+j, t)]*2)
    edges.extend(((0, root), (root, t), (root, t)))
    return t+2, tuple(edges)


def strip_tests():
    for p in (4, 6):
        n, edges = strip(p, 2)
        root = n-1
        tau, ideals = reserve_graph(n, edges)
        k = (tau+3)//4
        if tau != 2*p+1:
            raise RuntimeError("incorrect layered minimum")
        # One fixed tree, leaving >= p layered edges and both colors at root cuts
        # after averaging the two placements of the root attachment.
        base = tuple(2*i for i in range(p)) + (2*p,)
        m = len(edges)
        trees = [base + (m-3,), base + (m-2,)]*2
        marg = marginal(n, edges, trees)
        a = tuple((4-z)//2 for z in marg)
        b = a
        for mask, row in ideals:
            reserve = total(b if mask >> root & 1 else a, row)
            if reserve <= tau-1:
                raise RuntimeError("strict tree margin failed")
        x = [2]*m
        # The degree of the root and source is odd. Use one free tree path.
        x[m-3], x[m-2], x[0], x[2*p] = 3, 1, 3, 3
        box_check(n, edges, 4, a, b, x)
        y, moves = round_cycles(n, edges, 4, x)
        print("strip packing", tau, k, moves, paired(n, edges, root, k, y, ideals))
    for p in (2, 3, 4, 6, 8):
        for length in (2, 3, 7, p*p):
            n, edges = strip(p, length)
            w = [1]*(len(edges)-3)+[length]*3
            val = sum(w) - total(w, kruskal(n, edges, w))
            if val != p*length+2*length+p-1:
                raise RuntimeError("layered dual formula")
    print("layered tree comparisons", 20)


def mixed_projection(n, edges, side, ideals):
    out, inc = cut(edges, side)
    if len(out) != 1 or len(inc) != 1:
        raise RuntimeError("projection needs one edge each way")
    e, f = out[0], inc[0]
    tail, head = edges[e]
    ids = [i for i in range(n) if i != head]
    ren = [ids.index(tail if i == head else i) for i in range(n)]
    keep = [j for j, (x, y) in enumerate(edges) if ren[x] != ren[y]]
    after = tuple((ren[edges[j][0]], ren[edges[j][1]]) for j in keep)
    ec, reduced, new_ideals = graph_data(n-1, after)
    if ec < 1 or reduced != min(len(r) for _, r in ideals):
        raise RuntimeError("two-cut contraction changed minimum")
    cuts = dict(new_ideals)
    stats = [1, 0, 0, 0, 0]
    for u, row in ideals:
        z = [(u >> i & 1) + (int(e in row) if not side >> i & 1 else 0)
             for i in range(n)]
        if z[tail] != z[head]:
            raise RuntimeError("potential not constant on contraction")
        z = [z[i] for i in ids]
        diff = [z[x]-z[y] for x, y in after]
        target = [int(j in row) + int(j == f and e in row) for j in keep]
        if diff != target or sum(diff) != len(row):
            raise RuntimeError("potential multiplicities incorrect")
        recovery = [0]*len(after)
        for k in range(min(z)+1, max(z)+1):
            mask = sum(1 << i for i, value in enumerate(z) if value >= k)
            if mask not in cuts:
                raise RuntimeError("projected level is not an ideal")
            for j in cuts[mask]:
                recovery[j] += 1
        if recovery != target:
            raise RuntimeError("upper levels did not recover the cut")
        stats[1+int(e in row)+2*int(f in row)] += 1
    return stats


def mixed_tests():
    n = 4
    pairs = tuple(permutations(range(n), 2))
    tally = [0]*5
    graphs = 0
    for choose in range(1 << len(pairs)):
        edges = tuple(e for j, e in enumerate(pairs) if choose >> j & 1)
        if not connected(edges, 15):
            continue
        ideals = []
        sides = []
        for s in range(1, 15):
            out, inc = cut(edges, s)
            if not inc:
                ideals.append((s, out))
            if len(out) == len(inc) == 1:
                sides.append(s)
        if not ideals or not sides:
            continue
        graphs += 1
        for s in sides:
            add_counts(tally, mixed_projection(n, edges, s, ideals))
    if not all(tally):
        raise RuntimeError("two-edge masks not all covered")
    print("mixed projections", graphs, tally)


def stars(rows, target):
    n = len(rows)
    if len(target) != n:
        raise RuntimeError("supplier target length")
    if any(len(row) not in (3, 4) for row in rows):
        raise RuntimeError("source degree outside normalization")
    counts = [0]*(sum(map(len, rows))//3)
    for row in rows:
        for j in row:
            if j < 0 or j >= len(counts):
                raise RuntimeError("sink number outside normalization")
            counts[j] += 1
    if any(k != 3 for k in counts):
        raise RuntimeError("noncubic sink")
    if any(i not in (0, 1, 2) for i in target):
        raise RuntimeError("invalid repeat color")
    if any(len(row) != 4 for row in rows):
        raise RuntimeError("repeat specified at inactive source")
    if any(target.count(i) != len(counts)-n for i in range(3)):
        raise RuntimeError("unequal repeat totals")
    return tuple((i, n+j) for i, row in enumerate(rows) for j in row)


def actual_repeat(n, edges, colors):
    if len(colors) != len(edges):
        raise RuntimeError("missing edge colors")
    if any(v not in (0, 1, 2) for v in colors):
        raise RuntimeError("unexpected edge color")
    deg = [[0]*3 for _ in range(n + len(edges)//3)]
    for i, (x, y) in enumerate(edges):
        deg[x][colors[i]] += 1
        deg[y][colors[i]] += 1
    if any(a != [1, 1, 1] for a in deg[n:]):
        raise RuntimeError("sink is not rainbow")
    if any(sorted(a) != [1, 1, 2] for a in deg[:n]):
        raise RuntimeError("source misses a color")
    return tuple(a.index(2) for a in deg[:n])


def check_factor(n, edges, target, color, factor):
    if len(factor) != len(edges)//3:
        raise RuntimeError("wrong factor size")
    if any(j < 0 or j >= len(edges) for j in factor):
        raise RuntimeError("unknown factor edge")
    if len({edges[j][1] for j in factor}) != len(factor):
        raise RuntimeError("factor uses a sink twice")
    if any(sum(edges[j][0] == i for j in factor) != 1 + int(c == color)
           for i, c in enumerate(target)):
        raise RuntimeError("wrong supply at a source")
    if not hits(n+len(factor), edges, set(factor)):
        raise RuntimeError("rounded factor misses a cut")


def residual_test(n, edges, target, factor):
    # Exact feasibility in (7) via slots, with the chosen color zero fixed.
    used = set(factor)
    suppliers = [[] for _ in range(len(edges)//3)]
    slots = {}
    for i, (x, y) in enumerate(edges):
        if i not in used:
            suppliers[y-n].append(x)

    def assign(t, visited):
        for x in suppliers[t]:
            for j in range(1+int(target[x] == 1)):
                item = x, j
                if item in visited:
                    continue
                visited.add(item)
                if item not in slots or assign(slots[item], visited):
                    slots[item] = t
                    return True
        return False

    return all(assign(t, set()) for t in range(len(suppliers)))


ERIK = ((1, 2, 3, 16), (4, 5, 6, 17), (0, 1, 7, 18),
        (2, 3, 4, 19), (5, 6, 7, 20), (0, 5, 6, 7),
        (0, 9, 10, 11), (1, 12, 13, 14), (2, 8, 9, 15),
        (3, 10, 11, 12), (4, 13, 14, 15), (8, 13, 14, 15),
        (8, 17, 18, 19), (9, 20, 21, 22), (10, 16, 17, 23),
        (11, 18, 19, 20), (12, 21, 22, 23), (16, 21, 22, 23))
TARGET = tuple(i//6 for i in range(18))
FREE = tuple(map(int, "010212202201022110121012"
                      "012012022100102101020211"
                      "212021201120102001210012"))
FACTORS = (
    (0,3,4,7,8,11,12,15,18,19,21,22,26,29,35,36,42,45,48,52,59,60,66,69),
    (3,7,10,15,17,21,24,25,28,29,32,35,36,37,40,41,44,46,50,53,59,60,66,69),
    (3,4,10,12,17,21,24,28,35,36,42,45,48,51,52,53,56,58,60,61,64,67,69,70))
POT = ((0, 0, 0), (-1, 0, 0), (-1, -1, 0))


def potential_certificate(edges, target, pot):
    if len(pot) != 3 or any(len(row) != 3 for row in pot):
        raise RuntimeError("potential dimensions")
    left = sum(sum(pot[j//6]) + pot[j//6][c] for j, c in enumerate(target))
    left -= 8*sum(map(sum, pot))
    right = sum(max(pot[i//6][c]-pot[(j-18)//8][c] for c in range(3))
                for i, j in edges)
    if left <= right:
        raise RuntimeError("potential does not separate")
    return left, right


def repeat_tests():
    edges = stars(ERIK, TARGET)
    actual = actual_repeat(18, edges, FREE)
    for c, factor in enumerate(FACTORS):
        check_factor(18, edges, TARGET, c, factor)
    pack = [tuple(i for i, a in enumerate(FREE) if a == c) for c in range(3)]
    check_pack(42, edges, 3, pack)
    if residual_test(18, edges, TARGET, FACTORS[0]):
        raise RuntimeError("residual falsely allowed the target")
    if not residual_test(18, edges, actual, pack[0]):
        raise RuntimeError("residual failed the free solution")
    cert = potential_certificate(edges, TARGET, POT)
    if cert != (6, 5):
        raise RuntimeError("unexpected separating values")
    sources = [0]*24
    for i, j in edges:
        sources[j-18] |= 1 << i
    repeat_masks = [sum(1 << i for i, z in enumerate(target) if z == c)
                    for target in (TARGET, actual) for c in range(3)]
    total_masks = 0
    smallest = 100
    minimizers = 0
    for mask in range(1, (1 << 18)-1):
        total_masks += 1
        inside = sum(not a & ~mask for a in sources)
        count = size(mask)
        cost = 4*count-3*inside
        if cost < 4 or (cost == 4 and count != 1):
            raise RuntimeError("nontrivial small shore")
        if cost == 4:
            minimizers += 1
        if count <= inside:
            for u in repeat_masks:
                if count+size(mask & u) <= inside:
                    raise RuntimeError("repeat inequality violated")
        smallest = min(smallest, cost)
    if (smallest, minimizers, total_masks) != (4, 18, 262142):
        raise RuntimeError("normalized census changed")
    print("Eriksson masks, minimum, minimizers, separator, other packing",
          total_masks, smallest, minimizers, cert, len(pack))


def controls():
    names = set()
    messages = set()

    def reject(name, diagnostic, routine, *args):
        if name in names or diagnostic in messages:
            raise RuntimeError("negative controls are not distinct")
        try:
            routine(*args)
        except RuntimeError as error:
            if type(error) is not RuntimeError or error.args != (diagnostic,) or str(error) != diagnostic:
                raise RuntimeError("wrong rejection for " + name) from error
            names.add(name)
            messages.add(diagnostic)
            return
        raise RuntimeError("negative control accepted " + name)

    triangle = ((0, 1), (1, 2), (0, 2))
    diamond = ((0, 1), (0, 2), (1, 3), (2, 3))
    star = ((0, 2), (1, 2))
    xrow = (0, 3, (1, 2), 1)
    yrow = (0, 5, (0, 3), 1)
    reject("singleton input", "the test graph needs two vertices", check_graph, 1, ())
    reject("phantom vertex", "endpoint outside the graph", check_graph, 2, triangle)
    reject("retained loop", "discard loops before the test", check_graph, 2, ((1, 1),))
    reject("isolated vertex", "weak connectivity is required", graph_data, 4, triangle)
    reject("strong cycle", "no nonempty dicut", graph_data, 3, triangle[:2]+((2, 0),))
    reject("uncontracted pair", "a small undirected cut remains", reserve_graph, 3, triangle)
    reject("triple bundle", "a directed cut has fewer than four edges",
           reserve_graph, 2, ((0, 1),)*3)
    reject("unmixed contraction", "projection needs one edge each way",
           mixed_projection, 3, triangle, 1, ())
    reject("invalid root", "root outside the graph", validate_rows, 4, diamond, 4, (xrow,))
    reject("empty dual", "empty mass support", validate_rows, 4, diamond, 3, ())
    reject("third family", "unknown rooted family", validate_rows, 4, diamond, 3,
           ((2, 3, (1, 2), 1),))
    reject("empty shore", "row is not a shore", validate_rows, 4, diamond, 3,
           ((0, 0, (), 1),))
    reject("wrong root side", "row contains the root", validate_rows, 4, diamond, 1, (xrow,))
    reject("zero support weight", "row mass must be positive integral", validate_rows,
           4, diamond, 3, ((0, 3, (1, 2), 0),))
    reject("incoming red", "red row is not an ideal", validate_rows, 4, diamond, 3,
           ((0, 2, (2,), 1),))
    reject("outgoing blue", "blue row is not a filter", validate_rows, 4, diamond, 3,
           ((1, 2, (0,), 1),))
    reject("missing edge in ideal", "wrong boundary in the row", validate_rows, 4, diamond, 3,
           ((0, 3, (2,), 1),))
    reject("two source islands", "positive shore is disconnected", validate_rows,
           3, star, 2, ((0, 3, (0, 1), 1),))
    reject("double listing", "combine repeated row masses", validate_rows, 4, diamond,
           3, (xrow, xrow))
    reject("failed uncrossing", "crossing positive rows of one color", validate_rows,
           4, diamond, 3, (xrow, yrow))
    reject("threshold bridge", "small component boundary", cluster_profile,
           3, star, (1, 1))
    reject("threshold cubic star", "directed cubic component", cluster_profile,
           2, ((0, 1),)*3, (1, 1, 1))
    fork = ((0, 1), (1, 2), (1, 3), (0, 3), (2, 3))
    reject("foreign mark", "mark outside row", check_point, fork, 1, 3, (1, 2, 3), [(2, 4)])
    reject("reverse mark", "mark not an exit", check_point, fork, 1, 3, (1, 2, 3), [(2, 3)])
    reject("reuse tail", "marked tail used twice", check_point, fork, 1, 3, (1, 2, 3),
           [(2, 1), (2, 2)])
    reject("nongeneric component", "wrong directed type of mark", check_point,
           fork, 1, 3, (1, 2, 3), [(3, 2)])
    reject("bad head order", "an exit head is in the ideal", check_point,
           fork, 1, 7, (2, 3, 4), [(2, 2)])
    reject("overpriced cut", "smaller dicut found by removal", check_point,
           fork, 3, 3, (1, 2, 3), [(2, 1)])
    reject("wrong rank", "tree size mismatch", tree_check, 3, triangle, (0,))
    reject("repeated tree index", "tree repeats an edge", tree_check, 3, triangle, (0, 0))
    reject("missing chord", "tree edge index outside the graph", tree_check, 3, triangle, (0, 3))
    reject("parallel cycle in tree", "tree misses a component", tree_check, 3,
           triangle + ((0, 1),), (0, 3))
    reject("missing average", "tree distribution is empty", marginal, 3, triangle, ())
    reject("zero denominator", "nonpositive scale", bounds, 0, (1,), (0,), (0,))
    reject("short reserve", "reserve dimension mismatch", bounds, 4, (1,), (1,), ())
    reject("overweight marginal", "tree marginal out of range", bounds, 2, (3,), (0,), (0,))
    reject("borrow red", "negative red reserve", bounds, 2, (2,), (-1,), (1,))
    reject("borrow blue", "negative blue reserve", bounds, 2, (2,), (1,), (-1,))
    reject("tree plus slack", "tree and reserves do not sum to one", bounds, 2, (1,), (1,), (1,))
    zero = (0, 0, 0)
    reject("truncated point", "fractional vector length", box_check, 3, triangle, 2,
           zero, zero, (1, 1))
    reject("below lower endpoint", "red reserve breached", box_check, 3, triangle, 2,
           (1, 0, 0), zero, zero)
    reject("above upper endpoint", "blue reserve breached", box_check, 3, triangle, 2,
           zero, (1, 0, 0), (2, 0, 0))
    reject("half divergence", "fractional divergence", box_check, 3, triangle, 2,
           zero, zero, (1, 0, 0))
    reject("broken circuit", "leaf in fractional support", round_cycles, 3, triangle,
           2, (1, 0, 0))
    reject("partial rounding", "rounded vector length", round_check, 3, triangle, 2,
           zero, (0, 0))
    reject("unrounded arc", "nonbinary rounding", round_check, 3, triangle, 2,
           zero, (2, 0, 0))
    reject("wrong cycle sign", "divergence lost in rounding", round_check, 3, triangle,
           2, (1, 1, 1), zero)
    ideals = [(1, (0, 2)), (3, (1, 2))]
    reject("starved blue", "too few requested blue arcs", requested, ideals, 0, 1, (1, 1, 1))
    reject("starved red", "too few requested red arcs", requested, ideals, 2, 1, zero)
    aug = ((0, 1, -1), (1, 2, -1), (0, 1, 0))
    reject("fewer out trees", "branching count mismatch", check_trees, 3, 0, aug, 2, [(0, 1)])
    reject("partial out tree", "branching size mismatch", check_trees, 3, 0, aug, 1, [(0,)])
    reject("reused forward arc", "auxiliary copy reused", check_trees,
           3, 0, aug, 2, [(0, 1), (2, 1)])
    reject("invented reverse copy", "unknown auxiliary copy", check_trees,
           3, 0, aug, 1, [(0, 3)])
    reject("unreached parent", "branching tail not reached", check_trees,
           3, 0, aug, 1, [(1, 0)])
    reject("duplicate child", "branching head already reached", check_trees,
           3, 0, aug, 1, [(0, 2)])
    reject("failed extension invariant", "negative extension slack", branchings,
           3, triangle, 2, 1, zero, 0)
    reject("truncated packing", "wrong number of dijoins", check_pack, 3, triangle, 2, [(2,)])
    reject("double counting", "duplicate arc within a dijoin", check_pack,
           3, triangle, 1, [(2, 2)])
    reject("invented packed arc", "unknown arc in a dijoin", check_pack, 3, triangle, 1, [(3,)])
    reject("shared packed arc", "arc in two dijoins", check_pack, 3, triangle, 2, [(2,), (2,)])
    reject("missed terminal", "missed dicut by reachability", check_pack,
           3, triangle, 1, [(0,)])
    e = stars(ERIK, TARGET)
    reject("absent repeats", "supplier target length", stars, ERIK, TARGET[:-1])
    reject("low degree supplier", "source degree outside normalization", stars,
           ((1, 2),)+ERIK[1:], TARGET)
    reject("unknown sink", "sink number outside normalization", stars,
           ((1, 2, 3, 24),)+ERIK[1:], TARGET)
    reject("changed sink", "noncubic sink", stars, ((1, 2, 3, 15),)+ERIK[1:], TARGET)
    reject("fourth repeat label", "invalid repeat color", stars, ERIK, (3,)+TARGET[1:])
    reject("inactive repeat", "repeat specified at inactive source", stars, ((0, 1, 2),)*3, (0, 1, 2))
    reject("extra repeat", "unequal repeat totals", stars, ERIK, (2,)+TARGET[1:])
    reject("uncolored incidence", "missing edge colors", actual_repeat, 18, e, FREE[:-1])
    reject("new incidence label", "unexpected edge color", actual_repeat, 18, e, (3,)+FREE[1:])
    reject("repeated sink label", "sink is not rainbow", actual_repeat, 18, e, (1,)+FREE[1:])
    bad = list(FREE)
    a = next(j for j in range(4) if FREE[:4].count(FREE[j]) == 1)
    b = next(j for j in range(4, len(e)) if e[j][1] == e[a][1])
    bad[a], bad[b] = bad[b], bad[a]
    reject("missing source label", "source misses a color", actual_repeat, 18, e, bad)
    reject("short factor", "wrong factor size", check_factor, 18, e, TARGET, 0, FACTORS[0][1:])
    reject("false factor index", "unknown factor edge", check_factor,
           18, e, TARGET, 0, (-1,)+FACTORS[0][1:])
    reject("factor collision", "factor uses a sink twice", check_factor,
           18, e, TARGET, 0, (3,)+FACTORS[0][1:])
    reject("wrong repeat block", "wrong supply at a source", check_factor,
           18, e, TARGET, 0, FACTORS[1])
    reject("partial separator", "potential dimensions", potential_certificate,
           e, TARGET, POT[:2])
    reject("constant separator", "potential does not separate", potential_certificate,
           e, TARGET, ((0, 0, 0),)*3)
    if len(names) != len(messages) or len(names) != 78:
        raise RuntimeError("insufficient semantic controls")
    print("distinct named semantic negative controls rejected", len(names))


def many_blocks():
    stats = [0]*8
    for g in (4, 5, 8):
        w = 7
        q, t = 4*g, 4*g+1
        edges = []
        labels = []
        for i in range(g):
            a = 4*i
            edges.extend(((a, t), (a+1, t), (q, a+3)))
            labels.extend((0, 0, 0))
            for j in range(3):
                edges.extend([(a+j, a+j+1)]*w)
                labels.extend(range(1, w+1))
        edges.extend([(q, t)] * w)
        labels.extend(range(1, w+1))
        blocks = [15 << (4*i) for i in range(g)]
        if any(tuple(map(len, cut(edges, u))) != (2, 1) for u in blocks):
            raise RuntimeError("incorrect three-edge block")
        if len(cut(edges, 1)[0]) != 8:
            raise RuntimeError("missing upper bound at eight")
        pack = [tuple(j for j, c in enumerate(labels) if c == i) for i in range(8)]
        check_pack(t+1, edges, 8, pack)
        rows = [(0, 1 << q, cut(edges, 1 << q)[0], 3)]
        for i in range(g):
            for k in (1, 3, 7):
                u = k << (4*i)
                rows.append((0, u, cut(edges, u)[0], 1))
        peak = test_masses(t+1, edges, t, 8, rows, stats)
        if peak != g:
            raise RuntimeError("simultaneous qualifying blocks missing")
    print("eight-packings with 4,5,8 blocks", stats)


def main():
    controls()
    census()
    stress()
    box_tests()
    many_blocks()
    strip_tests()
    mixed_tests()
    repeat_tests()
    print("PASS")


if __name__ == "__main__":
    main()
