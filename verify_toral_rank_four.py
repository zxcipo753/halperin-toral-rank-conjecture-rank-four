"""Exact finite checks for the four-variable proof and the Lie algebra bounds.

No input, filesystem access, optional packages, random state, or optimizable checks.
The bundle arguments are mathematical proofs, not formalized by this script.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def need(condition, reason):
    if not condition:
        raise RuntimeError(reason)


def bits(x):
    return bin(x).count("1")


def indices(x):
    while x:
        low = x & -x
        yield low.bit_length() - 1
        x ^= low


def mask(*xs):
    return sum(1 << i for i in xs)


def masks(n, size):
    for subset in combinations(range(n), size):
        yield mask(*subset)


def add(d, key, value):
    total = d.get(key, 0) + value
    if total:
        d[key] = total
    else:
        d.pop(key, None)


def scaled_sum(terms):
    result = {}
    for scalar, v in terms:
        for i, x in v.items():
            add(result, i, scalar * x)
    return result


def echelon(columns, prime=0):
    """Independent normalized sparse columns over Q or the indicated prime field."""
    pivots = {}
    for source in columns:
        if prime:
            col = {i: x % prime for i, x in source.items() if x % prime}
        else:
            col = {i: x for i, x in source.items() if x}
        while col:
            j = max(col)
            scale = col[j]
            if j not in pivots:
                if prime:
                    inv = pow(scale, prime - 2, prime)
                    col = {i: (x * inv) % prime for i, x in col.items()}
                elif scale != 1:
                    inv = Fraction(1, scale)
                    col = {i: x * inv for i, x in col.items()}
                pivots[j] = col
                break
            for i, x in pivots[j].items():
                y = col.get(i, 0) - scale * x
                if prime:
                    y %= prime
                if y:
                    col[i] = y
                else:
                    col.pop(i, None)
    return list(pivots.values())


def rank(columns, prime=0):
    return len(echelon(columns, prime))


def binary_rank(columns):
    labels = {}
    pivots = {}
    for source in columns:
        word = 0
        for i, x in source.items():
            if x & 1:
                word ^= 1 << labels.setdefault(i, len(labels))
        while word:
            j = word.bit_length()
            if j not in pivots:
                pivots[j] = word
                break
            word ^= pivots[j]
    return len(pivots)


def form(*pairs):
    result = {}
    for i, j in pairs:
        need(i < j, "unordered pair in two-form")
        add(result, mask(i, j), 1)
    return result


def wedge(A, B):
    result = {}
    for a, x in A.items():
        for b, y in B.items():
            if a & b:
                continue
            inv = sum(bits(b & ((1 << i) - 1)) for i in indices(a))
            add(result, a | b, (-1) ** inv * x * y)
    return result


def column(D, m):
    # Removing the ith exterior factor contributes its position sign.
    # Its two-form differential can be moved to the front without a sign.
    result = {}
    for pos, i in enumerate(indices(m)):
        rest = m ^ (1 << i)
        for pair, x in D[i].items():
            if pair & rest:
                continue
            low = pair & -pair
            high = pair ^ low
            swaps = bits(rest & (low - 1)) + bits(rest & (high - 1))
            add(result, rest | pair, (-1) ** (pos + swaps) * x)
    return result


def diff(D, v):
    return scaled_sum((x, column(D, m)) for m, x in v.items())


def check_ce(D):
    for i, f in enumerate(D):
        for m in f:
            need(bits(m) == 2, "generator differential has wrong degree")
            need(0 < m < (1 << len(D)), "exterior index out of range")
            need(m < (1 << i), "nilpotent basis order violated")
        need(not diff(D, f), "Jacobi identity failed")


def lie_data(D):
    check_ce(D)
    n = len(D)
    # Column i records all brackets [i,j] concatenated in j.
    adj = [{} for _ in D]
    for k, f in enumerate(D):
        for m, value in f.items():
            i, j = indices(m)
            add(adj[i], j * n + k, -value)
            add(adj[j], i * n + k, value)
    center = n - rank(adj)
    layer = [{i: 1} for i in range(n)]
    lower = []
    while layer:
        lower.append(len(layer))
        brackets = []
        for v in layer:
            blocks = [{} for _ in D]
            for jk, value in scaled_sum((x, adj[i]) for i, x in v.items()).items():
                j, k = divmod(jk, n)
                blocks[j][k] = value
            brackets.extend(blocks)
        layer = echelon(brackets)
        need(len(layer) < lower[-1], "lower central series stalled")
    return center, tuple(lower)


def cochain_ranks(D, prime=0, split=None):
    n = len(D)
    ranks = []
    # d_k and d_(n-1-k) are transposes up to sign for triangular CE.
    # In small examples compute both halves independently.
    for k in range(n):
        if n >= 12 and k > n - 1 - k:
            ranks.append(ranks[n - 1 - k])
        elif prime == 2 and split is not None:
            total = 0
            for p in range(max(0, k + split - n), min(k, split) + 1):
                cols = (column(D, x | (y << split))
                        for x in masks(split, p) for y in masks(n - split, k - p))
                total += binary_rank(cols)
            ranks.append(total)
        else:
            cols = (column(D, m) for m in masks(n, k))
            ranks.append(binary_rank(cols) if prime == 2 else rank(cols, prime))
    return tuple(ranks)


def betti_from_ranks(n, ranks):
    need(len(ranks) == n, "cochain rank count mismatch")
    need(all(x >= 0 for x in ranks), "negative differential rank")
    ext = (0,) + tuple(ranks) + (0,)
    values = tuple(comb(n, k) - ext[k] - ext[k + 1] for k in range(n + 1))
    need(min(values) >= 0, "image exceeds cycle space")
    need(values[0] == 1, "unit lost in CE cohomology")
    need(values[-1] == 1, "CE volume lost")
    need(values == values[::-1], "CE duality broken")
    return values


def betti(D, prime=0, split=None):
    check_ce(D)
    if split is not None:
        need(all(not f for f in D[:split]), "base of two-step split is not closed")
        need(all(m < (1 << split) for f in D for m in f), "two-step split not preserved")
    return betti_from_ranks(len(D), cochain_ranks(D, prime, split))


def weight_check(D, weights):
    need(len(D) == len(weights), "weight vector length mismatch")
    need(all(w > 0 for w in weights), "nonpositive weight")
    for i, f in enumerate(D):
        for m in f:
            need(sum(weights[j] for j in indices(m)) == weights[i],
                 "inhomogeneous differential")


def polynomial(*counts):
    v = [1]
    for j, count in enumerate(counts, 1):
        for _ in range(count):
            v = [x - y for x, y in zip(v + [0] * j, [0] * j + v)]
    return v


def norm(*counts):
    return sum(map(abs, polynomial(*counts)))


def euler_by_masks(weights):
    out = [0] * (sum(weights) + 1)
    for m in range(1 << len(weights)):
        out[sum(weights[i] for i in indices(m))] += (-1) ** bits(m)
    return out


def class_three_test(a, b, n, c):
    if a + 2 * b >= c or 3 ** n >= 4 ** (n - b):
        return True
    for p, q in ((1, 3), (2, 5), (3, 7), (4, 9), (1, 4),
                 (5, 11), (6, 13), (1, 5), (2, 7), (3, 10)):
        left = ((2 * q - 2 * p) ** a * (q * q - p * p) ** n *
                (2 * q ** 3 - 8 * p ** 3 + 6 * p * q * q) ** c * 4 ** b)
        if left >= q ** (a + 2 * n + 3 * c) * 4 ** c:
            return True
    return False


def certify_ranges():
    counts = []
    leftovers = []
    for small_a in (True, False):
        number = 0
        for a in range(2, 17 if small_a else 120):
            pairs = comb(a, 2)
            for b in range(1, 1 + (pairs if small_a else min(pairs, 60))):
                number += 1
                n = pairs if small_a else min(pairs, 120 + b)
                c = min(a * b, 2 * b + comb(b, 2))
                if not small_a:
                    c = min(c, 120)
                if not class_three_test(a, b, n, c):
                    leftovers.append((a, b, n, c))
                    need(norm(a, n, c) >= 1 << (n - b + c), "three-step coefficient bound")
        counts.append(number)
    need(counts == [680, 6700], "parameter coverage changed")
    need(leftovers == [(17, 13, 133, 104), (17, 14, 134, 119), (18, 14, 134, 119)],
         "unreported coefficient case")
    need(norm(17, 135, 119) < 1 << 240, "coefficient obstruction lost")
    print("Three-step range counts", counts, "direct norms", len(leftovers))
    for a, b, n, c in leftovers:
        print("norm", (a, b, n, c), norm(a, n, c), "required exponent", n - b + c)


def page_check(first, second, final, tori):
    need(first > 0 and first % (1 << tori) == 0, "invalid first page size")
    need(second <= first, "first differential increases dimension")
    need((first - second) % 2 == 0, "odd first-page loss")
    need(final <= second, "higher differential increases dimension")
    need((second - final) % 2 == 0, "odd higher-page loss")
    need(final >= 1 << tori, "torus lower bound violated")


def torus_pages(A, forms):
    """E1, E2 and abutment over Q for a degree-one exterior base."""
    check_ce(A)
    need(len(forms) == 4, "expected four characteristic forms")
    for f in forms:
        need(all(m < 1 << len(A) and bits(m) == 2 for m in f),
             "characteristic form outside base degree two")
        need(not diff(A, f), "characteristic form not closed")
    D = A + forms
    vertical = A + [{} for _ in forms]
    horizontal = [{} for _ in A] + forms
    n = len(D)
    shift = 1 << n
    first = 16 * sum(betti(A))
    vertical_rank = (shift - first) // 2
    # Rank [[d0,0],[d1,d0]] is 2 rank(d0) plus the rank induced by d1.
    def block_columns():
        for m in range(shift):
            v = column(vertical, m)
            w = column(horizontal, m)
            yield dict(list(v.items()) + [(i + shift, x) for i, x in w.items()])
            yield {i + shift: x for i, x in v.items()}
    induced = rank(block_columns()) - 2 * vertical_rank
    second = first - 2 * induced
    final = sum(betti(D))
    page_check(first, second, final, 4)
    return first, second, final


def generated_forms(n, r, seed, dense):
    result = []
    for _ in range(r):
        f = {}
        for i, j in combinations(range(n), 2):
            seed = (1664525 * seed + 1013904223) % (1 << 32)
            x = (seed >> 16) % 7 - 3
            if x or dense:
                f[mask(i, j)] = x or 2
        result.append(f)
    return result


def two_step_strands(n, r, dense):
    # Every q=1 to q=0 differential, for the entire requested parameter grid.
    # Independence of dU also forces injectivity on exterior square of U.
    seed = 314159 + 97 * n + r + 301 * dense
    U = generated_forms(n, r, seed, dense)
    need(rank(U, 1009) == r, "dependent strand sample")
    ranks = []
    for p in range(n - 1):
        cols = (wedge({v: 1}, f) for v in masks(n, p) for f in U)
        image = rank(cols, 1009)
        need(image <= min(comb(n, p) * r, comb(n, p + 2)), "strand image too large")
        ranks.append(image)
    need(ranks[0] == r and ranks[-1] == 1, "strand endpoint rank")
    if r == comb(n, 2):
        need(ranks == [comb(n, p + 2) for p in range(n - 1)], "full span rank")
    second = comb(n, 2) - r + n * r - ranks[1]
    if r == 6 and n <= 5:
        D = [{} for _ in range(n)] + U
        need(betti(D, 1009)[2] == second, "degree-two strand mismatch")
    return len(ranks), second


def two_step_tests():
    sizes = 0
    tests = 0
    strands = 0
    second_sum = 0
    for n in range(4, 9):
        for r in range(6, comb(n, 2) + 1):
            sizes += 1
            for dense in (False, True):
                counted, second = two_step_strands(n, r, dense)
                strands += counted
                second_sum += second
            need(norm(n, r) ** 2 >= 1 << (n + 2 * r), "two-step Euler bound")
        for r in range(6, min(16 - n, comb(n, 2)) + 1):
            for dense in (False, True):
                U = generated_forms(n, r, 314159 + 97 * n + r + 301 * dense, dense)
                D = [{} for _ in range(n)] + U
                need(rank(U) == r, "sample two-forms dependent over Q")
                data = betti(D, 2, n)
                need(sum(data) >= norm(n, r), "binary Euler violation")
                tests += 1
                if r == 6 or r == min(16 - n, comb(n, 2)):
                    print("two-step F2", n, r, "dense" if dense else "seeded", sum(data))
    need(sizes == 55 and tests == 36, "two-step grid coverage")
    print("F1009 strand ranks", strands, "sum of second Betti numbers", second_sum)
    print("two-step parameter pairs", sizes, "binary exact samples", tests)
    for n in (4, 5):
        edges = [form(pair) for pair in combinations(range(n), 2)]
        D = [{} for _ in range(n)] + edges
        data = betti(D)
        need(sum(data) == (420 if n == 4 else 9800), "free two-step benchmark")
        print("free two-step Q", n, data)
    for n in (4, 5, 6):
        D = [{} for _ in range(n)] + generated_forms(n, 6, 2026, True)
        h = sum(betti(D, 1009))
        need(h >= norm(n, 6), "odd prime Euler violation")
        print("dense F1009", n, 6, h)
    symplectic = [{} for _ in range(8)] + [form((0, 1), (2, 3), (4, 5), (6, 7))]
    need(sum(betti(symplectic)) == 252, "symplectic rank benchmark")
    graph = [{} for _ in range(6)] + [form(i) for i in
             ((0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (0, 5))]
    need(sum(betti(graph)) >= norm(6, 6), "cycle graph Euler bound")
    clifford = [{}, {}, {}, {}, form((0, 1), (2, 3)),
                {mask(0, 2): 1, mask(1, 3): -1}, form((0, 3), (1, 2))]
    need(sum(betti(clifford)) >= norm(4, 3), "quaternionic span Euler bound")
    print("symplectic, cycle, quaternionic Q", *(sum(betti(d)) for d in (symplectic, graph, clifford)))


def lie_tests():
    q = form((0, 1))
    base = [{}, {}, {}, {}, q]
    three = base + [form((0, 4))]
    four = three + [form((0, 5))]
    perturb3 = base + [form((0, 4), (2, 3))]
    perturb4 = three + [form((0, 5), (2, 3))]
    free4 = [{}, {}, q, form((0, 2)), form((1, 2)), form((0, 3)),
             form((0, 4), (1, 3)), form((1, 4))]
    need([sum(betti(d)) for d in (three, perturb3, four, perturb4)] == [32, 28, 48, 40],
         "filtered losses mismatch")
    weight_check(free4, (1, 1, 2, 3, 3, 4, 4, 4))
    enlarged = perturb3 + [form((2, 3))]
    graded = three + [form((2, 3))]
    need(betti(enlarged) == betti(graded), "central homogenization failed")
    need(sum(betti(enlarged)) <= 2 * sum(betti(perturb3)), "cone estimate failed")
    for D in (three, perturb3, four, perturb4, free4):
        center, lower = lie_data(D)
        bs = betti(D)
        need(sum(bs) >= 1 << center, "Lie rank bound failed")
        print("CE Q lower series", lower, "center", center, "Betti", bs)
    # All these perturbations have central last generators. Differential
    # values are changed only by closed base two-forms.
    for step in (3, 4):
        numbers = []
        for a in (4, 5, 6):
            source = [{} for _ in range(a)] + [q]
            if step == 4:
                source.append(form((0, a)))
            for seed in (11, 41, 97, 137):
                r = 3 + seed % 4
                extra = generated_forms(a, r, a * 263 + seed, seed == 41)
                extra[0][mask(0, len(source) - 1)] = 1
                if step == 3:
                    extra[1][mask(1, a)] = 1
                D = source + extra
                center, lower = lie_data(D)
                need(len(lower) == step and center == r, "perturbation class or center")
                prime = 0 if len(D) <= 11 else 2
                total = sum(betti(D, prime))
                need(total >= 1 << r, "perturbation rank failed")
                numbers.append((Fraction(total, 1 << r), a, seed, r, prime, total))
        print("class", step, "perturbations", len(numbers),
              "Q count", sum(v[4] == 0 for v in numbers), "least sampled ratio", min(numbers))
    forms = [form(i) for i in ((0, 2), (0, 3), (1, 2), (1, 3))]
    pages = torus_pages(base, forms)
    need(pages == (384, 244, 220), "noncollapse example mismatch")
    print("nonformal four-torus Q pages", pages)
    for seed in (3, 7, 19):
        forms = generated_forms(4, 4, seed, False)
        forms[0][mask(0, 4)] = 1
        forms[1][mask(1, 4)] = 1
        print("mixed four-torus Q pages", seed, torus_pages(base, forms))
    need(torus_pages([], [{}, {}, {}, {}]) == (16, 16, 16), "rank-four equality case")
    need(torus_pages([{}], [{}, {}, {}, {}]) == (32, 32, 32), "exterior line model")


def check_rank_pair(e, o, a, b):
    need(e == o, "unequal generic parity ranks")
    need(e == a + b, "generic periodic complex not exact")


def check_summands(a, b, s, t):
    need(s >= 1, "missing bottom cycle line")
    need(s + t >= 2, "missing independent top line")
    need(a - s >= 2, "even kernel would split")
    need(b - t >= 2, "odd kernel would split")


def shifted_pair(c, i, j, v, w):
    need(c % 2 == 0, "wrong determinant parity")
    need(v + w == c - 8, "incorrect Cech trace degree")
    need(i == v + 1, "first connecting shift lost")
    need(j == w + 2, "second connecting shift lost")
    need(i + j == c - 5, "wrong top pairing degree")


def check_minimal(source, target, coeff):
    need(coeff > 0, "constant entry in minimal model")
    need(coeff % 2 == 0, "odd polynomial degree")
    need(source + 1 == target + coeff, "differential is not degree one")


def check_dual_top(ell, top, s, b):
    need(ell % 2 == 1, "product pairing has wrong parity")
    need(top == ell + 4, "fibre top degree mismatch")
    need(s >= 2, "odd top failed to split even kernel")
    need(b % 2 == 0, "odd skew rank")


def plane(T, p):
    a, b, c, d = T
    # Wedge with the two basis vectors computes the trace identity.
    need(p == a + d, "incorrect plane trace")
    for x, y in ((1, 0), (0, 1)):
        for z, w in ((1, 0), (0, 1)):
            lhs = (a * x + b * y) * w - (c * x + d * y) * z
            lhs += x * (c * z + d * w) - y * (a * z + b * w)
            need(lhs == p * (x * w - y * z), "wedge derivative identity failed")


def check_self_adjoint(T):
    a, b, c, d = T
    # T transpose times J equals J times T.
    need((-c, a, -d, b) == (c, d, -a, -b), "symplectic adjoint mismatch")
    need(b == c == 0 and a == d, "nonscalar self-adjoint plane map")


def check_form(J):
    n = len(J)
    need(all(J[i][j] == -J[j][i] for i in range(n) for j in range(n)),
         "form is not alternating")
    need(rank([dict(enumerate(row)) for row in J]) == n, "skew form has a radical")


def check_extension(rank0, p, q, g):
    need(p == rank0 + 1, "first extension rank mismatch")
    need(q == p + 1, "second extension rank mismatch")
    need(g == q, "wrong presentation count from split bundle")


def check_ci(powers, odd):
    need(len(powers) == 4, "missing parameter in finite quotient")
    need(min(powers) >= 1, "unit ideal in fibre model")
    need(odd > 0 and odd % 2 == 1, "exterior lift needs odd generator")
    basis = set(product(*(range(p) for p in powers)))
    socle = []
    for v in basis:
        if all(tuple(x + (i == j) for j, x in enumerate(v)) not in basis for i in range(4)):
            socle.append(v)
    need(len(socle) == 1, "complete intersection socle mismatch")
    need(all(tuple(t - x for t, x in zip(socle[0], v)) in basis for v in basis),
         "monomial duality broken")


def cech_check():
    # One Laurent monomial for every possible negative support.
    for neg in range(16):
        terms = [[s for s in range(1, 16) if bits(s) == j + 1 and s & neg == neg]
                 for j in range(4)]
        ranks = [0]
        for j in range(3):
            cols = []
            for s in terms[j]:
                cols.append({s | (1 << i): (-1) ** bits(s & ((1 << i) - 1))
                             for i in range(4) if not s & (1 << i)})
            ranks.append(rank(cols))
        ranks.append(0)
        dims = [len(term) - ranks[j] - ranks[j + 1] for j, term in enumerate(terms)]
        need(dims == [int(neg == 0), 0, 0, int(neg == 15)], "Laurent Cech cohomology")
    for exp in product(range(-3, 3), repeat=4):
        partner = tuple(-1 - v for v in exp)
        need(2 * sum(exp) + 2 * sum(partner) == -8, "Cech monomial trace")
        need((min(exp) >= 0) == (max(partner) < 0), "Cech monomial duality")


def bundle_tests():
    cech_check()
    shapes = []
    for m in range(1, 8):
        for a in range(1, m):
            b = m - a
            for s in range(1, a - 1):
                for t in range(b - 1):
                    if s + t < 2:
                        continue
                    check_rank_pair(m, m, a, b)
                    check_summands(a, b, s, t)
                    need(min(a - s, b - t) == 2, "small kernel dichotomy")
                    if s >= 2 and b % 2 == 0:
                        check_dual_top(5, 9, s, b)
                        need(b == 2, "odd kernel not a plane")
                        shapes.append((a, b, s, t))
    need(set(shapes) == {(4, 2, 2, 0), (5, 2, 2, 0), (5, 2, 3, 0)},
         "small kernel enumeration")
    for c in range(6, 56, 2):
        for v in range(-2, c - 5):
            w = c - 8 - v
            shifted_pair(c, v + 1, w + 2, v, w)
    raw_sa = 0
    for a, b, c, d in product(range(-2, 3), repeat=4):
        plane((a, b, c, d), a + d)
        is_sa = ((-c, a, -d, b) == (c, d, -a, -b))
        is_scalar = (b == 0 and c == 0 and a == d)
        need(is_sa == is_scalar, "raw symplectic self-adjoint predicate mismatch")
        if is_sa:
            raw_sa += 1
        # Compute J^{-1} T^t J explicitly and add to T, avoiding division by two.
        adj = (d, -b, -c, a)
        check_self_adjoint((a + adj[0], b + adj[1], c + adj[2], d + adj[3]))
    need(raw_sa == 5, "unexpected raw self-adjoint count")
    check_form(((0, 3), (-3, 0)))
    check_minimal(5, 2, 4)
    check_extension(2, 3, 4, 4)
    for powers in product(range(1, 4), repeat=4):
        check_ci(powers, 3)
    print("Cech supports 16, plane maps 625, CI boxes 81, possible shapes", shapes)


def verify_local_product(D, x, y, proposed):
    left = diff(D, wedge(x, y))
    right = scaled_sum(((1, wedge(diff(D, x), y)),
                        ((-1) ** bits(next(iter(x))), wedge(x, diff(D, y)))))
    need(left == right == proposed, "graded Leibniz rule broken")


def verify_ce_signs():
    D = [{}, {}, {}, form((0, 1)), form((0, 2)), form((1, 4), (2, 3))]
    check_ce(D)
    for i in range(1 << len(D)):
        v = {i: 1}
        need(not diff(D, diff(D, v)), "CE square nonzero on monomial")
        for j in range(1 << len(D)):
            w = {j: 1}
            verify_local_product(D, v, w, diff(D, wedge(v, w)))
    for counts in ((4, 3), (2, 2, 2), (2, 1, 2, 3)):
        weights = [i for i, n in enumerate(counts, 1) for _ in range(n)]
        need(euler_by_masks(weights) == polynomial(*counts), "weight Euler signs")


def negative_controls():
    q = form((0, 1))
    heis = [{}, {}, q]
    A = [{}, {}, {}, q]
    wrong = form((2, 3))
    empty = [{}, {}, {}, {}]
    controls = [
        ("linear_CE_boundary", "generator differential has wrong degree",
         check_ce, ([{}, {1: 1}],)),
        ("nonexistent_CE_direction", "exterior index out of range",
         check_ce, ([{}, {}, form((0, 4))],)),
        ("non_nilpotent_self_bracket", "nilpotent basis order violated",
         check_ce, ([{}, q],)),
        ("uncancelled_Jacobi_triple", "Jacobi identity failed", check_ce, (A + [wrong],)),
        ("symmetric_wedge_input", "unordered pair in two-form", form, ((1, 1),)),
        ("wrong_Leibniz_minus", "graded Leibniz rule broken", verify_local_product,
         (A, {4: 1}, {8: 1}, {7: 1})),
        ("base_moving_in_Koszul_split", "base of two-step split is not closed",
         betti, (heis, 2, 3)),
        ("third_layer_called_quadratic", "two-step split not preserved",
         betti, (heis + [form((0, 2))], 2, 2)),
        ("omitted_weight_component", "weight vector length mismatch",
         weight_check, (heis, (1, 1))),
        ("zero_generator_weight", "nonpositive weight", weight_check, (heis, (0, 1, 1))),
        ("mixed_weight_assumed_graded", "inhomogeneous differential", weight_check,
         ([{}, {}, {}, {}, q, form((0, 4), (2, 3))], (1, 1, 1, 1, 2, 3))),
        ("rank_vector_missing_map", "cochain rank count mismatch",
         betti_from_ranks, (3, (0, 1))),
        ("negative_boundary_dimension", "negative differential rank",
         betti_from_ranks, (3, (0, -1, 0))),
        ("overlapping_images", "image exceeds cycle space",
         betti_from_ranks, (4, (0, 4, 4, 0))),
        ("differentiated_unit", "unit lost in CE cohomology",
         betti_from_ranks, (3, (1, 1, 0))),
        ("nonunimodular_volume", "CE volume lost",
         betti_from_ranks, (3, (0, 1, 1))),
        ("asymmetric_Lie_Betti", "CE duality broken",
         betti_from_ranks, (5, (0, 1, 0, 0, 0))),
        ("three_Chern_classes_only", "expected four characteristic forms",
         torus_pages, (A, empty[:3])),
        ("fibre_generator_in_Chern_class", "characteristic form outside base degree two",
         torus_pages, (A, [form((0, 4))] + empty[:3])),
        ("noncycle_Chern_class", "characteristic form not closed",
         torus_pages, (A, [wrong] + empty[:3])),
        ("exterior_page_factor_missing", "invalid first page size", page_check, (30, 20, 16, 4)),
        ("negative_vertical_rank", "first differential increases dimension",
         page_check, (32, 34, 16, 4)),
        ("unpaired_first_cancellation", "odd first-page loss", page_check, (32, 31, 16, 4)),
        ("new_classes_on_later_page", "higher differential increases dimension",
         page_check, (32, 20, 22, 4)),
        ("unpaired_higher_cancellation", "odd higher-page loss", page_check, (32, 20, 19, 4)),
        ("inadmissible_four_torus_fibre", "torus lower bound violated", page_check, (32, 20, 14, 4)),
        ("unequal_free_parities", "unequal generic parity ranks", check_rank_pair, (7, 6, 4, 3)),
        ("generic_homology_survives", "generic periodic complex not exact",
         check_rank_pair, (7, 7, 3, 3)),
        ("missing_unit_summand", "missing bottom cycle line", check_summands, (3, 4, 0, 2)),
        ("top_bottom_identified", "missing independent top line", check_summands, (4, 3, 1, 0)),
        ("line_with_second_cohomology", "even kernel would split", check_summands, (3, 4, 2, 0)),
        ("line_with_first_cohomology", "odd kernel would split", check_summands, (4, 3, 1, 2)),
        ("odd_plane_determinant", "wrong determinant parity", shifted_pair, (11, 1, 5, 0, 3)),
        ("wrong_residue_monomial", "incorrect Cech trace degree", shifted_pair, (10, 1, 3, 0, 1)),
        ("first_shift_reversed", "first connecting shift lost", shifted_pair, (10, -1, 4, 0, 2)),
        ("second_shift_halved", "second connecting shift lost", shifted_pair, (10, 1, 3, 0, 2)),
        ("unit_pivot_survives", "constant entry in minimal model", check_minimal, (2, 3, 0)),
        ("odd_variable_in_base", "odd polynomial degree", check_minimal, (2, 0, 3)),
        ("inhomogeneous_chain_entry", "differential is not degree one", check_minimal, (3, 1, 4)),
        ("even_top_under_plane_duality", "product pairing has wrong parity",
         check_dual_top, (4, 8, 2, 2)),
        ("top_corner_lost", "fibre top degree mismatch", check_dual_top, (5, 7, 2, 2)),
        ("top_projection_wrong_parity", "odd top failed to split even kernel",
         check_dual_top, (5, 9, 1, 2)),
        ("odd_symplectic_dimension", "odd skew rank", check_dual_top, (5, 9, 2, 3)),
        ("determinant_in_place_of_trace", "incorrect plane trace", plane, ((2, 1, 0, 3), 6)),
        ("unaveraged_shear", "symplectic adjoint mismatch", check_self_adjoint, ((1, 1, 0, 1),)),
        ("symmetric_in_place_of_skew", "form is not alternating", check_form, (((0, 1), (1, 0)),)),
        ("degenerate_skew_form", "skew form has a radical", check_form, (((0, 0), (0, 0)),)),
        ("missing_first_extension_line", "first extension rank mismatch",
         check_extension, (2, 2, 3, 3)),
        ("dual_extension_no_quotient", "second extension rank mismatch",
         check_extension, (2, 3, 3, 3)),
        ("lost_presenting_section", "wrong presentation count from split bundle",
         check_extension, (2, 3, 4, 3)),
        ("nonfinite_monomial_quotient", "missing parameter in finite quotient",
         check_ci, ((1, 2, 3), 3)),
        ("acyclic_base", "unit ideal in fibre model", check_ci, ((1, 0, 2, 2), 3)),
        ("even_generator_as_exterior_line", "exterior lift needs odd generator",
         check_ci, ((1, 1, 1, 1), 4)),
    ]
    names = set()
    for name, reason, validator, args in controls:
        need(name not in names, "duplicate control name")
        names.add(name)
        try:
            validator(*args)
        except RuntimeError as error:
            need(type(error) is RuntimeError and error.args == (reason,), "wrong failure for " + name)
        else:
            raise RuntimeError("undetected control " + name)
    need(len(names) >= 35, "insufficient semantic controls")
    print("Named semantic negative controls", len(names))


def main():
    verify_ce_signs()
    bundle_tests()
    certify_ranges()
    lie_tests()
    two_step_tests()
    negative_controls()
    print("PASS")


if __name__ == "__main__":
    main()
