#!/usr/bin/env python3
"""Exact finite checks of clock-free adaptive MPC. Python 3.8+, standard library.

Qian Peng and Peiwei Wu, v1.1.0. Run with python3 -I -B verify.py.
The tests enumerate small schedules, classical probability laws and operator
examples. They use no input files or network. They do not prove the general
security, composition or impossibility results in the accompanying paper.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb


def require(truth, detail):
    if not truth:
        raise AssertionError(detail)


def bits(n):
    return product((0, 1), repeat=n)


def parity(seq):
    return sum(seq) & 1


def dot(x, y):
    return parity(a & b for a, b in zip(x, y))


def same_law(left, right):
    """Allow two enumerations to use different numbers of fair bits."""
    a, b = sum(left.values()), sum(right.values())
    assert a and b and left.keys() == right.keys()
    assert all(left[key] * b == right[key] * a for key in left)


def matmul(a, b):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*b)]
            for row in a]


def transpose(a):
    return [list(r) for r in zip(*a)]


def matrix_diff(a, b):
    return [[x - y for x, y in zip(r, s)] for r, s in zip(a, b)]


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def scale(t, a):
    return [[t * x for x in row] for row in a]


def check_pad_fibers():
    # Compute the collision probability without assuming universality.
    for data in bits(4):
        X = (data[:2], data[2:])
        images = [tuple(dot(row, v) for row in X) for v in bits(2)]
        size = len(set(images))
        collisions = 0
        for u in images:
            for r in bits(4):
                collisions += (dot(r[:2], u) == dot(r[2:], u) == 0)
        assert F(collisions, 64) == F(1, 4) + F(3, 4 * size)
    # Retaining an independent suffix does not identify the spent segment.
    for msg in range(4):
        assert Counter((k ^ msg, tail) for k in range(4) for tail in range(4)) == (
            Counter(product(range(4), repeat=2)))


class InvalidOrder(Exception):
    pass


def explore(k, phases, early=False, no_final_wait=False):
    """Concrete first-winner channels, including post-corruption genuine races.

    PCs count executed actions, even PCs send and odd PCs lock. Posts are
    reconstructed from all PCs, including each frozen PC of a lost sender.
    'cut' counts actual installations, independent of the minimum current PC.
    """
    players = tuple(range(k))
    final = 2 * phases
    slots = []
    for r in range(phases + 1):
        for i, j in permutations(players, 2):
            if r < phases or i < j:
                slots.append((i, j, r))
    require(len(slots) == (2 * phases + 1) * comb(k, 2), "network size")
    rx = [0] * k
    tx = [0] * k
    need = [[0] * (final + 1) for _ in players]
    sent = [[0] * (final + 2) for _ in players]
    by_phase = [0] * (phases + 1)
    for n, (i, j, r) in enumerate(slots):
        b = 1 << n
        rx[j] |= b
        tx[i] |= b
        by_phase[r] |= b
        if r < phases or not no_final_wait:
            need[j][2 * r + int(i > j)] |= b
        post_pc = 2 * r + int(i > j and not early)
        for pc in range(post_pc + 1, final + 2):
            sent[i][pc] |= b
    live_masks = {}
    for mask in range(1, 1 << k):
        live = tuple(i for i in players if (mask >> i) & 1)
        live_masks[mask] = (live, sum(rx[i] for i in live),
                            sum(tx[i] for i in players if i not in live))
    root = ((0,) * k, (1 << k) - 1, 0, 0, 0)
    seen = {root}
    todo = [root]
    installs = races = conflict = completed = preposts = partial = 0
    while todo:
        pc, mask, full, forged, cut = todo.pop()
        live, readable, faulty = live_masks[mask]
        available = sum(sent[i][pc[i]] for i in players)
        require(not (forged & ~faulty) and not (forged & ~full), "forged identity")
        require(not (full & ~forged & ~available), "unposted genuine")
        require(not (full & ~readable), "dead inbox")
        for r in range(cut):
            require(not (by_phase[r] & readable & ~full), "changed installed inbox")
        done = tuple(i for i in live if pc[i] == final + 1)
        if 0 < len(done) < len(live):
            partial += 1
        require(all(pc[j] == final + 1 for i in done for j in live if j < i),
                "invalid terminal mask")
        nxt = []
        for i in live:
            a = pc[i]
            if a > final or need[i][a] & ~full:
                continue
            if any(pc[j] < a for j in live):
                raise InvalidOrder("missing lock or send")
            if a % 2 == 0 and any(pc[j] <= a for j in live if j < i):
                raise InvalidOrder("ascending order")
            if a % 2:
                require(not (by_phase[a // 2] & rx[i] & ~full), "incomplete lock")
            newcut = cut
            if a % 2 == 0 and a // 2 > cut:
                require(a // 2 == cut + 1, "skipped installation")
                required = by_phase[cut] & readable
                require(not (required & ~full), "premature installation")
                require(not (required & forged & ~faulty), "wrong honest payload")
                installs += 1
                newcut += 1
                for sender in players:
                    fields = tx[sender] & required
                    if (fields and pc[sender] > 2 * cut and fields & forged
                            and fields & ~forged):
                        conflict += 1
            after = pc[:i] + (a + 1,) + pc[i + 1:]
            nxt.append((after, mask, full, forged, newcut))
        for is_fake, eligible in ((False, available), (True, faulty)):
            pending = eligible & readable & ~full
            while pending:
                b = pending & -pending
                pending ^= b
                if is_fake and b & available:
                    races += 1
                if is_fake and phases > 1 and b & by_phase[1] and max(pc) < 2:
                    preposts += 1
                nxt.append((pc, mask, full | b, forged | (b if is_fake else 0), cut))
        if not nxt and len(live) == k:
            require(min(pc) == final + 1, "honest deadlock")
            completed += 1
        if len(live) > 1:
            for i in live:
                # The sender's already posted packets remain in 'available'.
                nxt.append((pc, mask ^ (1 << i), full & ~rx[i], forged & ~rx[i], cut))
        for state in nxt:
            if state not in seen:
                seen.add(state)
                todo.append(state)
    require(completed == 1 and min(partial, installs, conflict, races) > 0, "coverage")
    require(phases < 2 or preposts, "preposts")
    print("wrapper", (k, phases), "states", len(seen), "installations", installs,
          "post-send splits", conflict, "partial final cuts", partial)
    return len(seen)


def scheduling():
    total = sum(explore(k, r) for k, r in ((3, 1), (3, 2), (3, 3), (4, 1)))
    for early, no_final in ((True, False), (False, True)):
        try:
            explore(3, 1, early, no_final)
        except InvalidOrder:
            continue
        raise AssertionError("mutant should violate order")
    print("reachable wrapper states", total, "rejected mutants", 2)


def subsets(s, nonempty=False):
    for size in range(int(nonempty), len(s) + 1):
        yield from combinations(s, size)


def maps(s, alphabet):
    for entries in product(alphabet, repeat=len(s)):
        yield dict(zip(s, entries))


def echoes_and_guards():
    """Branch on the surviving set after each installation. Sender 0 originally sent 0."""
    parties = (0, 1, 2)
    alphabet = (0, 1, None)
    cases = changed = mixed = 0
    for h0 in subsets(parties, True):
        first = [{i: 0 for i in h0}] if 0 in h0 else maps(h0, alphabet)
        for speaker in first:
            for h1 in subsets(h0, True):
                mutable = [(i, j) for i in parties if i not in h1 for j in h1]
                for replacements in maps(mutable, alphabet):
                    installed = {(i, j): speaker[i] if i in h1 else replacements[i, j]
                                 for i in parties for j in h1}
                    ok = [j for j in h1 if speaker[j] is not None and
                          all(installed[i, j] == speaker[j] for i in parties)]
                    require(len({speaker[j] for j in ok}) <= 1, "surviving echoes")
                    if 0 in h0:
                        require(all(speaker[j] == 0 for j in ok), "honest source")
                    changed += int(any(speaker[j] == 1 for j in ok))
                    mixed += int(0 < len(ok) < len(h1))
                    cases += 1
    require(changed and mixed, "late echo coverage")
    guards = 0
    for h in subsets(parties, True):
        for ready in maps(h, (False, True)):
            for external in maps(h, (False, True)):
                active = {j for j in h if external[j] and all(ready.values())}
                require(not active or all(ready.values()), "guard safety")
                for later in subsets(h, True):
                    can_act = all(j in active for j in later)
                    if can_act:
                        require(set(later) <= active, "failure resurrected")
                    else:
                        require(any(j not in active for j in later), "no NO witness")
                    guards += 1
    print("echo installations", cases, "altered accepts", changed,
          "split acceptance", mixed, "guard/loss cases", guards)


def check_tag_offsets():
    for x in (0, 1):
        actual = Counter()
        for p, d, v in bits(3):
            e = x ^ v
            tag = p ^ (d & v)
            pair = (p ^ (e & d), p ^ ((1 ^ e) & d))
            assert tag == pair[x]
            actual[e, pair, tag] += 1
        expected = Counter((e, (a, b), (a, b)[x]) for e, a, b in bits(3))
        assert actual == expected
    for v, t, e in bits(3):
        tables = []
        for d in (0, 1):
            p = t ^ (v & d)
            tables.append([p ^ (d & (j ^ e)) for j in (0, 1)])
        x = v ^ e
        assert {r[x] for r in tables} == {t}
        assert {r[1-x] for r in tables} == {0, 1}
    for m in range(1, 9):
        for choices in bits(m):
            majority = int(sum(choices) * 2 > m)
            unseen = sum(x == majority for x in choices)
            assert unseen >= (m + 1) // 2


def check_split_exposure():
    for length in range(1, 6):
        observations = {}
        for cells in bits(length):
            claim = parity(cells)
            actual, sim = Counter(), Counter()
            for left in bits(length):
                right = tuple(x ^ y for x, y in zip(cells, left))
                sums = (parity(left), parity(right))
                side = sums[0] ^ claim
                reveal = (left, right)[side]
                actual[sums, side, reveal, left, right] += 1
            for first in (0, 1):
                sums = (first, first ^ claim)
                side = first ^ claim
                for prefix in bits(length-1):
                    seen = prefix + (parity(prefix) ^ sums[side],)
                    other = tuple(x ^ y for x, y in zip(seen, cells))
                    left, right = (other, seen) if side else (seen, other)
                    sim[sums, side, seen, left, right] += 1
            assert actual == sim
            view = Counter(key[:3] for key in actual)
            assert observations.setdefault(claim, view) == view
    for n in range(1, 5):
        for counts in product(range(5), repeat=n):
            q = F(1)
            for c in counts:
                q *= 1 - 2 * F(c, 7)
            assert (1+q)/2 >= F(3, 7)


def check_registration_and_local_product():
    for x, y, a, b in bits(4):
        passing = [c for c in (0, 1) if a ^ (c & x) == b ^ (c & y)]
        if x != y:
            assert len(passing) == 1
    for a, b, f, u, w, g in bits(6):
        A, B = a ^ u, b ^ w
        lhs = f ^ g ^ (B & u) ^ (A & w) ^ (A & B)
        assert lhs == f ^ g ^ (a & b) ^ (u & w)
        assert not (g == u*w and lhs == 0 and f != a*b)
    for challenge in range(2):
        visible = []
        for a, b in bits(2):
            visible.append(Counter((u, w, u*w) if not challenge
                                   else (a ^ u, b ^ w, 0) for u, w in bits(2)))
        assert all(v == visible[0] for v in visible)


def check_candidate_tests():
    for p, d, a, b in bits(4):
        # With the T owner honest, m(v)=p+dv and a+bv is the declaration.
        if (p, d) != (a, b):
            count = sum(flag and (p ^ (d & v)) != (a ^ (b & v))
                        for flag, v in bits(2))
            assert count >= 1
        # With the S owner honest, fixed old choice/return and fresh slope.
        j, w, v, t = p, d, a, b
        if (j, w) != (v, t):
            count = sum(flag and (w ^ ((j ^ v) & slope)) != t
                        for flag, slope in bits(2))
            assert count >= 1
    for adversary in bits(4):
        flags = Counter(tuple(a ^ b for a, b in zip(adversary, other))
                        for other in bits(4))
        assert len(flags) == 16 and set(flags.values()) == {1}
        for errors in bits(4):
            survivors = sum(all(not (x and y) for x, y in zip(f, errors))
                            for f in flags)
            assert survivors == 2 ** (4-sum(errors))
    for n in range(1, 6):
        mass = sum(all(not (x and y) for x, y in zip(z[:n], z[n:]))
                   for z in bits(2*n))
        assert F(mass, 4**n) == F(3, 4)**n


def comparison(a, b):
    p, d, v, t = a
    q, e, w, u = b
    D, G = d ^ e, v ^ w
    return D, G, p ^ q ^ (G & d), t ^ u ^ (D & w)


def check_candidates_and_blocks():
    for x in bits(8):
        a, b = x[:4], x[4:]
        _, _, p, q = comparison(a, b)
        err = lambda z: z[0] ^ z[3] ^ (z[1] & z[2])
        assert p ^ q == err(a) ^ err(b)
    for p, d, v in bits(3):
        first = (p, d, v, p ^ (d & v))
        hist = Counter(comparison(first, (q, e, w, q ^ (e & w)))
                       for q, e, w in bits(3))
        assert hist == Counter((a, b, c, c) for a, b, c in bits(3))
    for p, d, q, e in bits(4):
        for side in range(2):
            hist = defaultdict(Counter)
            for v, w in bits(2):
                if side == 0:
                    a, b = (p, d, v, p ^ (d & v)), (q, e, w, q ^ (e & w))
                else:
                    a, b = (p ^ (v & d), v, d, p), (q ^ (w & e), w, e, q)
                hist[comparison(a, b)][v] += 1
            assert all(x == Counter((0, 1)) for x in hist.values())


def check_product_exposures():
    # All prefixes and both orders, with full two-sided data returned for
    # the comparison. The same test marginalizes to one exposure.
    for x, y in bits(2):
        for prefix in range(3):
            real = Counter()
            for p, d, v in bits(3):
                t = p ^ (d & v)
                A, B = x ^ d, y ^ v
                left, right = p ^ (B & d) ^ (A & B), t ^ (A & v)
                assert left ^ right == x * y
                real[(A, B)[:prefix], (p, d), (v, t)] += 1
            for order in range(2):
                ideal = Counter()
                for visible in bits(prefix):
                    for coins in bits(3 - prefix):
                        unused = iter(coins)
                        d = visible[0] ^ x if prefix >= 1 else next(unused)
                        v = visible[1] ^ y if prefix == 2 else next(unused)
                        first = next(unused)
                        if order:
                            t, p = first, first ^ (v & d)
                        else:
                            p, t = first, first ^ (v & d)
                        ideal[visible, (p, d), (v, t)] += 1
                assert real == ideal
        for v, t in bits(2):
            assert Counter(x ^ d for d in (0, 1)) == Counter((0, 1))
            for A in (0, 1):
                d = A ^ x
                p = t ^ (v & d)
                assert p ^ t == d * v


def edge(i, j):
    return (min(i, j), max(i, j))


def incidence(i, pads):
    return parity(v for pair, v in pads.items() if i in pair)


def actual_vector(shares, pads, recipient, mask):
    return tuple(x ^ incidence(i, pads) ^ ((i == recipient) & mask)
                 for i, x in enumerate(shares))


def check_incidence_counts():
    for m in range(1, 6):
        edges = list(combinations(range(m), 2))
        hist = Counter()
        for data in bits(len(edges)):
            pads = dict(zip(edges, data))
            hist[tuple(incidence(i, pads) for i in range(m))] += 1
        assert len(hist) == 2**(m-1)
        assert all(parity(z) == 0 and c == 2**((m-1)*(m-2)//2)
                   for z, c in hist.items())
        for r in range(m):
            full = Counter()
            for z, size in hist.items():
                for rho in (0, 1):
                    full[tuple(x ^ ((i == r) & rho) for i, x in enumerate(z))] += size
            assert len(full) == 2**m and len(set(full.values())) == 1


def extend(i, others, pads, share, zi, rho_here, free):
    # Implements the report rule using just this share, earlier pads and
    # the current report's private mask. No other share is an argument.
    assert others and len(free) == len(others)-1
    ans = pads.copy()
    for j, value in zip(others, free):
        ans[edge(i, j)] = value
    ans[edge(i, others[-1])] = zi ^ share ^ rho_here ^ incidence(i, ans)
    return ans


def check_output_reports():
    # All nonempty surviving sets for k=3. Include old corruptions and all
    # legal subsequent orders through one honest party. Fix mixed pads.
    vertices = range(3)
    edges = list(combinations(vertices, 2))
    for mark in range(1, 8):
        H = [i for i in vertices if mark >> i & 1]
        D = [i for i in vertices if i not in H]
        hidden = list(combinations(H, 2))
        fixed = {e: (index + mark) & 1 for index, e in enumerate(edges)
                 if e not in hidden}
        for shares in bits(3):
            for r in vertices:
                for known_rho in ((None,) if r in H else (0, 1)):
                    real = Counter()
                    for fresh in bits(len(hidden)):
                        pads = dict(fixed)
                        pads.update(zip(hidden, fresh))
                        for rho in ((0, 1) if r in H else (known_rho,)):
                            z = actual_vector(shares, pads, r, rho)
                            assert parity(z) ^ rho == parity(shares)
                            real[z, tuple(sorted(pads.items())), rho] += 1
                    for order in permutations(H):
                        sim = Counter()
                        for chosen in bits(len(H) - int(r in D)):
                            z = [None] * 3
                            for i in D:
                                z[i] = shares[i] ^ incidence(i, fixed)
                                if i == r:
                                    z[i] ^= known_rho
                            for i, zi in zip(H, chosen):
                                z[i] = zi
                            if r in D:
                                z[H[-1]] = parity(shares) ^ known_rho ^ parity(
                                    x for x in z if x is not None)
                            # For the comparison include the inferred mask even
                            # if it belongs to the last vertex before its optional report.
                            rho = parity(shares) ^ parity(z)
                            if r in D:
                                assert known_rho == rho
                            count = (len(H)-1)*(len(H)-2)//2
                            for tape in bits(count):
                                pos = 0
                                pads = fixed
                                for step, i in enumerate(order[:-1]):
                                    others = order[step+1:]
                                    n = len(others)-1
                                    pads = extend(i, others, pads, shares[i], z[i],
                                                  rho if r == i else 0, tape[pos:pos+n])
                                    pos += n
                                assert pos == len(tape)
                                # Optional last exposure, section 8.6. No free
                                # neighbor remains and its equation is forced.
                                last = order[-1]
                                assert len(pads) == len(edges)
                                assert z[last] == (shares[last] ^ incidence(last, pads)
                                                   ^ (rho if last == r else 0))
                                sim[tuple(z), tuple(sorted(pads.items())), rho] += 1
                        same_law(real, sim)


def check_joint_gate_delivery():
    # Three-party kernel. Party 0 owns x, party 1 owns y. Compare one real
    # product and one delivery against the adaptive sampler at every order.
    # Each experiment records the public transcript and two full reports.
    edges = list(combinations(range(3), 2))

    def record(header, base, z, pads, rho, r, order):
        reports = tuple((i, base[i],
                         tuple(pads[e] for e in edges if i in e),
                         rho if i == r else None) for i in order[:2])
        return header, z, reports

    for x, y in bits(2):
        for r in range(3):
            for order in permutations(range(3)):
                real, sim = Counter(), Counter()
                for rx, ry, p, d, v, e01, e02, e12, rho in bits(9):
                    t = p ^ (d & v)
                    A, B = x ^ d, y ^ v
                    w = (p ^ B*d ^ A*B, t ^ A*v, 0)
                    pads = dict(zip(edges, (e01, e02, e12)))
                    z = actual_vector(w, pads, r, rho)
                    base = ((x, rx, p, d), (y, ry, v, t), ())
                    head = (x ^ rx, y ^ ry, A, B)
                    real[record(head, base, z, pads, rho, r, order)] += 1
                for ex, ey, A, B, first, z0, z1, z2, fresh in bits(9):
                    z = (z0, z1, z2)
                    pads, base = {}, {}
                    p, d, v, t = None, None, None, None
                    rho = None
                    for step, i in enumerate(order[:2]):
                        if i == 0:
                            d = A ^ x
                            p = first if t is None else t ^ (d & v)
                            w = p ^ B*d ^ A*B
                            base[i] = (x, x ^ ex, p, d)
                        elif i == 1:
                            v = B ^ y
                            t = first if p is None else p ^ (v & d)
                            w = t ^ A*v
                            base[i] = (y, y ^ ey, v, t)
                        else:
                            w = 0
                            base[i] = ()
                        if i == r:
                            rho = parity(z) ^ (x & y)
                        pads = extend(i, order[step+1:], pads, w, z[i],
                                      rho if i == r else 0, (fresh,) if step == 0 else ())
                    head = (ex, ey, A, B)
                    sim[record(head, base, z, pads, rho, r, order)] += 1
                assert real == sim
                # Project to a history-dependent second corruption and stop.
                def select(hist):
                    return Counter({key: mass for key, mass in hist.items()
                                    if key[1][0] == (key[2][0][2][0] ^ key[0][2])})
                assert select(real) == select(sim)


def check_preoutput_exposure():
    # Initial exposure before any output message. The second exposure is
    # chosen as a function of the first report and a public output prefix.
    edges = list(combinations(range(3), 2))
    for shares in bits(3):
        for r, early in product(range(3), repeat=2):
            peers = [j for j in range(3) if j != early]
            def record(z, pads, rho):
                row = tuple(pads[edge(early, j)] for j in peers)
                second = peers[row[0] ^ z[0]]
                other = tuple(pads[e] for e in edges if second in e)
                return (row, rho if early == r else None, z, second, other,
                        rho if second == r else None)

            real, sim = Counter(), Counter()
            for tape in bits(4):
                pads, mask = dict(zip(edges, tape)), tape[-1]
                z = actual_vector(shares, pads, r, mask)
                real[record(z, pads, mask)] += 1
                # Reveal both incident pads before preparing any vector.
                t0, t1, bit, free = tape
                old = {edge(early, j): x for j, x in zip(peers, (t0, t1))}
                vec = [None]*3
                vec[early] = shares[early] ^ t0 ^ t1
                if r == early:
                    mask = bit
                    vec[early] ^= mask
                    vec[peers[0]] = free
                    vec[peers[1]] = parity(shares) ^ mask ^ vec[early] ^ free
                else:
                    mask = None
                    vec[peers[0]], vec[peers[1]] = bit, free
                second = peers[t0 ^ vec[0]]
                if second == r:
                    mask = parity(shares) ^ parity(vec)
                left = [j for j in peers if j != second]
                full = extend(second, left, old, shares[second], vec[second],
                              mask if second == r else 0, ())
                sim[record(tuple(vec), full, mask)] += 1
            assert real == sim


def check_dependent_gates():
    # The second reversed term takes a share of the first as its own input.
    # Compare both first-exposure choices after every possible mask prefix.
    for x, y in bits(2):
        full = Counter()
        for p, d, v, q, e, w in bits(6):
            t, u = p ^ d*v, q ^ e*w
            A, B = x ^ d, y ^ v
            left, right = p ^ B*d ^ A*B, t ^ A*v
            C, D = right ^ e, left ^ w
            assert (q ^ D*e ^ C*D ^ u ^ C*w) == (right & left)
            full[(A, B, C, D), (p, d, w, u), (v, t, q, e)] += 1
        for cut in range(5):
            prefix = Counter()
            for (public, side0, side1), amount in full.items():
                prefix[public[:cut], side0, side1] += amount
            for first in (0, 1):
                sim = Counter()
                for pub in bits(cut):
                    for tape in bits(6-cut):
                        free = iter(tape)
                        if first == 0:
                            p = next(free)
                            d = pub[0] ^ x if cut >= 1 else next(free)
                            w = (pub[3] ^ p ^ pub[1]*d ^ pub[0]*pub[1]
                                 if cut == 4 else next(free))
                            u = next(free)
                            v = pub[1] ^ y if cut >= 2 else next(free)
                            t = p ^ d*v
                            e = pub[2] ^ t ^ pub[0]*v if cut >= 3 else next(free)
                            q = u ^ e*w
                        else:
                            t = next(free)
                            v = pub[1] ^ y if cut >= 2 else next(free)
                            e = pub[2] ^ t ^ pub[0]*v if cut >= 3 else next(free)
                            q = next(free)
                            d = pub[0] ^ x if cut >= 1 else next(free)
                            p = t ^ d*v
                            w = (pub[3] ^ p ^ pub[1]*d ^ pub[0]*pub[1]
                                 if cut == 4 else next(free))
                            u = q ^ e*w
                        assert next(free, None) is None
                        sim[pub, (p, d, w, u), (v, t, q, e)] += 1
                assert prefix == sim


def check_interrupted_proof():
    # Two split pairs per variable for two variables. Use the first pair for
    # a claim and leave the second pair unspent. Keep both sides' offsets.
    for x, y, challenge in bits(3):
        cells = (x, y, x, y)
        for splits in bits(4):
            right = tuple(r ^ c for r, c in zip(splits, cells))
            before = (splits, right)
            for free in bits(2):
                moved = (splits[0] ^ challenge, splits[1] ^ challenge) + free
                other = tuple(r ^ c ^ 1 for r, c in zip(moved, cells))
                after = (moved, other)
                assert before[challenge][:2] == after[challenge][:2]
                for old, new in zip(before, after):
                    assert parity(old[:2]) == parity(new[:2])
                    # Exhaust both arbitrary old choices and both tags of
                    # every possible effective sender pair, one slot at a time.
                    for previous, following in zip(old, new):
                        for v, p, d in bits(3):
                            offset = previous ^ v
                            new_v = offset ^ following
                            entries = tuple(p ^ (d & (offset ^ j)) for j in (0, 1))
                            for xi in (0, 1):
                                old_tag, new_tag = p ^ (d & v) ^ xi, p ^ (d & new_v) ^ xi
                                assert entries[previous] ^ old_tag == xi
                                assert entries[following] ^ new_tag == xi
                                if previous == following:
                                    assert old_tag == new_tag
                            assert new_v ^ following == offset


def kron(a, b):
    return [[x * y for x in row for y in r] for row in a for r in b]


def check_magic_square():
    x = [[0, 1], [1, 0]]
    z = [[1, 0], [0, -1]]
    xz = matmul(x, z)
    row = [[kron(x, eye(2)), kron(eye(2), x), kron(x, x)],
           [kron(eye(2), z), kron(z, eye(2)), kron(z, z)],
           [kron(x, z), kron(z, x), scale(-1, kron(xz, xz))]]
    for line, sign in zip(row + transpose(row), (1, 1, 1, 1, 1, -1)):
        out = eye(4)
        for a in line:
            assert transpose(a) == a and matmul(a, a) == eye(4)
            for b in line:
                assert matmul(a, b) == matmul(b, a)
            out = matmul(out, a)
        assert out == scale(sign, eye(4))
    # For every ordered triple of questions, maximize compatibility over
    # the full list of three legal column answers, allowing repeats.
    legal = [[w for w in bits(3) if parity(w) == p] for p in (0, 1)]
    probs = []
    for ys in product(range(3), repeat=3):
        best = 0
        for cols in product(*(legal[int(y == 2)] for y in ys)):
            allowed = sum(any(all(a[y] == b[i] for b, y in zip(cols, ys))
                              for a in legal[0]) for i in range(3))
            best = max(best, allowed)
        assert best == 3 - (len(set(ys)) == 3)
        probs.append(F(best, 3))
    assert sum(probs)/27 == F(25, 27)
    for line in legal:
        for a, b in permutations(line, 2):
            assert sum(x == y for x, y in zip(a, b)) == 1
    assert F(25, 27)**16 < F(1, 2)
    assert F(1, 48) - F(1, 128) > F(1, 4096)
    assert F(14+2, 4096) == F(1, 256)


def check_standard_form_moments():
    # K(X,X) = tr(S X S X*) / tr(S^2) on a finite standard form.
    # Noncommuting second-site effects, products in both orders.
    def add(ms):
        return [[sum(c) for c in zip(*r)] for r in zip(*ms)]

    def tr(a):
        return sum(row[i] for i, row in enumerate(a))

    def proj(a, b):
        return scale(F(1, a*a+b*b), [[a*a, a*b], [a*b, b*b]])

    def pair(a, b):
        e = proj(a, b)
        return e, matrix_diff(eye(2), e)

    # Positive definite S with non-product eigenvectors.
    S = [[3, 0, 0, 1], [0, 2, 0, 0], [0, 0, 2, 0], [1, 0, 0, 3]]
    S2 = matmul(S, S)

    def kval(op):
        u = matmul(S, op)
        return F(tr(matmul(u, matmul(S, transpose(op)))), tr(S2))

    def bound(op):
        h = add([matmul(op, transpose(op)), matmul(transpose(op), op)])
        return F(tr(matmul(S2, h)), 2*tr(S2))

    P = [kron(z, eye(2)) for z in pair(3, 4)]
    Q = [[kron(eye(2), z) for z in pair(a, b)]
         for a, b in ((1, 0), (1, 1), (3, 4))]
    assert matmul(Q[0][0], Q[1][0]) != matmul(Q[1][0], Q[0][0])
    diagonal = sum(kval(matmul(p, q[i])) for i, p in enumerate(P) for q in Q)/3
    cube = F(0)
    for ys in product(range(3), repeat=3):
        weight = 0
        for bs in bits(3):
            op = eye(4)
            for y, b in zip(ys, bs):
                op = matmul(op, Q[y][b])
            vals = [kval(matmul(p, op)) for p in P]
            assert min(vals) >= 0 and sum(vals) <= bound(op)
            weight += bound(op)
            if len(set(bs)) == 1:
                cube += vals[bs[0]]/27
        assert weight == 1
    assert 0 < diagonal**3 <= cube <= 1


def check_pad_sizes():
    for k, lam, B in product((3, 5, 14), (1, 2, 32, 256), (1, 7, 10303)):
        E = k*(k-1)//2
        security = lam
        lam += 2*k+4
        assert 4*3**k <= 2**(lam-security)
        r = B + 2*lam + 6
        j0 = E * (8*lam + 32)
        s = 32768 * (2*r + E*(B+1) + j0 + B + 2*lam + 10)
        n = s*s
        j1 = E*(B+1)*s
        assert 1 <= r <= s and n % 8192 == 0
        assert 2*s*r + j0 + j1 + 1 - n//8192 <= -r
        assert -2 + B + 1 - r <= -2*lam
    # Exhaust the 2 by 2 rank counts used for the two independent images.
    hist = Counter()
    for a, b, c, d in bits(4):
        rank = int(a | b | c | d) + int((a*d) ^ (b*c))
        hist[rank] += 1
        null = sum(((a*x ^ b*y) | (c*x ^ d*y)) == 0 for x, y in bits(2))
        assert null == 2**(2-rank)
    assert hist == {0: 1, 1: 9, 2: 6}


# Small fields with the low-order bit as the projection onto coefficient 1.
def gf_mul(a, b, poly):
    order = 1 << (poly.bit_length()-1)
    out = 0
    while b:
        if b & 1:
            out ^= a
        b >>= 1
        a <<= 1
        if a & order:
            a ^= poly
    return out


def field_sharings(k, poly):
    q = 1 << (poly.bit_length()-1)
    degree = (k-1)//2
    pos = range(1, k+1)
    assert k < q
    mul = lambda a, b: gf_mul(a, b, poly)
    weights = []
    for i in pos:
        top = bot = 1
        for j in pos:
            if j != i:
                top = mul(top, j)
                bot = mul(bot, i ^ j)
        weights.append(next(w for w in range(q) if mul(bot, w) == top))

    def eval_share(secret, coeff, i):
        ans = 0
        for a in reversed((secret,) + coeff):
            ans = mul(ans, i) ^ a
        return ans

    def local(i, d, v):
        return mul(weights[i], mul(d, v)) & 1

    share = [(secret, tuple(eval_share(secret, coeff, i) for i in pos))
             for secret in (0, 1) for coeff in product(range(q), repeat=degree)]
    return share, local


def check_threshold_sharing():
    for k, poly in ((3, 7), (4, 11), (5, 11)):
        share, local = field_sharings(k, poly)
        t = (k-1)//2
        for count in range(t+2):
            for C in combinations(range(k), count):
                views = [Counter(tuple(u[i] for i in C) for z, u in share if z == b)
                         for b in (0, 1)]
                if count <= t:
                    assert views[0] == views[1]
                    assert len(set(views[0].values())) == 1
                else:
                    assert views[0].keys().isdisjoint(views[1])
        for (d, D), (v, V) in product(share, repeat=2):
            assert parity(local(i, D[i], V[i]) for i in range(k)) == d*v


def check_q2_lists():
    # Every nonempty antichain of proper subsets on three and four sites.
    for k in (3, 4):
        universe = (1 << k)-1
        counts = Counter()
        for size in range(1, comb(k, k//2)+1):
            for maximal in combinations(range(universe), size):
                if any((a | b) in (a, b) for a, b in combinations(maximal, 2)):
                    continue
                family = [c for c in range(universe)
                          if any((c | a) == a for a in maximal)]
                q2 = all((a | b) != universe for a, b in product(maximal, repeat=2))
                counts[q2] += 1
                assert q2 == all((universe ^ a) not in family for a in family)
                if not q2:
                    continue
                holders = [universe ^ a for a in maximal]
                for C in family:
                    view = [i for i, h in enumerate(holders) if h & C]
                    assert len(view) < size
                    a = [Counter(tuple(u[i] for i in view)
                                 for u in bits(size) if parity(u) == z) for z in (0, 1)]
                    assert a[0] == a[1]
                jobs = [[] for _ in range(k)]
                for i, left in enumerate(holders):
                    for j, right in enumerate(holders):
                        where = next(h for h in range(k) if (left & right) >> h & 1)
                        jobs[where].append((i, j))
                for D, V in product(bits(size), repeat=2):
                    out = [parity(D[i]*V[j] for i, j in job) for job in jobs]
                    assert parity(out) == parity(D)*parity(V)
        assert counts[True] and counts[False]
    for k in range(3, 60):
        for t in range(k):
            assert (2*t < k) == (t <= (k-1)//2)


def differences(d, v, n):
    delta = tuple(bit ^ d[i - i % n] for i, bit in enumerate(d))
    gamma = tuple(bit ^ v[i % n] for i, bit in enumerate(v))
    return delta, gamma


def combine_s(p, d, delta, gamma, n):
    return parity(p) ^ dot(gamma, d) ^ dot(delta, gamma), parity(d[::n])


def combine_t(t, v, delta, n):
    return parity(v[:n]), parity(t) ^ dot(delta, v)


def check_grid_fibers():
    # Four free triples and either error at the top left. Also fix the
    # entire corner, including its private fields, in the second histogram.
    for xi in (0, 1):
        unrestricted, corner = defaultdict(Counter), defaultdict(Counter)
        for data in bits(12):
            p, d, v = data[:4], data[4:8], data[8:]
            t = tuple(p[i] ^ d[i]*v[i] ^ (xi & (i == 0)) for i in range(4))
            delta, gamma = differences(d, v, 2)
            a, b = combine_s(p, d, delta, gamma, 2)
            c, w = combine_t(t, v, delta, 2)
            assert a ^ w == b*c ^ xi
            unrestricted[delta, gamma][a, b, c] += 1
            corner[delta, gamma, p[0], d[0], v[0], t[0]][a, b, c] += 1
        assert len(unrestricted) == 16 and len(corner) == 128
        for hist in (unrestricted, corner):
            for dist in hist.values():
                assert set(dist) == set(bits(3))
                assert len(set(dist.values())) == 1
    # In either orientation, a later loss yields the shifted mixed table.
    for xi, j, w in bits(3):
        pairs = [(w ^ xi ^ j*d, d, j, w) for d in (0, 1)]
        other = [(w, j, v, w ^ xi ^ j*v) for v in (0, 1)]
        for p, d, v, t in pairs + other:
            assert p ^ t ^ d*v == xi


def check_clean_pivots():
    # All adversarial message vectors and all slope coefficients in a
    # surviving row or column. A transcript-dependent reply selects a subset.
    for n in (2, 3):
        size = n*n
        damaged = [loss for count in range(n) for loss in combinations(range(size), count)]
        pivots = set()
        for lost in damaged:
            left = {i//n for i in lost}
            right = {i % n for i in lost}
            rows = set(range(n)) - left
            cols = set(range(n)) - right
            assert rows and cols
            pivots.update((0, i) for i in rows)
            pivots.update((1, i) for i in cols)
        assert len(pivots) == 2*n
        for side, pos in sorted(pivots):
            clean = [pos*n+j if side == 0 else pos+j*n for j in range(n)]
            for coefficients in bits(n):
                for wire in bits(size-n):
                    if side == 0:
                        reply = (0,)*n + wire
                    else:
                        reply = tuple(0 if i % n == 0 else wire[i - (i//n + 1)]
                                      for i in range(size))
                    hist = defaultdict(Counter)
                    for fair in bits(n):
                        z = [i % 2 for i in range(size)]
                        val = [(i//n) % 2 for i in range(size)]
                        for idx, coord, coeff in zip(clean, fair, coefficients):
                            z[idx] = coord
                            val[idx] ^= coord*coeff
                        D, G = differences(z, z, n)
                        if side == 0:
                            out, base = combine_s(val, z, D, reply, n)
                            hist[D][base, out] += 1
                        else:
                            base, out = combine_t(val, z, reply, n)
                            hist[G][base, out] += 1
                    assert len(hist) == 2**(n-1)
                    for dist in hist.values():
                        assert len(dist) == 2 and set(dist.values()) == {1}
                        assert {u for u, x in dist} == {0, 1}


def check_shifted_lookups():
    for x, xi in bits(2):
        actual, expected = Counter(), Counter()
        for p, d, v in bits(3):
            e = v ^ x
            tags = (p ^ d*e, p ^ d*(1-e))
            received = p ^ d*v ^ xi
            assert tags[x] ^ received == xi
            actual[e, tags, received] += 1
            expected[p, (d, v), (d, v)[x] ^ xi] += 1
        assert actual == expected
    for v, t, xi, offset in bits(4):
        implied = v ^ offset
        entries = []
        for d in (0, 1):
            p = t ^ xi ^ d*v
            table = [p ^ d*(j ^ offset) for j in range(2)]
            assert table[implied] == t ^ xi
            entries.append(table[1-implied])
        assert sorted(entries) == [0, 1]
    # Compare defect designations for both surviving owners and all
    # declarations, including the case of a fully honest but offset raw pair.
    for first, second, xi, new_first, new_second in bits(5):
        s_expected = (first ^ xi, second)
        t_expected = (first, second ^ xi)
        at_T = [(first ^ xi ^ second*v) ^ new_first ^ new_second*v for v in range(2)]
        at_S = [(second ^ xi ^ first*d) ^ new_second ^ new_first*d for d in range(2)]
        assert bool(sum(at_T)) == (s_expected != (new_first, new_second))
        assert bool(sum(at_S)) == (t_expected != (new_first, new_second))
    # Wrong equations cannot hide in a passing block with a correct anchor
    # or other correct entry, regardless of which was checked first.
    for n in range(2, 8):
        for errors in bits(n):
            comparison_pass = all(err == errors[0] for err in errors[1:])
            if comparison_pass and sum(errors) < n:
                assert sum(errors) == 0


def check_resource_counts():
    for k, lam in product(range(3, 10), (1, 2, 8, 32)):
        E = k*(k-1)//2
        s = lam + 1
        n = s**3
        d = k*lam
        assert 4*s*s*(s-1) + 2*s*(s-1) <= 5*n
        for a, o, inp in ((0, 0, 0), (2, 0, 5), (1, 5, 0), (0, 1, 0)):
            cross = k*(k-1)*a + E*o
            loc = k*a
            r = inp + o + (3+3*d)*loc + (4*n*(4+k)+6)*cross
            f = k*o + (3*d+2)*loc + (4*n*k+21*n+12)*cross
            fall = (k-1)*(f+d*r)
            trials = 16*lam
            P = 8*trials*(fall+1)
            assert trials*fall*8 < P
            tables = 2*P*(k-1)*(1+d)*r
            Q = 4*n*cross + 3*lam*tables
            assert Q >= inp and Q >= o
            assert (Q == 0) == (a == o == inp == 0)
            qtotal = k*(k-1)*Q
            capacity = max(1, 2*k*(k.bit_length()+1)*qtotal)
            assert capacity >= 1 and capacity >= 2*k*(k.bit_length()+1)*Q


def set_bits(x):
    while x:
        b = x & -x
        yield b
        x ^= b


def check_receipts():
    """One order-free phase through the first enabled next actions (three sites).

    Data posts and their deliveries, receipt posts and their deliveries, turn,
    lock and loss are separate. Freeze old posts on loss. Quotient repeated
    frames, dead inboxes and payloads of the same origin. Never infer a loss
    from missing packets. Explore enabled next turns without forcing them.
    """
    n = 3
    all_live = (1 << n)-1
    tx = [0]*n
    rx = [0]*n
    for z, (i, j) in enumerate(permutations(range(n), 2)):
        tx[i] |= 1 << z
        rx[j] |= 1 << z
    masks = {}
    for live in range(1, all_live+1):
        people = [(i, 1 << i) for i in range(n) if live >> i & 1]
        receive = sum(rx[i] for i, _ in people)
        faulty = sum(tx[i] for i in range(n) if not live >> i & 1)
        masks[live] = people, receive, faulty
    root = (all_live, 0, 0, 0, 0, 0, 0, 0)
    todo, seen = [root], {root}
    cuts = races = late_unposted = good_end = mixed = early_ack = 0
    while todo:
        live, turns, sent, inbox, false, locks, rcpt, ack = todo.pop()
        people, receive, faulty = masks[live]
        assert not false & ~faulty and not false & ~inbox
        assert not (inbox & ~false & ~sent)
        assert not (ack & ~faulty & ~rcpt)
        assert not locks & ~turns
        assert not (inbox | ack) & ~receive
        nxt = []
        enabled = 0
        for i, u in people:
            if not turns & u:
                nxt.append((live, turns | u, sent, inbox, false, locks, rcpt, ack))
            elif not locks & u:
                for b in set_bits(tx[i] & ~sent):
                    nxt.append((live, turns, sent | b, inbox, false, locks, rcpt, ack))
                if not (tx[i] & ~sent or rx[i] & ~inbox):
                    nxt.append((live, turns, sent, inbox, false, locks | u, rcpt, ack))
            else:
                assert not (tx[i] & ~sent or rx[i] & ~inbox)
                for b in set_bits(tx[i] & ~rcpt):
                    nxt.append((live, turns, sent, inbox, false, locks, rcpt | b, ack))
                if not (tx[i] & ~rcpt or rx[i] & ~ack):
                    enabled += 1
                    cuts += 1
                    # Every live inbox can be installed now, including payloads
                    # from earlier honest outboxes that lost a delivery race.
                    assert locks & live == live and inbox == receive
                    assert not (receive & ~faulty & ~sent)
                    mixed += int(any((z & false) and (z & receive & ~false)
                                     for z in tx))
            if len(people) > 1:
                late_unposted += int(bool(turns & u) and not (tx[i] & sent))
                nxt.append((live ^ u, turns, sent, inbox & ~rx[i], false & ~rx[i],
                            locks, rcpt, ack & ~rx[i]))
        for b in set_bits(sent & receive & ~inbox):
            nxt.append((live, turns, sent, inbox | b, false, locks, rcpt, ack))
        for b in set_bits(faulty & receive & ~inbox):
            races += int(bool(sent & b))
            nxt.append((live, turns, sent, inbox | b, false | b, locks, rcpt, ack))
        for b in set_bits((rcpt | faulty) & receive & ~ack):
            early_ack += int(not turns)
            nxt.append((live, turns, sent, inbox, false, locks, rcpt, ack | b))
        # No all-honest deadlock after ignoring takeover edges.
        if live == all_live and not any(s[0] == live for s in nxt):
            assert enabled == n
            good_end += 1
        for s in nxt:
            if s not in seen:
                seen.add(s)
                todo.append(s)
    assert good_end == 1 and min(cuts, races, mixed, early_ack, late_unposted) > 0
    print("receipt states", len(seen), "eligible next turns", cuts,
          "late losses before own dispatch", late_unposted, "delivery races", races)


def check_retirement_orders():
    # Independently enumerate all legal turn/loss orders for five sites.
    # Stopping after the last undecided site gives the K partition. Also
    # record the first post-H takeover while some honest H is still pending.
    k = 5
    full = (1 << k)-1
    todo = [(full, 0, 0)]
    seen = set(todo)
    final = set()
    between = False
    while todo:
        wait, early, late = todo.pop()
        done = full ^ (early | late | wait)
        assert sum((wait, early, late, done)) == full
        if not wait:
            final.add((early, late, done))
        if early == 24 and late == 3 and wait == 4:
            between = True
        nxt = [(wait ^ i, early, late) for i in set_bits(wait)]
        if (wait | done) & ((wait | done)-1):
            if bin(early).count("1") < 2:
                nxt += [(wait ^ i, early | i, late) for i in set_bits(wait)]
            nxt += [(wait, early, late | i) for i in set_bits(done)]
        for s in nxt:
            if s not in seen:
                seen.add(s)
                todo.append(s)
    expected = set()
    for colors in product(range(3), repeat=k):
        if colors.count(0) <= 2 and 2 in colors:
            expected.add(tuple(sum(1 << i for i, c in enumerate(colors) if c == a)
                               for a in range(3)))
    assert between and final == expected
    print("personal retirement states", len(seen), "reachable stock partitions", len(final))


def check_retired_helpers():
    """k=3 over GF(4). S,T survive. Third helper can be a late loss.

    Exhaust all difference vectors and both independent sharings. For fixed
    differences the consumed address fields are determined. For each fixed
    honest outbox c and three r bits there is exactly one s vector. Count
    the fibers including a changed first winner at the departed helper.
    """
    share, local = field_sharings(3, 7)
    vec = list(product(range(4), repeat=3))
    xs = range(3)
    bilinear = {(a, b): parity(local(i, a[i], b[i]) for i in xs)
                for a in vec for b in vec}
    # Invert the local masked return for all inputs, masks and wire bits.
    for i, a, b, r, c in product(xs, range(4), range(4), range(2), range(2)):
        out = [s for s in range(2) if r ^ s ^ local(i, a, b) == c]
        assert out == [r ^ c ^ local(i, a, b)]
    assert Counter(parity(x) for x in bits(3)) == {0: 4, 1: 4}
    checks = 0
    for alpha, beta in product(vec, repeat=2):
        hist = Counter()
        for d, D in share:
            X = tuple(a ^ b for a, b in zip(D, alpha))
            for v, V in share:
                Y = tuple(a ^ b for a, b in zip(V, beta))
                for R, delta in bits(2):
                    # R is XOR r_i. The parity of c cancels, so retain just
                    # the public difference of sent and installed c at i=2.
                    p = R ^ bilinear[D, beta]
                    t = R ^ bilinear[X, Y] ^ delta ^ bilinear[alpha, Y]
                    assert p ^ t == d*v ^ delta
                    hist[delta, p, d, v] += 4
                    checks += 1
        assert len(hist) == 16 and set(hist.values()) == {64}
    # One *early* third helper. Fix its entire incident data, including
    # incompatible addresses at the owners, plus arbitrary installed c.
    # The first two helpers use independent honest addresses and self fields.
    early = 0
    for X2, Y2 in product(range(4), repeat=2):
        for choices in bits(3):
            r2, s2, delivered = choices
            xi = r2 ^ s2 ^ delivered ^ local(2, X2, Y2)
            classes = defaultdict(Counter)
            for (d, D), (v, V) in product(share, repeat=2):
                # Public differences on the private helper edges are fixed
                # arbitrarily. Those of the lost helper enter the view.
                a = (1, 3, D[2] ^ X2)
                b = (0, 2, V[2] ^ Y2)
                X = tuple(x ^ y for x, y in zip(D, a))
                Y = tuple(x ^ y for x, y in zip(V, b))
                for rr in bits(2):
                    target = (0, 1)
                    ss = [rr[i] ^ target[i] ^ local(i, X[i], Y[i]) for i in (0, 1)]
                    p = r2 ^ parity(rr) ^ bilinear[D, b]
                    t = s2 ^ delivered ^ parity(ss) ^ parity(target) ^ bilinear[a, Y]
                    assert p ^ t ^ d*v == xi
                    classes[a[2], b[2]][p, d, v] += 1
                    early += 1
            assert len(classes) == 16
            assert all(dist == Counter({row: 2 for row in bits(3)})
                       for dist in classes.values())
    print("two-owner record cases", checks, "early helper cases", early)


def check_mixed_laws():
    """Directly sample independent helper coordinates, without solving the
    correction equation for a preferred secret. Condition on original public
    c and differences plus all fields of a lost opposite owner. The opposite
    owner may itself have retired as a helper (including a self address).
    """
    share, loc = field_sharings(3, 7)
    classes = cases = visible = nontrivial = 0
    witnessed = set()
    for who in (0, 1):  # surviving S or T
        peer = 1-who
        for early in (None, peer, 2):
            G = [i for i in range(3) if i != early]
            for pattern in range(4):
                other = tuple((pattern + 3*i) % 4 for i in range(3))
                fixed = tuple((pattern >> (i % 2)) & 1 for i in range(3))
                views = defaultdict(Counter)
                for z, Z in share:
                    for vals in product(range(8), repeat=len(G)):
                        fields = [pattern]*3
                        own = [pattern & 1]*3
                        for i, x in zip(G, vals):
                            fields[i], own[i] = x >> 1, x & 1
                        public = tuple(Z[i] ^ fields[i] for i in range(3))
                        c = [0]*3
                        for i in G:
                            x, y = ((fields[i], other[i]) if who == 0
                                    else (other[i], fields[i]))
                            c[i] = own[i] ^ fixed[i] ^ loc(i, x, y)
                        # A transcript-dependent opposite message, exposure
                        # and reissue. The original outbox remains public.
                        beta = tuple((other[i] ^ public[(i+1) % 3] ^ c[i])
                                     for i in range(3))
                        installed = list(c)
                        installed[peer] ^= (public[2] & 1) ^ c[who]
                        installed[2] ^= (public[1] >> 1)
                        if who == 0:
                            out = parity(own) ^ parity(loc(i, Z[i], beta[i])
                                                       for i in range(3))
                        else:
                            out = parity(own) ^ parity(installed) ^ parity(
                                loc(i, beta[i], fields[i]) for i in range(3))
                        # If nobody was early there is one *unseen* field
                        # coefficient. Refine by this kernel label as in 4.2.
                        # It is not a field of any real handover report.
                        kernel = Z[0] ^ z if early is None else None
                        key = public, tuple(c), tuple(installed), beta, kernel
                        views[key][z, out] += 1
                        cases += 1
                observed, regenerated = defaultdict(Counter), defaultdict(Counter)
                for key, dist in views.items():
                    assert len(dist) == 2 and len(set(dist.values())) == 1
                    (z0, w), (z1, x) = sorted(dist)
                    assert z0 == 0 and z1 == 1
                    j = x ^ w
                    assert all(out == w ^ j*z for z, out in dist)
                    witnessed.add((who, early, j))
                    classes += 1
                    observed[key[:-1]].update(dist)
                    for zz in (0, 1):
                        regenerated[key[:-1]][zz, w ^ j*zz] += F(sum(dist.values()), 2)
                # Discard the auxiliary label. The public conditional law
                # is allowed to mix distinct affine functions.
                assert observed == regenerated
                for counts in observed.values():
                    nontrivial += int(len(counts) > 2)
                    mass = Counter()
                    for (z, out), count in counts.items():
                        mass[z] += count
                    assert mass[0] == mass[1] > 0
                    visible += 1
    assert len(witnessed) == 12 and nontrivial > 0
    print("projected views", visible, "nontrivial mixtures", nontrivial)
    print("mixed owner assignments", cases, "refined fibers", classes)


def check_joint_handover():
    """Party 2 is early. One of S,T retires and leaves before posting,
    selected by the public first fields. Enumerate raw local address coins
    including the opposite owner's live fields. Compare two equal-weight
    outcome measures before and after refreshing only the surviving record.
    """
    share, f = field_sharings(3, 7)
    # Each side fixes its owner's address to the missing helper.
    rows = []
    for z, D in share:
        for a, b, r, s in product(range(4), range(4), range(2), range(2)):
            X = (a, b, 2)
            h = (r, s, 1)
            A = tuple(x ^ y for x, y in zip(D, X))
            rows.append((z, D, X, h, A))
    bins = defaultdict(Counter)
    for (d, D, X, r, A), (v, V, Y, s, B) in product(rows, repeat=2):
        c = tuple(r[i] ^ s[i] ^ f(i, X[i], Y[i]) for i in (0, 1))
        left = (A[0] ^ B[2] ^ c[0]) & 1  # 1 if T leaves
        # Freeze a larger view than is returned, but exclude helper copies
        # belonging to the other owner, which vanished at retirement.
        if left:
            view = (v, V, Y, s)
            installed = (B[0] ^ c[0], B[1] ^ 3, B[2])
            out = parity(r) ^ parity(f(i, D[i], installed[i]) for i in range(3))
            z = d
        else:
            view = (d, D, X, r)
            installed = (A[0], A[1] ^ c[1], A[2] ^ 1)
            out = parity(s) ^ c[0] ^ c[1] ^ 1 ^ parity(
                f(i, installed[i], Y[i]) for i in range(3))
            z = v
        bins[A, B, c, left, view][z, out] += 1
    assert {key[3] for key in bins} == {0, 1}
    assert sum(sum(d.values()) for d in bins.values()) == len(rows)**2
    for hist in bins.values():
        assert len(hist) == 2
        (a, u), (b, v) = sorted(hist)
        assert (a, b) == (0, 1)
        new = Counter((z, u ^ (u ^ v)*z) for z in range(2))
        same_law(hist, new)
    print("adaptive pre-dispatch handovers", len(rows)**2, "views", len(bins))


def check_public_staircases():
    """Fixed-point formula vs. reachability, with separate mark/loss events."""
    total = 0
    for k in range(3, 9):
        for bound in combinations_with_replacement(range(k), k+1):
            u = bound[0]
            for _ in range(k):
                if bound[u] == u:
                    break
                assert u < bound[u] < k
                u = bound[u]
            assert bound[u] == u
            seen, todo = {(0, 0)}, [(0, 0)]
            while todo:
                lost, marks = todo.pop()
                nxt = []
                if marks < lost:
                    nxt.append((lost, marks+1))
                if lost < bound[marks]:
                    nxt.append((lost+1, marks))
                for rec in nxt:
                    if rec not in seen:
                        todo.append(rec)
                        seen.add(rec)
            assert {lost for lost, m in seen} == set(range(u+1))
            assert (2*u < k) == (not any(k-i <= u for i in range(u+1)))
            total += 1
        for t, q in product(range(k-1), range(k+1)):
            b = [t if n < q else k-1 for n in range(k+1)]
            u = b[0]
            while b[u] != u:
                u = b[u]
            assert (2*u < k) == (2*t < k and q > t)
    print("monotone threshold profiles", total)


def check_identity_policies():
    """All unions of up to three independent marker-to-set permissions on
    three identities. Direct reachability ignores the closure algorithm.
    """
    k = 3
    full = (1 << k)-1
    states = range(full+1)
    sub = lambda x, y: x & y == x
    rules = list(product(range(full), range(1, full)))
    counts = Counter()
    overlap = 0
    for size in range(4):
        for chosen in combinations(rules, size):
            policy = [{0} for _ in states]
            for marks in states:
                for req, limit in chosen:
                    if sub(req, marks):
                        policy[marks].update(d for d in states if sub(d, limit))
            work = [(0, 0)]
            seen = set(work)
            while work:
                C, M = work.pop()
                ns = [(C | i, M) for i in set_bits(full ^ C)
                      if C | i in policy[M]]
                ns.extend((C, M | i) for i in set_bits(C ^ M))
                for z in ns:
                    if z not in seen:
                        seen.add(z)
                        work.append(z)
            reached = {C for C, M in seen}
            predicted = {0}
            for _ in range(k):
                predicted |= {d for c in predicted for d in policy[c] if sub(c, d)}
            assert reached == predicted
            down = {s for c in reached for s in states if sub(s, c)}
            covering = any(a | b == full for a, b in product(reached, repeat=2))
            assert covering == any((full ^ a) in down for a in down)
            disjoint = any((full ^ a) in reached for a in reached)
            overlap += int(covering and not disjoint)
            counts[covering] += 1
    assert min(counts[False], counts[True], overlap) > 0
    print("identity-dependent policies", sum(counts.values()),
          "requiring the overlap case", overlap)


def check_score_tails():
    """Exact selector distributions and the extremal lower-tail envelope."""
    cases = 0
    for m, n in ((2, 1), (2, 2), (2, 3), (4, 1), (4, 2)):
        alphabet = range(2**n)
        q = F(1, 2**n)
        Z = [F(0)] + [comb(m-1, j-1)*q**(j-1)*(1-q)**(m-j)
                      for j in range(1, m+1)]
        assert sum(Z) == 1
        # Fix the chosen answer to zero by relabeling, and all possible
        # announced vectors independently of the other strings.
        for j in range(m):
            unknown = [i for i in range(m) if i != j]
            for y in product(alphabet, repeat=m):
                hist = Counter()
                for x in product(alphabet, repeat=m-1):
                    score = int(y[j] == 0) + sum(y[i] == a for i, a in zip(unknown, x))
                    hist[score] += 1
                for level in range(1, m+1):
                    p = F(sum(c for a, c in hist.items() if a >= level), sum(hist.values()))
                    assert p <= sum(Z[level:])
                    if not y[j]:
                        assert p == sum(Z[level:])
                cases += 1
        for e in (F(t, 32) for t in range(33)):
            new = list(Z)
            left = e
            for a in range(m):
                part = min(left, new[a])
                new[a] -= part
                new[m] += part
                left -= part
            assert sum(new) == 1 and sum(abs(a-b) for a, b in zip(new, Z)) <= 2*e
            bound = sum(max(0, sum(Z[:j])-e) for j in range(1, m+1))*F(1, m)
            assert bound == 1 - sum(a*z for a, z in enumerate(new))/m
            assert bound + F(m-1, m)*e >= F(m-1, m)*(1-q)
            if m == 2:
                assert 2*bound == max(0, 1-q-e)
    print("one-query score laws", cases)


def check_silence():
    # Outcomes 0,...,d-1 and one abort. Remaining mass is pending.
    for d in range(2, 6):
        for hist in product(range(5), repeat=d+1):
            p = sum(hist)
            if p > 10:
                continue
            error = max(p-x for x in hist[:d])
            assert (d-1)*p <= d*error
            if d == 2:
                assert 2*error+(10-p) >= 10
        for a in range(11):
            q = F(a, 10)
            error = q*(1-F(1, d))
            assert d*error == (d-1)*q


def check_color_restriction():
    """Finite validation of the two-projection triangle in §4.5.

    The auxiliary law selected for a color may change the probability of
    reaching that color. The pieces can have total mass different from one.
    """
    def project(law):
        size = Counter()
        for (c, v), p in law.items():
            size[c] += p
        return {(c, u): p/2 for c, p in size.items() for u in (0, 1)}

    def half(a, b):
        return sum(abs(a.get(t, 0)-b.get(t, 0)) for t in set(a) | set(b))/2

    unequal = 0
    for fs in product(range(3), repeat=4):
        # A decision selects a color by observed key and a private fair bit.
        # A separate private fair coordinate permits the common projection.
        def path(color, bias):
            out = Counter()
            for x, y, z in bits(3):
                if fs[2*x+y] == color:
                    out[color, z ^ y] += (bias if x else 1-bias)/4
            return out
        pieces = [path(c, F(2*c+1, 8)) for c in range(3)]
        unequal += int(sum(sum(r.values()) for r in pieces) != 1)
        assert all(p == project(p) for p in pieces)
        for j in range(5):
            true = [path(c, F(j, 4)) for c in range(3)]
            assert sum(sum(r.values()) for r in true) == 1
            # Vary the retained hidden coordinate on a small flagged mass.
            for row in true:
                for c, v in list(row):
                    if v:
                        amount = row[c, v]/3
                        row[c, v] -= amount
                        row[c, 0] += amount
            for a, aux in zip(true, pieces):
                assert half(a, project(a)) <= 2*half(a, aux)
    assert unequal > 0
    print("non-normalized sums of selected auxiliary pieces", unequal)


def check_interleaved_reports():
    """Two active calls in opposite directions, one unused shifted record.
    Call 0 has a nominal private vector already, call 1 is between A and B.
    The first takeover is chosen from their combined prefix. It includes
    both live records and the unused stock at that site. The second takeover
    is an endpoint too, leaving site 2. Some branches have already released
    and erased the recipient's first-call work. No split proofs in this test.
    """
    edges = list(combinations(range(3), 2))
    checked = 0

    def row(i, owner, released, u, pads, rho, gate, stock, result):
        if i == owner and released:
            first = ("released", result)
        else:
            first = ("active", u, tuple(pads[e] for e in edges if i in e),
                     rho if i == owner else None)
        return i, first, gate, stock

    for x, y, owner, xi in bits(4):
        real, sim = Counter(), Counter()
        Y = x*y
        # The second input is fixed by an external previous private answer.
        x2 = Y ^ x
        for tape in bits(13):
            p, d, v, e01, e02, e12, rho, q, e, w, r, a, b = tape
            t = p ^ d*v
            u = q ^ e*w
            s = r ^ a*b ^ xi
            pads = dict(zip(edges, (e01, e02, e12)))
            A, B, C = x ^ d, y ^ v, x2 ^ e
            shares = (p ^ B*d ^ A*B, t ^ A*v, 0)
            z = actual_vector(shares, pads, owner, rho)
            first = z[1] ^ C
            release = (z[2] ^ B)
            records = []
            for i in (first, 1-first):
                records.append(row(i, owner, release, ((p, d), (v, t))[i], pads,
                                   rho, ((w, u), (q, e))[i], ((r, a), (b, s))[i], Y))
            real[A, B, C, z, tuple(records)] += 1
        for tape in bits(13):
            A, B, C, z0, z1, z2, coin, side, w, neighbor, r, a, b = tape
            z = (z0, z1, z2)
            first = z1 ^ C
            release = z2 ^ B
            # Reconstruct each live side at its takeover, allowing either
            # order for each of two distinct orientations.
            p = t = q = u = d = v = e = rho = None
            pads, records = {}, []
            for step, i in enumerate((first, 1-first)):
                if i == 0:
                    d = x ^ A
                    p = coin if t is None else t ^ d*v
                    u = side if q is None else q ^ e*w
                    rec, gate, local = (p, d), (w, u), p ^ B*d ^ A*B
                else:
                    v = y ^ B
                    t = coin if p is None else p ^ d*v
                    e = C ^ x2
                    q = side if u is None else u ^ w*e
                    rec, gate, local = (v, t), (q, e), t ^ A*v
                if i == owner:
                    rho = Y ^ parity(z)
                other = [2] if step else [1-i, 2]
                pads = extend(i, other, pads, local, z[i], rho if i == owner else 0,
                              () if step else (neighbor,))
                stock = (r, a) if not i else (b, r ^ a*b ^ xi)
                records.append(row(i, owner, release, rec, pads, rho, gate, stock, Y))
            sim[A, B, C, z, tuple(records)] += 1
        assert real == sim
        checked += sum(sim.values())
    print("interleaved reporting histories", checked)


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required. Run without -O.")
    groups = (
        check_receipts, scheduling, echoes_and_guards, check_retirement_orders,
        check_public_staircases, check_identity_policies, check_score_tails, check_silence,
        check_magic_square, check_standard_form_moments, check_pad_fibers,
        check_pad_sizes, check_color_restriction, check_threshold_sharing,
        check_q2_lists, check_retired_helpers, check_mixed_laws, check_joint_handover,
        check_tag_offsets, check_shifted_lookups, check_split_exposure,
        check_interrupted_proof, check_registration_and_local_product,
        check_candidate_tests, check_candidates_and_blocks, check_grid_fibers,
        check_clean_pivots, check_product_exposures, check_dependent_gates,
        check_incidence_counts, check_output_reports, check_preoutput_exposure,
        check_joint_gate_delivery, check_interleaved_reports, check_resource_counts,
    )
    for group in groups:
        group()
        name = group.__name__
        print("PASS", name[6:] if name.startswith("check_") else name)
    print("PASS", len(groups), "deterministic finite test groups")


if __name__ == "__main__":
    main()
