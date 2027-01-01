"""Finite exact regression tests for asynchronous computation with one-use ports, Python 3.9+.

No file input, imports of the construction, random samples or third-party code.
The finite checks cannot establish asymptotic hardness, UC or Type III results.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, permutations, product
from math import comb, prod


def require(truth, detail):
    if not truth:
        raise AssertionError(detail)


def bits(n):
    return product((0, 1), repeat=n)


def parity(values):
    return sum(values) % 2


class InvalidOrder(Exception):
    pass


def explore(k, rounds, early=False, no_final_wait=False):
    """Concrete first-winner channels, including post-corruption genuine races.

    PCs count executed actions, even PCs send and odd PCs lock. Posts are
    reconstructed from all PCs, including each frozen PC of a lost sender.
    'cut' counts actual F events, independent of the minimum current PC.
    """
    players = tuple(range(k))
    final = 2 * rounds
    slots = []
    for r in range(rounds + 1):
        for i, j in permutations(players, 2):
            if r < rounds or i < j:
                slots.append((i, j, r))
    require(len(slots) == (2 * rounds + 1) * comb(k, 2), "network size")
    rx = [0] * k
    tx = [0] * k
    need = [[0] * (final + 1) for _ in players]
    sent = [[0] * (final + 2) for _ in players]
    byround = [0] * (rounds + 1)
    for n, (i, j, r) in enumerate(slots):
        b = 1 << n
        rx[j] |= b
        tx[i] |= b
        byround[r] |= b
        if r < rounds or not no_final_wait:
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
    frontier = [root]
    installs = races = conflict = completed = preposts = partial = 0
    while frontier:
        pc, mask, full, forged, cut = frontier.pop()
        live, readable, faulty = live_masks[mask]
        available = sum(sent[i][pc[i]] for i in players)
        require(not (forged & ~faulty) and not (forged & ~full), "forged identity")
        require(not (full & ~forged & ~available), "unposted genuine")
        require(not (full & ~readable), "dead inbox")
        for r in range(cut):
            require(not (byround[r] & readable & ~full), "changed installed inbox")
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
                require(not (byround[a // 2] & rx[i] & ~full), "incomplete lock")
            newcut = cut
            if a % 2 == 0 and a // 2 > cut:
                require(a // 2 == cut + 1, "skipped F")
                required = byround[cut] & readable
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
                if is_fake and rounds > 1 and b & byround[1] and max(pc) < 2:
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
                frontier.append(state)
    require(completed == 1 and min(partial, installs, conflict, races) > 0, "coverage")
    require(rounds < 2 or preposts, "preposts")
    print("wrapper", (k, rounds), "states", len(seen), "F", installs,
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
    """Branch on the surviving set after each F. Sender 0 originally sent 0."""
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


def registrations():
    # Already lost owner, two surviving verifiers. The delivered offset is
    # allowed to differ both from the original send and across verifiers.
    count = 0
    for m in (1, 2, 3, 4, 5):
        for selected in bits(m):
            for installed in bits(m):
                assigned = tuple(x ^ y for x, y in zip(selected, installed))
                majority = int(sum(assigned) > m // 2)
                need = sum(x == majority for x in assigned)
                successes = sum(not any(hidden) for hidden in bits(need))
                require(F(successes, pow(2, need)) <= F(1, pow(2, (m + 1) // 2)), "tag bound")
                count += 1
    for lam in (1, 2, 3):
        for x0, x1 in ((0, 1), (1, 0)):
            for u, v in product(bits(lam), repeat=2):
                accepts = 0
                for c in bits(lam):
                    z0 = tuple(y ^ (b & x0) for y, b in zip(u, c))
                    z1 = tuple(y ^ (b & x1) for y, b in zip(v, c))
                    accepts += z0 == z1
                require(accepts == 1, "common registration")
                # Negative control: postponing mask storage defeats this count.
                require(all(tuple(a ^ b for a, b in zip(u, c)) == tuple(
                    a ^ (b & (x0 ^ x1)) for a, b in zip(u, c)) for c in bits(lam)),
                    "late mask control")
                count += 1
    fractions = tuple(F(i, 7) for i in range(5))
    for n in range(1, 5):
        for f in product(fractions, repeat=n):
            agree = (1 + prod(1 - 2*x for x in f)) / 2
            require(1 - agree/2 <= F(11, 14), "false affine opening")
    print("tag and registration cases", count, "split bound through support 4")



def windows_and_erasure():
    # The two roles are separate. An unused slot's stock survives failure.
    # "F" steps install public payloads only, including the late replacement.
    steps = (
        ("collect S", "S", {"bank", "raw"}, {"port"}),
        ("collect T", "T", {"bank", "raw"}, {"port"}),
        ("image S", "S", {"image"}, {"raw"}),
        ("image T", "T", {"image"}, {"raw"}),
        ("seed S", "S", {"pad0", "pad1"}, {"image"}),
        ("seed T", "T", {"pad0", "pad1"}, {"image"}),
        ("commit", "T", {"opening"}, set()),
        ("replyF", None, set(), set()),
        ("open", "T", set(), {"opening"}),
        ("b0", "T", {"v", "secret"}, {"pad0"}),
        ("columnF", None, set(), set()),
        ("sendCipher", "S", {"p", "d"}, {"pad0", "pad1"}),
        ("cipherF", None, set(), set()),
        ("decode", "T", {"t"}, {"secret", "pad1"}),
        ("compress S", "S", {"cell"}, {"p", "d"}),
        ("compress T", "T", {"cell"}, {"v", "t"}),
        ("output S", "S", {"result"}, {"cell"}),
        ("output T", "T", {"result"}, {"cell"}),
    )
    state = {role: {"port", "input"} for role in "ST"}
    reports = {"start": {r: frozenset(x) for r, x in state.items()}}
    for action, role, put, delete in steps:
        previous = {r: frozenset(x) for r, x in state.items()}
        if role:
            require(delete <= state[role], ("missing before erasure", action))
            state[role] = (state[role] - delete) | put
        reports[action] = {r: frozenset(x) for r, x in state.items()}
        for r in "ST":
            if r != role:
                require(reports[action][r] == previous[r], "private write at F or remote S")
            if "bank" in state[r]:
                require("port" not in state[r], "used port still available")
                failed = state[r] & {"input", "bank"}
                require(failed == {"input", "bank"}, "failure erased unrelated slot")
    require("port" in reports["collect S"]["T"], "early activation of T")
    require("opening" in reports["replyF"]["T"] and "opening" not in reports["open"]["T"],
            "opening lifetime")
    for tag in ("sendCipher", "cipherF"):
        require(reports[tag]["S"] == {"input", "bank", "p", "d"}, "atomic key deletion")
        require(reports[tag]["T"] == {"input", "bank", "secret", "v", "pad1"},
                "premature receiver deletion")
    require(reports["decode"]["T"] == {"input", "bank", "v", "t"}, "decode")
    require(all(x == {"input", "bank", "result"} for x in state.values()), "final state")
    for m0, m1, v, changed in bits(4):
        saved = (m0, m0 ^ m1)
        decoded = (m0, m1)[v] ^ changed
        require((decoded == saved[0] ^ (v & saved[1])) == (changed == 0),
                "late ciphertext must be charged to affected slot")
    # Interleavings of the order of two slots' two open/close pairs.
    windows = 0
    for left in combinations(range(8), 4):
        active = [None, None]
        cursor = [0, 0]
        snapshots = [tuple(active)]
        for t in range(8):
            which = int(t not in left)
            pc = cursor[which]
            active[which] = pc // 2 if pc % 2 == 0 else None
            cursor[which] += 1
            snapshots.append(tuple(active))
        for losses in combinations(range(len(snapshots)), 2):
            for slot in (0, 1):
                affected = {snapshots[t][slot] for t in losses} - {None}
                require(len(affected) <= 2, "per-session interruption budget")
            windows += 1
    # The commitment reply is definitive at F only. Exercise a pending
    # loss at every gap, including before F after a provisional packet.
    for first, installed in bits(2):
        for loss in range(6):
            def stop():
                pending = []
                for step in range(4):
                    if step == loss:
                        return ("request", step, tuple(pending))
                    if step == 1:
                        pending.append(first)
                    if step == 3:
                        return ("reply", installed, tuple(pending))
                raise AssertionError("missing stop")
            sampled, discarded = stop(), stop()
            require(sampled == discarded, "classical prefix replay")
            report_calls = []
            if sampled[0] == "request":
                report_calls.append(sampled[1])
            require(report_calls == ([loss] if loss < 4 else []), "corruption count")
            if loss >= 4:
                require(sampled[1] == installed, "used provisional reply")
    print("local report cuts", len(reports), "concurrent interruption histories", windows)


def compress(g, p, d, v, t, override_d=None, override_g=None):
    rows = [range(i*g, (i+1)*g) for i in range(g)]
    delta = tuple(d[j] ^ d[j//g*g] for j in range(g*g))
    received = delta if override_d is None else override_d
    vs = [parity(v[j] for j in row) for row in rows]
    out_t = parity(t[j] ^ (received[j] & v[j]) for j in range(g*g))
    gamma = tuple(x ^ vs[0] for x in vs)
    seen = gamma if override_g is None else override_g
    out_p = parity(p) ^ parity(seen[i] & d[g*i] for i in range(g))
    return delta, gamma, out_p, parity(d[::g]), vs[0], out_t


def arrays():
    fibers = defaultdict(Counter)
    for p, d, v in product(bits(4), repeat=3):
        t = tuple(x ^ (y & z) for x, y, z in zip(p, d, v))
        delta, gamma, a, b, c, e = compress(2, p, d, v, t)
        require(a ^ e == (b & c), "combined equation")
        fibers[delta, gamma][a, b, c] += 1
    require(all(len(law) == 8 and len(set(law.values())) == 1
                for law in fibers.values()), "honest array conditional law")
    cases = 0
    for count in range(3):
        for lost in combinations(range(9), count):
            row = next(i for i in range(3) if all(3*i+j not in lost for j in range(3)))
            pivot = [next(3*i+j for j in range(3) if 3*i+j not in lost) for i in range(3)]
            for background in range(4):
                b = tuple((i + i//3 + background) % 2 for i in range(9))
                c = tuple((i//2 + background//2) % 2 for i in range(9))
                base_d = tuple(0 if i % 3 == 0 else b[i] for i in range(9))
                base_g = (0, c[1], b[2])
                sf, tf = defaultdict(list), defaultdict(list)
                for free in bits(3):
                    d, v = list(b), list(c)
                    for j in range(3):
                        d[3*row+j] = free[j]
                        v[pivot[j]] = free[j]
                    p = [x ^ (z & a) for x, z, a in zip(c, b, d)]
                    t = [x ^ (z & a) for x, z, a in zip(b, c, v)]
                    dd, gg, a, x, y, e = compress(3, p, d, v, t, base_d, base_g)
                    sf[dd].append((x, a))
                    tf[gg].append((y, e))
                for group in (sf, tf):
                    for values in group.values():
                        require(sorted(x for x, _ in values) == [0, 1], "missing pivot")
                        slope = values[0][1] ^ values[1][1]
                        require(len({a ^ (slope & x) for x, a in values}) == 1, "affine law")
                cases += 1
    print("array fibers", len(fibers), "affected-pattern/background cases", cases)


def proof_prefixes():
    # Two requested variables. Challenge and next exposure depend on both sums.
    def law(cells):
        out = Counter()
        for left in bits(2):
            right = tuple(x ^ y for x, y in zip(left, cells))
            sums = parity(left), parity(right)
            side = (sums[0] | sums[1]) ^ sums[0]
            opened = (left, right)[side]
            tags = tuple(((1, 0), (0, 0))[i][x] for i, x in enumerate(opened))
            out[sums, side, opened, tags] += 1
            mate = tuple(a ^ x for a, x in zip(cells, opened))
            require(mate == (right, left)[side], "live mate")
        return out
    for x in bits(2):
        require(law(x) == law(tuple(1-y for y in x)), "adaptive proof history")
    # Letter e may change after transmission. The saved report always uses
    # the honest value, while the one-time submission uses the installed one.
    for x, r, delivered in bits(3):
        honest = x ^ r
        report = x ^ honest
        require(report == r and ((delivered ^ report) == x) == (delivered == honest),
                "input assignment")
    print("split proof histories and late masked-input assignments passed")



EDGES = tuple(combinations(range(3), 2))


def incident(i):
    return [edge for edge in EDGES if i in edge]


def exposure_index(first, record):
    return [i for i in range(3) if i != first][parity(record)]


def gate_output_trials():
    """Enumerate real coins and independently sample simulated reports.

    One cross term 0 -> 1, output to 2. First loss after the first
    nominal opening. The second identity is chosen from the first report.
    """
    def report(i, data, pads, rho):
        rec = data[i] if i != 2 else (rho,)
        return tuple(rec) + tuple(pads[e] for e in incident(i))

    checked = 0
    for x, y in bits(2):
        real, sim = Counter(), Counter()
        for p, d, v, rho, *coins in bits(7):
            t = p ^ (d & v)
            a, b = x ^ d, y ^ v
            w = (p ^ (b & d) ^ (a & b), t ^ (a & v), 0)
            pads = dict(zip(EDGES, coins))
            z = tuple(w[i] ^ parity(pads[e] for e in incident(i)) ^ (rho if i == 2 else 0)
                      for i in range(3))
            require(parity(z) ^ rho == (x & y), "output equation")
            data = ((p, d), (v, t))
            first = (a + b + 2*z[0]) % 3
            one = report(first, data, pads, rho)
            second = exposure_index(first, one)
            two = report(second, data, pads, rho)
            real[a, b, z, first, one, second, two] += 1
        for a, b, z0, z1, z2, free_field, free_edge in bits(7):
            z = (z0, z1, z2)
            i = (a + b + 2*z0) % 3
            data, pads, saves = [None, None], {}, []
            rho = None
            for step in range(2):
                # Only read this exposed party's own private input or list.
                if i == 0:
                    d = a ^ x
                    p = free_field if data[1] is None else data[1][1] ^ (d & data[1][0])
                    data[0] = (p, d)
                    share = p ^ (b & d) ^ (a & b)
                elif i == 1:
                    v = b ^ y
                    t = free_field if data[0] is None else data[0][0] ^ (data[0][1] & v)
                    data[1] = (v, t)
                    share = t ^ (a & v)
                else:
                    rho = (x & y) ^ parity(z)
                    share = rho
                new = [edge for edge in incident(i) if edge not in pads]
                if len(new) == 2:
                    pads[new.pop(0)] = free_edge
                pads[new[0]] = z[i] ^ share ^ parity(pads.get(e, 0) for e in incident(i))
                obs = report(i, data, pads, rho)
                saves.extend((i, obs))
                i = exposure_index(i, obs)
            sim[(a, b, z, *saves)] += 1
        require(real == sim, "adaptive joint report law")
        checked += sum(real.values())
    for n in range(1, 6):
        edges = tuple(combinations(range(n), 2))
        law = Counter(tuple(parity(w for e, w in zip(edges, coins) if i in e)
                            for i in range(n)) for coins in bits(len(edges)))
        require(len(law) == pow(2, n - 1) and all(parity(v) == 0 for v in law), "parity image")
        require(set(law.values()) == {pow(2, len(edges) - n + 1)}, "incidence fibers")
    print("adaptive gate/output histories", checked, "incidence through k=5")



# Exact finite matrix calculations for the operator identities.
def transpose(a):
    return tuple(zip(*a))


def mm(a, b):
    bt = transpose(b)
    return tuple(tuple(sum(x * y for x, y in zip(row, col)) for col in bt) for row in a)


def add(*matrices):
    return tuple(tuple(sum(items) for items in zip(*rows)) for rows in zip(*matrices))


def scale(t, a):
    return tuple(tuple(t * x for x in row) for row in a)


def tensor(a, b):
    # Finite test representation only. No tensor assumption in the proof.
    return tuple(tuple(x * y for x in ra for y in rb) for ra in a for rb in b)


def sandwich(operator, effect):
    return mm(transpose(operator), mm(effect, operator))


def check_operators():
    # Matrix units in the two-projection corner. The infinite isometry that
    # produces the corner in a type III algebra is not a finite matrix.
    e = ((1, 0), (0, 0))
    w = ((0, 0), (1, 0))
    f = ((0, 0), (0, 1))
    one = add(e, f)
    require(mm(transpose(w), w) == e and mm(w, transpose(w)) == f, "partial isometry")
    plus, minus = (scale(F(1, 2), add(one, scale(s, w), scale(s, transpose(w))))
                   for s in (1, -1))
    zero = scale(0, one)
    require(mm(plus, plus) == plus and mm(minus, minus) == minus, "projections")
    require(mm(plus, minus) == zero and add(plus, minus) == one, "perfect sign test")
    for projector in (e, f):
        require(sandwich(projector, plus) == sandwich(projector, minus)
              == scale(F(1, 2), projector), "outcome and state after measurement")

    # An unobserved two-step, branch-dependent completion on the first lab.
    completion = [tensor(mm(b, a), one) for a in (e, f)
                  for b in ((plus, minus) if a == e else (e, f))]
    for b in (e, f, w, transpose(w)):
        x = tensor(one, b)
        require(add(*(sandwich(k, x) for k in completion)) == x, "retired lab locality")
    x = tensor(plus, one)
    require(add(*(sandwich(k, x) for k in completion)) != x, "retired port must be excluded")

    # A handed-over first lab. Context uses the first lab after transfer.
    early = tensor(plus, one)
    context = tensor(e, one)
    later = (tensor(one, e), tensor(one, f))
    paths = [mm(late, mm(context, early)) for late in later]
    require(all(path == mm(context, mm(late, early)) for path, late in zip(paths, later)),
          "grouping future operations")
    require(paths[0] != mm(later[0], mm(early, context)), "invalid crossing of past operation")
    pullback = add(*(mm(transpose(path), path) for path in paths))
    require(pullback == sandwich(early, mm(transpose(context), context)),
          "prefix from complete histories after handover")
    print("operator checks   corner, locality, transfer order, prefix summation")


def check_recovery():
    # Same operators, two possible records. In a full 2-by-2 factor the
    # off-diagonals of the hidden-index Gram matrix are decisive.
    one = ((1, 0), (0, 1))
    e = ((1, 0), (0, 0))
    f = ((0, 0), (0, 1))
    w = ((0, 0), (1, 0))
    z = ((1, 0), (0, -1))
    basis = (e, f, w, transpose(w))
    u = (one, z)
    ops = (scale(F(3, 5), one), scale(F(4, 5), z))

    def central_gram(row, tests):
        return all(mm(g, x) == mm(x, g)
                   for g in (mm(transpose(a), b) for a, b in product(row, repeat=2))
                   for x in tests)

    require(all(central_gram([a], basis) for a in ops), "reported unitary label")
    require(not central_gram(ops, basis), "hidden cross product")
    require(central_gram(ops, (e, f)), "diagonal tested algebra")
    require(not central_gram((e,), basis), "projective outcome on factor")
    for x in basis:
        undone = add(*(sandwich(a, sandwich(v, x)) for a, v in zip(ops, u)))
        require(undone == x, "conditional reversal")
        hidden = add(*(sandwich(a, x) for a in ops))
        require((hidden == x) == (x in (e, f)), "change of observable algebra")
    # Row with nontrivial central cross entries. V=(3Z/5,4Z/5) is already
    # a partial isometry. The formula V diagonal(X) V-adjoint reverses it.
    row = (scale(F(3, 5), z), scale(F(4, 5), z))
    require(central_gram(row, basis), "scalar Gram")
    for x in basis:
        recovered = add(*(sandwich(transpose(a), x) for a in row))
        require(add(*(sandwich(a, recovered) for a in row)) == x, "row reversal")
    print("recovery checks   visible, hidden and central operator products")



def more_operators():
    # Householder identity with a rational two-dimensional response.
    one = ((1, 0), (0, 1))
    for a, b in ((F(3, 5), F(4, 5)), (F(20, 29), F(21, 29)), (F(0), F(1))):
        u = ((a, -b), (b, a))
        require(mm(transpose(u), u) == one, "unitary response")
        clean = ((1,), (0,))
        refl = ((1, 0), (0, -1))
        for idx in range(2):
            accept = ((1-idx, 0), (0, idx))
            reject = add(one, scale(-1, accept))
            attempted = mm(u, clean)
            az = mm(accept, attempted)
            g = mm(transpose(az), az)[0][0]
            failure = mm(reject, attempted)
            out = mm(u, mm(refl, mm(transpose(u), failure)))
            bz, fz = mm(accept, out), mm(reject, out)
            require(bz == scale(2*(1-g), az), "second success")
            require(fz == scale(1-2*g, failure), "second failure")
            mass = lambda vector: mm(transpose(vector), vector)[0][0]
            require(g + mass(bz) + mass(fz) == 1, "attempt mass")
            require((abs(mass(bz)-g) + mass(fz))/2 <= 8*abs(g-F(1, 2)),
                    "reflection bound")
    # Orthogonal +/- characters of binary vector spaces give real-valued
    # witnesses for the sharp d-outcome pinching bound at powers of two.
    for d in (2, 4, 8):
        states = []
        for i in range(d):
            row = tuple(pow(-1, bin(i & j).count("1")) for j in range(d))
            p = scale(F(1, d), mm(transpose((row,)), (row,)))
            require(mm(p, p) == p, "Fourier projection")
            states.append(p)
        identity = tuple(tuple(int(i == j) for i in range(d)) for j in range(d))
        require(add(*states) == identity, "Fourier resolution")
        diag = scale(F(1, d), identity)
        for p in states:
            require(all(p[j][j] == diag[j][j] for j in range(d)), "common pinching")
            require(sum(mm(p, diag)[j][j] for j in range(d)) == F(1, d),
                    "sharp recovery")
    print("stopped reflection and d-outcome pinching passed")


def bilinear():
    # Exact diagonal (classical exterior) special case of the normal-block bound.
    for width in (1, 2):
        vec = tuple(bits(width))
        for mat in bits(width*width):
            def mv(v):
                return tuple(parity(mat[j*width+k] & v[k] for k in range(width))
                             for j in range(width))
            rank_size = len({mv(v) for v in vec})
            for out in (1, 2):
                rs = tuple(product(vec, repeat=out))
                total = len(rs) * len(vec)
                collisions = sum(all(parity(a & b for a, b in zip(row, mv(v))) == 0
                                     for row in r) for r in rs for v in vec)
                base = F(1, pow(2, out))
                require(F(collisions, total) == base + (1-base)/rank_size,
                        "bilinear collision")
    # Fresh uniform target and selected-column planning (tiny additive group).
    law = Counter()
    for v, s, u in product(range(2), range(3), range(8)):
        selected = (3*s + 1) % 8
        target = (selected + u) % 8
        law[target, v, s] += 1
    require(len(law) == 48 and set(law.values()) == {1}, "uniform plan")
    print("bilinear collisions and target planning passed")


def hybrid_bounds():
    # Product distributions against a context which may leave one slot pending.
    # The mass-zero ideal symbol prevents any finite pointwise likelihood ratio.
    real = (F(1, 8), F(3, 8), F(1, 2))
    ideal = (F(0), F(1, 2), F(1, 2))
    def tv(a, b):
        return sum(abs(a[t]-b[t]) for t in set(a) | set(b))/2
    def driven(variants, concurrent):
        out = Counter()
        def step(history, mass):
            if len(history) == 4 or (history and history[-1][1] == 2):
                out[history] += mass
                return
            done = Counter(i for i, _ in history)
            if not concurrent:
                i = int(done[0] == 2)
            elif done[0] == 2 or done[1] == 2:
                i = int(done[0] == 2)
            else:
                i = 0 if not history else history[-1][1] ^ history[-1][0]
            for value, p in enumerate(variants[i][done[i]]):
                step(history + ((i, value),), mass*p)
        step((), F(1))
        require(sum(out.values()) == 1, "pending leaf mass")
        return out
    for concurrent in (False, True):
        laws = []
        for i in range(5):
            v = [ideal]*i + [real]*(4-i)
            laws.append(driven((v[:2], v[2:]), concurrent))
        gaps = [tv(a, b) for a, b in zip(laws, laws[1:])]
        require(max(gaps) <= F(1, 8) and tv(laws[0], laws[-1]) <= sum(gaps),
                "adaptive additive telescope")
        require(any(mass > 0 and not laws[-1][event] for event, mass in laws[0].items()),
                "no ratio witness")
    # One-query bound for a deterministic query and every deterministic estimator.
    for choice in (0, 1):
        for rule in product(tuple(bits(2)), repeat=2):
            wins = sum(rule[x[choice]] == x for x in bits(2))
            require(wins <= 2, "two-coalition query test")
    for x in bits(2):
        for z in (*tuple(bits(2)), None):
            misses = sum(z is None or z[c] != x[c] for c in (0, 1))
            require(int(x != z) <= misses, "pair-to-delivery inequality")
    for units in (8, 16, 32):
        best = defaultdict(int)
        for a in range(units+1):
            for b in range(units-a+1):
                for abort in range(units-a-b+1):
                    mass = a+b+abort
                    e0, e1 = b+abort, a+abort
                    require(mass+abort == e0+e1, "abort-sensitive silence")
                    budget = max(e0, e1)
                    best[budget] = max(best[budget], mass)
        require(all(max(best[t] for t in range(i+1)) == min(units, 2*i)
                    for i in range(units+1)), "sharp silence")
    print("sequential/concurrent additive hybrids, query and silence bounds passed")


def setup_triggers():
    # The only external trigger belongs to T. Times 0,1 precede the window,
    # 2 opens it, 3 is T's honest trigger, 4 sends b0, 5 encrypts, 6 closes.
    # Each loss is processed immediately before that indexed action.
    # 7 means after close, 8 never. Other-party loss may interrupt a window.
    counts = Counter()
    for s_loss, t_loss, outside_loss in product(range(9), repeat=3):
        if sum(loss < 8 for loss in (s_loss, t_loss, outside_loss)) > 2:
            continue
        for fake in product((False, True), repeat=3):
            reg = None
            samples = 0
            affected = False
            use = None
            for now in range(7):
                if now >= 2 and now in (s_loss, t_loss, outside_loss):
                    affected = True
                honest_t = now < t_loss
                honest_s = now < s_loss
                request = (honest_t and now == 3) or (
                    not honest_t and now in (0, 3, 5) and fake[(0, 3, 5).index(now)])
                saved = reg
                if request and reg is None:
                    samples += 1
                    if not honest_t and honest_s:
                        reg = "relation"
                    elif honest_t and not honest_s:
                        require(now == 3, "early computational comparison")
                        reg = "two secrets"
                    else:
                        reg = "uniform"
                if saved is not None:
                    require(saved == reg, "register overwritten")
                if now == 5:
                    use = reg
            require(samples <= 1, "duplicate public draw")
            if affected:
                counts["interrupted"] += 1
            elif s_loss > 6 and t_loss > 6:
                require(use == "uniform", "honest trigger")
                counts["honest"] += 1
            elif t_loss > 6:
                require(use == "two secrets", "missing honest-T generator")
                counts["honest T"] += 1
            elif s_loss > 6:
                require(use in ("relation", None), "missing honest-S generator")
                counts["pending" if use is None else "honest S"] += 1
    require(len(counts) == 5, "incomplete trigger coverage")
    print("single-trigger role paths", dict(counts))


def packet_windows():
    checked = 0
    for k in range(3, 9):
        for r in range(1, 6):
            # Instantiate the shortest fault-free trace, then audit the
            # lower bound against the event times of the actual posts.
            schedule = [(turn, i) for turn in range(2*r+1)
                        for i in (range(k) if turn % 2 == 0 else reversed(range(k)))]
            clock = {a: n for n, a in enumerate(schedule)}
            posts = defaultdict(list)
            for step, i in schedule:
                for j in range(k):
                    if (i < j and step % 2 == 0) or (j < i and step % 2):
                        posts[i, j].append(clock[step, i])
            for i, j in combinations(range(k), 2):
                for u, v, offset in ((i, j, 0), (j, i, 1)):
                    remaining = set(posts[u, v])
                    for turn in range(offset, 2*r+1, 2):
                        candidates = {time for time in remaining
                                      if clock[turn, u] <= time < clock[turn+offset, v]}
                        require(len(candidates) == 1, "direct evidence window")
                        remaining -= candidates
                        checked += 1
                    require(not remaining, "unaccounted packet")
            require(sum(map(len, posts.values())) == (2*r+1)*comb(k, 2), "sharp packet count")
    print("direct packet windows", checked)


def main():
    scheduling()
    packet_windows()
    echoes_and_guards()
    registrations()
    windows_and_erasure()
    arrays()
    proof_prefixes()
    gate_output_trials()
    check_operators()
    check_recovery()
    more_operators()
    bilinear()
    hybrid_bounds()
    setup_triggers()
    print("PASS finite checks only")


if __name__ == "__main__":
    main()

