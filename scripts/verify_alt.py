"""Standalone exact-arithmetic verification of PROOF.md for Conjecture 5.2 (Sh(A_k, n)).

Verifies from first principles (right permutation action x^(gh) = (x^g)^h):
1. Part (a) power-deck wreath product identification and parity formula (Lemma 1.1).
2. Part (b) Theorem 2.1: Sh(A_4, 2*4^j) = AGL(2j+3, 2), binary coordinates, basis translations,
   6-letter transvection word W = T_{0,1}, and all m(m-1) elementary transvections for m in {3,5,7,9}.
3. Proposition 3.1 coordinate identities across representative (k, s, t).
4. Theorem 4.1 (2-transitivity for k >= 4): constructive word reduction of every x in [kn-1] to 0
   using ONLY sigma^{+-1} and rho_tau with tau in Alt([k-1]), hitting 100% of proof branches.
5. Proposition 5.3 (k = 4 controlled commutator with fpr = 1/2): exact verification on all 4n cards
   for both odd t and t = 2u (u >= 3 odd) across s in {0, 1, 2} and 3 <= t <= 40 (4 not dividing t).
6. Section 6 (k = 3 self-contained proof): Proposition 6.1 (c and c_0), Theorem 6.2 (constructive
   2-transitivity via D_{3,t}), Proposition 6.4 (complete Cameron Table 7.4 scan up to N = 200,000),
   and Proposition 6.5 (exact cycle decompositions and Jordan p-cycles for n in {2, 4, 8, 12}).
7. Burness-Guralnick (2022) Table 1 & affine-exclusion arithmetic checks (Lemma 5.1, Theorem 5.2).
"""

from __future__ import annotations

from collections import deque
from fractions import Fraction
from math import gcd


# ---------------------------------------------------------------------------
# Basic exact right-action permutation primitives
# ---------------------------------------------------------------------------

def make_sigma(k: int, n: int) -> list[int]:
    N = k * n
    p = [0] * N
    for i in range(n):
        for j in range(k):
            p[i + j * n] = i * k + j
    return p


def make_rho(k: int, n: int, tau: list[int]) -> list[int]:
    assert len(tau) == k and sorted(tau) == list(range(k))
    N = k * n
    p = [0] * N
    for i in range(n):
        for j in range(k):
            p[i + j * n] = i + tau[j] * n
    return p


def comp_r(p: list[int], q: list[int]) -> list[int]:
    """Right-action product pq: x^(pq) = (x^p)^q."""
    return [q[p[x]] for x in range(len(p))]


def inv_p(p: list[int]) -> list[int]:
    out = [0] * len(p)
    for i, v in enumerate(p):
        out[v] = i
    return out


def pow_p(p: list[int], e: int) -> list[int]:
    N = len(p)
    if e < 0:
        p = inv_p(p)
        e = -e
    res = list(range(N))
    base = p
    while e > 0:
        if e & 1:
            res = comp_r(res, base)
        base = comp_r(base, base)
        e >>= 1
    return res


def is_even_perm(p: list[int]) -> bool:
    vis = [False] * len(p)
    parity = 0
    for i in range(len(p)):
        if not vis[i]:
            cur = i
            length = 0
            while not vis[cur]:
                vis[cur] = True
                cur = p[cur]
                length += 1
            parity ^= (length - 1) & 1
    return parity == 0


def cycles_of(p: list[int]) -> list[tuple[int, ...]]:
    vis = [False] * len(p)
    out: list[tuple[int, ...]] = []
    for i in range(len(p)):
        if not vis[i]:
            cyc: list[int] = []
            cur = i
            while not vis[cur]:
                vis[cur] = True
                cyc.append(cur)
                cur = p[cur]
            out.append(tuple(cyc))
    return out


def perm_order(p: list[int]) -> int:
    ord_val = 1
    for c in cycles_of(p):
        ord_val = ord_val * len(c) // gcd(ord_val, len(c))
    return ord_val


def fpr(p: list[int]) -> Fraction:
    return Fraction(sum(1 for i, v in enumerate(p) if v == i), len(p))


def prime_factors(m: int) -> list[int]:
    out: list[int] = []
    d = 2
    x = m
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def is_prime(m: int) -> bool:
    if m < 2:
        return False
    d = 2
    while d * d <= m:
        if m % d == 0:
            return False
        d += 1
    return True


def cycle_perm(k: int, cyc: tuple[int, ...]) -> list[int]:
    p = list(range(k))
    for idx in range(len(cyc)):
        p[cyc[idx]] = cyc[(idx + 1) % len(cyc)]
    return p


def gamma_move(k: int, a: int, b: int) -> list[int]:
    assert 0 <= a < k - 1 and 0 <= b < k - 1
    if a == b:
        return list(range(k))
    c = next(v for v in range(k - 1) if v != a and v != b)
    tau = cycle_perm(k, (a, b, c))
    assert is_even_perm(tau) and tau[k - 1] == k - 1 and tau[a] == b
    return tau


# ---------------------------------------------------------------------------
# 1. Part (a) & Lemma 1.1 (Parity)
# ---------------------------------------------------------------------------

def verify_part_a_and_parity() -> None:
    # Check inversion count and parity for 3 <= k <= 10, 1 <= n <= 20
    for k in range(3, 11):
        tau3 = cycle_perm(k, (0, 1, 2))
        for n in range(1, 21):
            sig = make_sigma(k, n)
            rho = make_rho(k, n, tau3)
            assert is_even_perm(rho)
            invs = 0
            N = k * n
            # exact inversion count via parity and direct count on small N
            if N <= 60:
                for x in range(N):
                    sx = sig[x]
                    for y in range(x + 1, N):
                        if sx > sig[y]:
                            invs += 1
                assert invs == (k * (k - 1) * n * (n - 1)) // 4
            expected_even = (((k * (k - 1) * n * (n - 1)) // 4) % 2 == 0)
            assert is_even_perm(sig) == expected_even

    # Verify Part (a) exact group order for (k=3, n=1,3) and (k=4, n=1,4):
    # |A_3 wr C_1| = 3, |A_3 wr C_2| = 18, |A_4 wr C_1| = 12, |A_4 wr C_2| = 288
    def bfs_order(gens: list[list[int]], limit: int) -> int:
        N = len(gens[0])
        ident = tuple(range(N))
        seen = {ident}
        q = deque([ident])
        while q:
            cur = q.popleft()
            for g in gens:
                nxt = tuple(g[cur[i]] for i in range(N))
                if nxt not in seen:
                    seen.add(nxt)
                    assert len(seen) <= limit
                    q.append(nxt)
        return len(seen)

    for k, m, expected_ord in [(3, 1, 3), (3, 2, 18), (4, 1, 12), (4, 2, 288)]:
        n = k ** (m - 1)
        sig = make_sigma(k, n)
        gens = [sig] + [make_rho(k, n, cycle_perm(k, (0, 1, r))) for r in range(2, k)]
        assert bfs_order(gens, expected_ord) == expected_ord

    print("[PASS] 1. Part (a) wreath orders & Lemma 1.1 parity verified.")


# ---------------------------------------------------------------------------
# 2. Part (b) Theorem 2.1: Sh(A_4, 2*4^j) = AGL(2j+3, 2)
# ---------------------------------------------------------------------------

def verify_part_b() -> None:
    tau_v1 = [1, 0, 3, 2]  # (0,1)(2,3) -> t_{e_{m-2}}
    tau_v2 = [2, 3, 0, 1]  # (0,2)(1,3) -> t_{e_{m-1}}
    tau_3c = [0, 2, 3, 1]  # (1,2,3)    -> linear M on (e_{m-2}, e_{m-1})
    assert is_even_perm(tau_v1) and is_even_perm(tau_v2) and is_even_perm(tau_3c)

    for j in range(4):
        m = 2 * j + 3
        n = 2 * (4 ** j)
        N = 4 * n
        assert N == (1 << m)
        sig = make_sigma(4, n)
        sig_inv = inv_p(sig)
        rv1 = make_rho(4, n, tau_v1)
        rv2 = make_rho(4, n, tau_v2)
        r3c = make_rho(4, n, tau_3c)

        # Check binary action of sigma, rv1, rv2, r3c on all 2^m points
        for x in range(N):
            bits = [(x >> b) & 1 for b in range(m)]
            rot = [bits[(b - 2) % m] for b in range(m)]
            assert sig[x] == sum(rot[b] << b for b in range(m))
            assert rv1[x] == (x ^ (1 << (m - 2)))
            assert rv2[x] == (x ^ (1 << (m - 1)))
            b1, b2 = bits[m - 2], bits[m - 1]
            # e_{m-2} -> e_{m-1}, e_{m-1} -> e_{m-2} + e_{m-1}
            nb1 = b2
            nb2 = b1 ^ b2
            bits_lin = bits[:]
            bits_lin[m - 2], bits_lin[m - 1] = nb1, nb2
            assert r3c[x] == sum(bits_lin[b] << b for b in range(m))

        # Check all m basis translations via sigma-conjugation
        half = (m + 1) // 2
        for i in range(m):
            ri = (half * (i + 2)) % m
            ti = comp_r(comp_r(pow_p(sig_inv, ri), rv1), pow_p(sig, ri))
            for x in range(N):
                assert ti[x] == (x ^ (1 << i))

        # Check M_0, M_1 and 6-letter word W = T_{0,1}
        r0 = 1
        r1 = ((m + 3) // 2) % m
        M0 = comp_r(comp_r(pow_p(sig_inv, r0), r3c), pow_p(sig, r0))
        M1 = comp_r(comp_r(pow_p(sig_inv, r1), r3c), pow_p(sig, r1))
        M0i = inv_p(M0)
        M1i = inv_p(M1)
        W = M0i
        for g in (M1, M0i, M1i, M0i, M1):
            W = comp_r(W, g)

        def transvection(a: int, b: int) -> list[int]:
            out = [0] * N
            for x in range(N):
                out[x] = x ^ (1 << b) if ((x >> a) & 1) else x
            return out

        assert W == transvection(0, 1)

        # Adjacent transvections via sigma-conjugation
        adj: dict[tuple[int, int], list[int]] = {}
        for i in range(m):
            r = (half * i) % m
            Ti = comp_r(comp_r(pow_p(sig_inv, r), W), pow_p(sig, r))
            assert Ti == transvection(i, (i + 1) % m)
            adj[(i, (i + 1) % m)] = Ti

        # All m(m-1) elementary transvections via commutators
        trans: dict[tuple[int, int], list[int]] = dict(adj)
        for dist in range(1, m - 1):
            for i in range(m):
                a = i
                b = (i + dist) % m
                c_idx = (i + dist + 1) % m
                Tab = trans[(a, b)]
                Tbc = trans[(b, c_idx)]
                Tac = comp_r(comp_r(comp_r(Tab, Tbc), Tab), Tbc)
                assert Tac == transvection(a, c_idx)
                trans[(a, c_idx)] = Tac
        assert len(trans) == m * (m - 1)

    # Exact BFS group order for m = 3: |AGL(3, 2)| = 8 * 7 * 6 * 4 = 1344
    sig = make_sigma(4, 2)
    gens = [sig, make_rho(4, 2, tau_v1), make_rho(4, 2, tau_3c)]
    ident = tuple(range(8))
    seen = {ident}
    q = deque([ident])
    while q:
        cur = q.popleft()
        for g in gens:
            nxt = tuple(g[cur[i]] for i in range(8))
            if nxt not in seen:
                seen.add(nxt)
                q.append(nxt)
    assert len(seen) == 1344

    print("[PASS] 2. Part (b) Theorem 2.1 (Sh(A_4, 2*4^j) = AGL(2j+3, 2)) verified for m in {3,5,7,9} + exact |AGL(3,2)|=1344.")


# ---------------------------------------------------------------------------
# 3. Theorem 4.1: Constructive 2-transitivity for k >= 4 (all 25 branches)
# ---------------------------------------------------------------------------

def verify_2trans_k_ge_4() -> None:
    branches: dict[str, int] = {}

    def hit(name: str) -> None:
        branches[name] = branches.get(name, 0) + 1

    def test_pair(k: int, n: int) -> int:
        s = 0
        t = n
        while t % k == 0:
            t //= k
            s += 1
        assert t >= 2 and t % k != 0
        N = k * n
        sig = make_sigma(k, n)
        sig_inv = inv_p(sig)

        rho_cache: dict[tuple[int, ...], list[int]] = {}

        def get_rho(tau: list[int]) -> list[int]:
            key = tuple(tau)
            if key not in rho_cache:
                assert is_even_perm(tau) and tau[k - 1] == k - 1
                rho_cache[key] = make_rho(k, n, tau)
            return rho_cache[key]

        def conj_rho(i: int, tau: list[int]) -> list[int]:
            r = get_rho(tau)
            return comp_r(comp_r(pow_p(sig, i), r), pow_p(sig_inv, i))

        def beta(tau: list[int]) -> list[int]:
            return comp_r(comp_r(sig_inv, get_rho(tau)), sig)

        alpha_s = conj_rho(s, cycle_perm(k, (0, 1, 2)))
        alpha_s_inv = conj_rho(s, cycle_perm(k, (0, 2, 1)))
        sig_d = pow_p(sig, s + 1)

        def decode(x: int) -> tuple[list[int], int]:
            q, X = divmod(x, t)
            digs = [0] * (s + 1)
            for idx in range(s + 1):
                digs[idx] = q % k
                q //= k
            return digs, X  # digs[0]=x_0, ..., digs[s]=x_s

        def T_cnt(x: int) -> int:
            digs, _ = decode(x)
            return sum(1 for d in digs if d == k - 1)

        def reduce_T0(x: int) -> int:
            digs, X = decode(x)
            assert all(d < k - 1 for d in digs)
            cur = x
            for idx in range(s + 1):
                if digs[idx] != 0:
                    cur = conj_rho(s - idx, gamma_move(k, digs[idx], 0))[cur]
            assert cur == X
            hit("T0_zero_digits")
            while cur > 0:
                rem = cur % k
                if rem == 0:
                    nxt = sig_inv[cur]
                    hit("T0_r0")
                elif rem < k - 1:
                    nxt = beta(gamma_move(k, rem, 0))[cur]
                    hit("T0_r_mid")
                elif t % k != 1:
                    r_tx = (t + cur) % k
                    nxt = alpha_s_inv[beta(gamma_move(k, r_tx, r_tx - 1))[alpha_s[cur]]]
                    hit("T0_r_k1_t_ne1")
                else:
                    nxt = sig_inv[alpha_s_inv[beta(cycle_perm(k, (0, 1, 2)))[alpha_s[cur]]]]
                    hit("T0_r_k1_t_eq1")
                assert 0 <= nxt < cur
                cur = nxt
            return cur

        def align_xy(x: int) -> int:
            digs, _ = decode(x)
            Tx = sum(1 for d in digs if d == k - 1)
            assert 1 <= Tx <= s
            ell = next(i for i in range(s + 1) if digs[i] != k - 1)
            cur = x
            for _ in range(ell):
                cur = sig_inv[cur]
            Tz = T_cnt(cur)
            assert Tz <= Tx
            if Tz == 0:
                hit("xy_direct_T0")
                return cur
            z_digs, _ = decode(cur)
            j = next(i for i in range(s) if z_digs[i + 1] == k - 1)
            hit("xy_j0" if j == 0 else "xy_j_pos")
            for _ in range(j):
                u_digs, U = decode(cur)
                u0 = u_digs[0]
                assert u0 < k - 1
                if (u0 * t + U) % k != k - 1:
                    cur = sig_inv[cur]
                    hit("xy_shift_direct")
                else:
                    b_r = 1 if u0 == 0 else u0 - 1
                    cur = sig_inv[conj_rho(s, gamma_move(k, u0, b_r))[cur]]
                    hit("xy_shift_adj")
                assert T_cnt(cur) == Tz
            w_digs, _ = decode(cur)
            assert w_digs[0] < k - 1 and w_digs[1] == k - 1
            cur = conj_rho(s, gamma_move(k, w_digs[0], 0))[cur]
            y_digs, _ = decode(cur)
            assert y_digs[0] == 0 and y_digs[1] == k - 1 and T_cnt(cur) == Tz <= Tx
            return cur

        def drop_T(x: int) -> int:
            Tx = T_cnt(x)
            assert Tx >= 1
            if Tx == s + 1:
                cur = x
                while T_cnt(cur) == s + 1:
                    nxt = sig_d[cur]
                    assert nxt < cur
                    cur = nxt
                    hit("Ts_step")
                return cur
            cur = align_xy(x)
            if T_cnt(cur) < Tx:
                return cur
            digs, X = decode(cur)
            assert digs[0] == 0 and digs[1] == k - 1
            if t % k != k - 1:
                # Case 1
                if X % k != k - 1:
                    z = beta(gamma_move(k, X % k, 0))[cur]
                    hit("C1A_X_ne_k1")
                else:
                    tau = gamma_move(k, (t + X) % k, t % k)
                    z = alpha_s_inv[beta(tau)[alpha_s[cur]]]
                    hit("C1A_X_eq_k1")
                _, Z = decode(z)
                assert Z % k == 0
                y1 = sig_inv[sig_inv[z]]
                if T_cnt(y1) < Tx:
                    hit("C1B_sigma2")
                    return y1
                y2 = sig_inv[sig_inv[alpha_s[z]]]
                if T_cnt(y2) < Tx:
                    hit("C1B_alpha_sigma2")
                    return y2
                # Subcase 1C
                if Z == 0:
                    z = beta(cycle_perm(k, (1, 0, 2)))[alpha_s[z]]
                    _, Z = decode(z)
                    assert Z == t - 1 and Z % k == 0 and Z // k >= 2
                    hit("C1C_Z0_redirect")
                if Z // k == 1:
                    y = sig_inv[sig_inv[alpha_s_inv[beta(cycle_perm(k, (2, 0, 1)))[alpha_s[z]]]]]
                    assert T_cnt(y) == Tx - 1
                    hit("C1C_Zk_eq1")
                    return y
                assert Z // k >= 2
                tau = gamma_move(k, t % k, (t % k) - 1)
                mu = cycle_perm(k, (k - 2, k - 3, 0))
                y = sig_inv[sig_inv[alpha_s[sig[beta(mu)[sig_inv[alpha_s_inv[beta(tau)[alpha_s[z]]]]]]]]]
                assert T_cnt(y) == Tx - 1
                hit("C1C_Zk_ge2")
                return y
            else:
                # Case 2
                if X % k == k - 1:
                    t1 = cycle_perm(k, (k - 2, k - 3, 0))
                    t2 = cycle_perm(k, (k - 2, 0, 1))
                    u = sig_inv[beta(t2)[alpha_s_inv[beta(t1)[alpha_s[cur]]]]]
                    hit("C2A_u_X_eq_k1")
                else:
                    u = sig_inv[beta(gamma_move(k, X % k, 0))[cur]]
                    hit("C2A_u_X_ne_k1")
                if (t + X) % k == k - 1:
                    v = sig_inv[alpha_s[beta(cycle_perm(k, (0, 1, 2)))[cur]]]
                    hit("C2B_v_tX_eq_k1")
                else:
                    v = sig_inv[beta(gamma_move(k, (t + X) % k, 0))[alpha_s[cur]]]
                    hit("C2B_v_tX_ne_k1")
                y1 = sig_inv[u]
                if T_cnt(y1) < Tx:
                    hit("C2C_u_sigma")
                    return y1
                y2 = sig_inv[v]
                if T_cnt(y2) < Tx:
                    hit("C2C_v_sigma")
                    return y2
                mu = cycle_perm(k, (k - 2, k - 3, 0))
                y = sig_inv[sig_inv[alpha_s_inv[sig[beta(mu)[sig_inv[alpha_s[sig[u]]]]]]]]
                assert T_cnt(y) == Tx - 1
                hit("C2C_hard")
                return y

        # Check all x in [N-1] reduce to 0, and verify kn-1 is fixed by H_A generators
        assert sig[N - 1] == N - 1 and alpha_s[N - 1] == N - 1
        for x in range(N - 1):
            cur = x
            while T_cnt(cur) > 0:
                nxt = drop_T(cur)
                assert T_cnt(nxt) < T_cnt(cur)
                cur = nxt
            assert reduce_T0(cur) == 0
        return N - 1

    total_elems = 0
    pairs = 0
    for k in range(4, 9):
        for n in range(2, 40):
            # skip powers of k
            tmp = n
            while tmp % k == 0:
                tmp //= k
            if tmp == 1:
                continue
            total_elems += test_pair(k, n)
            pairs += 1
    # Targeted pairs hitting every hard branch including Z=0 redirect, C2C_v_sigma, and Case 2C hard
    for k, n in [
        (4, 4 * 11),
        (4, 4**2 * 11),
        (4, 4**2 * 17),
        (4, 4**2 * 15),
        (4, 4**2 * 18),
        (5, 5**2 * 26),
        (5, 5**2 * 24),
    ]:
        total_elems += test_pair(k, n)
        pairs += 1

    assert len(branches) == 25, f"Expected 25 branches, got {len(branches)}: {sorted(branches)}"
    print(f"[PASS] 3. Theorem 4.1 (2-transitivity for k >= 4): {pairs} pairs, {total_elems} elements reduced to 0, 25/25 branches hit.")


# ---------------------------------------------------------------------------
# 4. Proposition 5.3: k = 4 Controlled Commutator with fpr = 1/2
# ---------------------------------------------------------------------------

def verify_k4_commutator() -> None:
    tau1 = [2, 3, 0, 1]  # (0,2)(1,3)
    tau2 = [1, 0, 3, 2]  # (0,1)(2,3)
    gamma = [2, 0, 1, 3]  # (0,2,1)
    assert is_even_perm(tau1) and is_even_perm(tau2) and is_even_perm(gamma)

    count_odd = 0
    count_even = 0
    for s in range(3):
        d = s + 1
        for t in range(3, 41):
            if t % 4 == 0:
                continue
            n = (4 ** s) * t
            sig = make_sigma(4, n)
            sig_d = pow_p(sig, d)
            sig_di = inv_p(sig_d)
            r_tau1 = make_rho(4, n, tau1)
            r_gamma = make_rho(4, n, gamma)
            r_gamma_i = inv_p(r_gamma)

            if t % 2 == 1:
                u_d = comp_r(comp_r(sig_d, r_tau1), sig_di)
                h = comp_r(u_d, r_tau1)
                c = comp_r(comp_r(comp_r(h, r_gamma), inv_p(h)), r_gamma_i)
                # Pointwise check against Proposition 5.3 Case 1
                for a in range(4):
                    for B in range(4 ** s):
                        for X in range(t):
                            x = (a * (4 ** s) + B) * t + X
                            shift = -1 if a == 0 else (1 if a == 2 else 0)
                            expected = (a * (4 ** s) + B) * t + ((X + shift) % t)
                            assert c[x] == expected
                assert perm_order(c) == t and fpr(c) == Fraction(1, 2)
                for p in prime_factors(t):
                    assert p >= 3
                    xp = pow_p(c, t // p)
                    assert perm_order(xp) == p and fpr(xp) == Fraction(1, 2)
                count_odd += 1
            else:
                u = t // 2
                assert u >= 3 and u % 2 == 1
                r_tau2 = make_rho(4, n, tau2)
                u_d = comp_r(comp_r(sig_d, r_tau2), sig_di)
                h = comp_r(u_d, r_tau1)
                c = comp_r(comp_r(comp_r(h, r_gamma), inv_p(h)), r_gamma_i)
                for a in range(4):
                    for B in range(4 ** s):
                        for eps in (0, 1):
                            for Y in range(u):
                                X = eps * u + Y
                                x = (a * (4 ** s) + B) * t + X
                                shift = -1 if a == 0 else (1 if a == 2 else 0)
                                expected = (a * (4 ** s) + B) * t + (eps * u + ((Y + shift) % u))
                                assert c[x] == expected
                assert perm_order(c) == u and fpr(c) == Fraction(1, 2)
                for p in prime_factors(u):
                    assert p >= 3
                    xp = pow_p(c, u // p)
                    assert perm_order(xp) == p and fpr(xp) == Fraction(1, 2)
                count_even += 1

    print(f"[PASS] 4. Proposition 5.3 (k = 4 controlled commutator): verified {count_odd} odd-t and {count_even} even-t pairs (all fpr = 1/2).")


# ---------------------------------------------------------------------------
# 5. Section 6: k = 3 Self-Contained Proof (Commutator, 2-Trans, Table 7.4, Jordan)
# ---------------------------------------------------------------------------

def verify_k3_section() -> None:
    rho_tau = [1, 2, 0]

    # 5a. Proposition 6.1 & Theorem 6.2
    checked_k3 = 0
    for s in range(3):
        d = s + 1
        for t in [2, 4, 5, 7, 8, 10, 11, 13, 16]:
            n = (3 ** s) * t
            N = 3 * n
            sig = make_sigma(3, n)
            sig_inv = inv_p(sig)
            rho = make_rho(3, n, rho_tau)
            rho_inv = inv_p(rho)
            sig_d = pow_p(sig, d)
            v_d = comp_r(comp_r(sig_d, rho), inv_p(sig_d))
            c = comp_r(comp_r(comp_r(inv_p(v_d), rho_inv), v_d), rho)
            r = t % 3
            c0 = comp_r(comp_r(rho_inv, c), rho) if r == 1 else comp_r(comp_r(rho, c), rho_inv)
            assert perm_order(c) == t and fpr(c) == Fraction(1, 3)
            assert c0[0] == 0 and perm_order(c0) == t and fpr(c0) == Fraction(1, 3)

            # Verify exact shifts of c0 on every card
            for a in range(3):
                for B in range(3 ** s):
                    for X in range(t):
                        x = (a * (3 ** s) + B) * t + X
                        if a == 0:
                            sh = 0
                        elif r == 1:
                            sh = -1 if a == 1 else 1
                        else:
                            sh = 1 if a == 1 else -1
                        assert c0[x] == (a * (3 ** s) + B) * t + ((X + sh) % t)

            # Constructive Theorem 6.2 check on every x in [3n] \ {0}
            target = (3 ** d - 1) * t  # (2,...,2; 0)
            j_map = {0: 1, 1: (1 if r == 1 else 0), 2: t - 1}
            for x in range(1, N):
                cur = x
                while cur < n:
                    cur = sig[cur]
                for _ in range(2 * d):
                    q, X = divmod(cur, t)
                    y0 = q % 3
                    want = j_map[y0]
                    # Apply powers of c0 until X == want
                    while cur % t != want:
                        cur = c0[cur]
                    cur = sig_inv[cur]
                assert cur // t == 3 ** d - 1
                while cur != target:
                    cur = c0[cur]
            checked_k3 += 1

    # 5b. Proposition 6.4: Complete Cameron Table 7.4 check for all 3-smooth N = 3^{s+1} 2^j <= 200,000
    def is_prime_power(q: int) -> bool:
        return q >= 2 and len(prime_factors(q)) == 1

    def is_3smooth_6mul(N: int) -> bool:
        if N % 6 != 0:
            return False
        m = N
        while m % 2 == 0:
            m //= 2
        while m % 3 == 0:
            m //= 3
        return m == 1

    survivors: set[int] = set()
    LIMIT = 200_000
    # Sp(2m, 2), m >= 3
    m = 3
    while True:
        n_minus = (1 << (m - 1)) * ((1 << m) - 1)
        if n_minus > LIMIT:
            break
        for eps in (-1, 1):
            N = (1 << (m - 1)) * ((1 << m) + eps)
            if N <= LIMIT and is_3smooth_6mul(N):
                survivors.add(N)
        m += 1
    # PSU(3, q), q >= 3
    q = 3
    while q ** 3 + 1 <= LIMIT:
        if is_prime_power(q):
            N = q ** 3 + 1
            if is_3smooth_6mul(N):
                survivors.add(N)
        q += 1
    # PSL(d, q), d >= 2, q odd >= 3, checking Lemma 6.3 fpr == 1/3
    for q in range(3, LIMIT):
        if q % 2 == 0 or not is_prime_power(q):
            continue
        N = 1 + q
        d = 2
        while N <= LIMIT:
            if not (d == 2 and q <= 3) and is_3smooth_6mul(N):
                # Check if any PGL involution has fpr = 1/3
                for a in range(1, d):
                    b = d - a
                    if Fraction(q ** a + q ** b - 2, q ** d - 1) == Fraction(1, 3):
                        survivors.add(N)
                # Check semilinear involution if q is a square
                q0 = int(round(q ** 0.5))
                if q0 * q0 == q and Fraction(q0 + 1, q0 ** d + 1) == Fraction(1, 3):
                    survivors.add(N)
            N = N * q + 1
            d += 1
    # Sporadic / isolated rows of Cameron Table 7.4
    for N in (11, 12, 15, 22, 23, 24, 28, 176, 276):
        if is_3smooth_6mul(N):
            survivors.add(N)
    assert survivors == {6, 12, 24, 36}, f"Unexpected survivors: {survivors}"

    # 5c. Proposition 6.5: Exact Jordan certificates for n in {2, 4, 8, 12}
    certs = [
        (2, 1, 3, 2, (1, 5)),
        (4, 2, 3, 7, (2, 9, 6, 3, 10, 11, 8)),
        (8, 1, 3, 17, (0, 12, 11, 10, 2, 17, 8, 21, 18, 15, 14, 13, 9, 1, 16, 6, 3)),
        (12, 3, 20, 23, (0, 4, 7, 31, 3, 22, 11, 21, 32, 14, 18, 2, 1, 25, 35, 12, 15, 26, 8, 23, 10, 29, 19)),
    ]
    for n, a_pow, exp, p, expected_cyc in certs:
        N = 3 * n
        assert is_prime(p) and p <= N - 3
        sig = make_sigma(3, n)
        rho = make_rho(3, n, rho_tau)
        w = comp_r(pow_p(sig, a_pow), rho)
        wp = pow_p(w, exp)
        nontriv = [c for c in cycles_of(wp) if len(c) > 1]
        assert len(nontriv) == 1 and nontriv[0] == expected_cyc, f"Mismatch for n={n}: {nontriv}"

    print(f"[PASS] 5. Section 6 (k = 3): {checked_k3} (s,t) pairs constructively 2-transitive, Table 7.4 survivors = {{6,12,24,36}}, all 4 Jordan cycles exact.")


# ---------------------------------------------------------------------------
# 6. Lemma 5.1 & Theorem 5.2 arithmetic checks
# ---------------------------------------------------------------------------

def verify_bg_and_affine_arithmetic() -> None:
    # Burness-Guralnick Table 1 row 1: 1/(q-1) + (q-3)/(q^2-1) == 2/(q+1) <= 2/9 < 1/3 for q >= 8
    for q in range(8, 200):
        val = Fraction(1, q - 1) + Fraction(q - 3, q * q - 1)
        assert val == Fraction(2, q + 1) <= Fraction(2, 9) < Fraction(1, 3)
    # Row 4: (k-3)/k != 5/14 for all integers k >= 5; 1/2 != 5/14
    for k in range(5, 500):
        assert Fraction(k - 3, k) != Fraction(5, 14)
    assert Fraction(1, 2) != Fraction(5, 14)
    # Affine equation p^{b-a}(p^a - 1) = 3 has no solution with k = p^b >= 5
    for p in [2, 3, 5, 7, 11, 13]:
        for b in range(1, 12):
            if p ** b < 5:
                continue
            for a in range(1, b + 1):
                assert (p ** (b - a)) * (p ** a - 1) != 3
    print("[PASS] 6. Burness-Guralnick Table 1 & affine-exclusion arithmetic checks verified.")


def main() -> None:
    verify_part_a_and_parity()
    verify_part_b()
    verify_2trans_k_ge_4()
    verify_k4_commutator()
    verify_k3_section()
    verify_bg_and_affine_arithmetic()
    print("\nALL EXACT-ARITHMETIC VERIFICATIONS OF PROOF.md PASSED.")


if __name__ == "__main__":
    main()
