#!/usr/bin/env python3
"""Small-case checks for the note "Two XOR lemmas for deterministic
communication in restricted models".

Standard library only.  Linear programs are solved with an exact simplex over
fractions.Fraction, and each optimum is certified by an explicit primal and
dual solution whose feasibility and equal objective values are checked
exactly.  Quantities that involve natural logarithms (the constants H_m and C
of Theorem 2) are compared in floating point with a margin of 1e-9; this is
stated where it happens.

What this script does: it computes the quantities of the note (q, W_lambda,
rank, D, h, L, the two-message cost, the minimum cost of Bob-local protocols)
by brute force on small sign matrices and small k, and checks the inequalities
and examples of the note on these instances.  What it does not do: it does not
prove the theorems.  At these sizes the constants H and C are far from being
attained, so the computations test the components of the proofs and the
examples, not the strength of the bounds.

Usage:
    python3 verify.py          # default checks (well under a minute)
    python3 verify.py --deep   # adds 3x3 matrices with k = 2 and more LPs
Exit code 0 means that every check passed.
"""

import itertools
import math
import random
import sys
import time
from fractions import Fraction as Fr
from functools import lru_cache

DEEP = "--deep" in sys.argv[1:]
FAILURES = []
COUNTS = {}


def check(cond, name, detail=""):
    COUNTS[name] = COUNTS.get(name, 0) + 1
    if not cond:
        FAILURES.append((name, detail))
        if len(FAILURES) <= 20:
            print("  FAIL:", name, detail)


# ---------------------------------------------------------------------------
# Basic objects: sign matrices as tuples of tuples of +1/-1.
# ---------------------------------------------------------------------------

def all_sign_matrices(r, c):
    for bits in itertools.product((1, -1), repeat=r * c):
        yield tuple(tuple(bits[i * c:(i + 1) * c]) for i in range(r))


def kron(M1, M2):
    return tuple(
        tuple(a * b for a in row1 for b in row2)
        for row1 in M1 for row2 in M2)


def kron_power(M, k):
    P = M
    for _ in range(k - 1):
        P = kron(P, M)
    return P


def transpose(M):
    return tuple(zip(*M))


def from_bool(F):
    """Sign matrix (-1)^F of a 0/1 matrix F."""
    return tuple(tuple(-1 if v else 1 for v in row) for row in F)


def rank(M):
    A = [[Fr(v) for v in row] for row in M]
    rk = 0
    rows, cols = len(A), len(A[0])
    for c in range(cols):
        piv = next((r for r in range(rk, rows) if A[r][c] != 0), None)
        if piv is None:
            continue
        A[rk], A[piv] = A[piv], A[rk]
        for r in range(rows):
            if r != rk and A[r][c] != 0:
                t = A[r][c] / A[rk][c]
                A[r] = [a - t * b for a, b in zip(A[r], A[rk])]
        rk += 1
    return rk


def subsets(n):
    """Nonempty subsets of range(n) as bitmasks."""
    return range(1, 1 << n)


def members(mask):
    out, i = [], 0
    while mask:
        if mask & 1:
            out.append(i)
        mask >>= 1
        i += 1
    return out


def norm_vec(v):
    """A vector of +-1 up to a global sign."""
    return v if v[0] == 1 else tuple(-a for a in v)


def q(M, S, cols=None):
    """Number of projective classes of columns of M[S, cols] (S a list)."""
    if cols is None:
        cols = range(len(M[0]))
    return len({norm_vec(tuple(M[x][y] for x in S)) for y in cols})


def m_proj(M):
    return len({norm_vec(row) for row in M})


def clog2(n):
    """ceil(log2 n) for an integer n >= 1."""
    return (n - 1).bit_length()


def harmonic(m):
    return sum(Fr(1, j) for j in range(1, m + 1))


# ---------------------------------------------------------------------------
# Exact LP: maximize c.x subject to A x <= b, x >= 0, with b >= 0.
# Returns (value, x, y) where y >= 0 is an optimal dual solution
# (A^T y >= c, b.y = value).  The certificate is re-checked by the caller.
# ---------------------------------------------------------------------------

def lp_max(c, A, b):
    m, n = len(A), len(c)
    assert all(bi >= 0 for bi in b)
    T = [[Fr(v) for v in A[i]] + [Fr(int(i == j)) for j in range(m)] + [Fr(b[i])]
         for i in range(m)]
    z = [Fr(-v) for v in c] + [Fr(0)] * m + [Fr(0)]
    basis = [n + i for i in range(m)]
    while True:
        enter = next((j for j in range(n + m) if z[j] < 0), None)
        if enter is None:
            break
        best, leave = None, None
        for i in range(m):
            if T[i][enter] > 0:
                ratio = T[i][-1] / T[i][enter]
                if best is None or ratio < best or (ratio == best and basis[i] < basis[leave]):
                    best, leave = ratio, i
        assert leave is not None, "unbounded LP"
        pv = T[leave][enter]
        T[leave] = [v / pv for v in T[leave]]
        for i in range(m):
            if i != leave and T[i][enter] != 0:
                t = T[i][enter]
                T[i] = [a - t * bb for a, bb in zip(T[i], T[leave])]
        t = z[enter]
        z = [a - t * bb for a, bb in zip(z, T[leave])]
        basis[leave] = enter
    x = [Fr(0)] * n
    for i, bv in enumerate(basis):
        if bv < n:
            x[bv] = T[i][-1]
    y = [z[n + i] for i in range(m)]
    value = z[-1]
    return value, x, y


def lp_certified(c, A, b, name):
    value, x, y = lp_max(c, A, b)
    ok = all(v >= 0 for v in x) and all(v >= 0 for v in y)
    ok = ok and all(sum(Fr(A[i][j]) * x[j] for j in range(len(c))) <= b[i] for i in range(len(A)))
    ok = ok and all(sum(Fr(A[i][j]) * y[i] for i in range(len(A))) >= c[j] for j in range(len(c)))
    ok = ok and sum(Fr(ci) * xi for ci, xi in zip(c, x)) == value
    ok = ok and sum(Fr(bi) * yi for bi, yi in zip(b, y)) == value
    check(ok, name + ": LP primal/dual certificate")
    return value


# ---------------------------------------------------------------------------
# Section 2.5: W_lambda(M) = max { sum_x p_x : p >= 0, p(S) <= q(S)^lambda }
#            = min { sum_S w_S q(S)^lambda : w a fractional cover of X }.
# The dual solution returned by the LP is the optimal fractional cover.
# ---------------------------------------------------------------------------

_W_CACHE = {}


def W(M, lam=1, rows=None, cols=None):
    if rows is None:
        rows = tuple(range(len(M)))
    if cols is None:
        cols = tuple(range(len(M[0])))
    key = (M, lam, rows, cols)
    if key in _W_CACHE:
        return _W_CACHE[key]
    n = len(rows)
    A, b = [], []
    for S in subsets(n):
        mem = members(S)
        A.append([1 if j in mem else 0 for j in range(n)])
        b.append(Fr(q(M, [rows[j] for j in mem], cols)) ** lam)
    val = lp_certified([1] * n, A, b, "W_lambda")
    _W_CACHE[key] = val
    return val


# ---------------------------------------------------------------------------
# Brute-force protocol complexities on rectangles (row mask, column mask).
#   D: monochromatic leaves; h: phase (rank-one) leaves, minimum depth;
#   L: phase leaves, minimum number of nonempty leaves.
# Splits with an empty child are never useful and are not enumerated.
# ---------------------------------------------------------------------------

def proper_splits(mask):
    """Unordered splits of mask into two nonempty parts (each once)."""
    mem = members(mask)
    if len(mem) < 2:
        return
    first = 1 << mem[0]
    rest = mask & ~first
    sub = rest
    while True:
        part = sub | first
        if part != mask:
            yield part, mask & ~part
        if sub == 0:
            break
        sub = (sub - 1) & rest


class Rect:
    def __init__(self, M):
        self.M = M
        self.r, self.c = len(M), len(M[0])
        self.D = lru_cache(maxsize=None)(self._D)
        self.h = lru_cache(maxsize=None)(self._h)
        self.L = lru_cache(maxsize=None)(self._L)

    def mono(self, S, B):
        return len({self.M[x][y] for x in members(S) for y in members(B)}) == 1

    def phase(self, S, B):
        # rank one <=> all rows projectively equal on B
        return q(transpose(self.M), members(B), members(S)) == 1

    def _splits(self, S, B):
        for S0, S1 in proper_splits(S):
            yield (S0, B), (S1, B)
        for B0, B1 in proper_splits(B):
            yield (S, B0), (S, B1)

    def _D(self, S, B):
        if self.mono(S, B):
            return 0
        return 1 + min(max(self.D(*u), self.D(*v)) for u, v in self._splits(S, B))

    def _h(self, S, B):
        if self.phase(S, B):
            return 0
        return 1 + min(max(self.h(*u), self.h(*v)) for u, v in self._splits(S, B))

    def _L(self, S, B):
        if self.phase(S, B):
            return 1
        return min(self.L(*u) + self.L(*v) for u, v in self._splits(S, B))

    def full(self):
        return (1 << self.r) - 1, (1 << self.c) - 1


def DhL(M):
    R = Rect(M)
    S, B = R.full()
    d = R.D(S, B)
    h = R.h(S, B)
    L = R.L(S, B)
    return d, h, L, R


# ---------------------------------------------------------------------------
# Two-message cost T_2^{ph,AB}(M) (Section 2.3).
# Alice's message partitions the rows into cells A_t; with Alice's word of
# length a_t, Bob needs q(A_t) words of length <= T - a_t (rank-one leaves
# <=> columns projectively equal on A_t), possible iff q(A_t) <= 2^(T - a_t).
# Taking a_t = T - ceil(log2 q(A_t)), Kraft's inequality for Alice's code
# reads sum_t 2^ceil(log2 q(A_t)) <= 2^T.  So
#   T_2 = min over set partitions of ceil(log2 sum_t 2^ceil(log2 q(A_t))).
# ---------------------------------------------------------------------------

def set_partitions(items):
    if not items:
        yield []
        return
    first, rest = items[0], items[1:]
    for part in set_partitions(rest):
        for i in range(len(part)):
            yield part[:i] + [[first] + part[i]] + part[i + 1:]
        yield [[first]] + part


def T2(M):
    n = len(M)
    qc = {}
    for S in subsets(n):
        qc[S] = 1 << clog2(q(M, members(S)))
    best = None
    for part in set_partitions(list(range(n))):
        tot = sum(qc[sum(1 << x for x in cell)] for cell in part)
        t = clog2(tot)
        if best is None or t < best:
            best = t
    return best


# ---------------------------------------------------------------------------
# Bob-local protocols for f^{xor k} (Section 2.4), k = 2 or 3.
# State: Alice's set A (bitmask over X^k), Bob's box (B_1, ..., B_k).
# A node of Alice splits A arbitrarily; a node of Bob on coordinate j splits
# B_j arbitrarily.  phase leaf <=> the sign matrix of f^{xor k} on A x box has
# rank one.  cost(a, b) = a + gamma * b along a path; the DP returns the
# minimum over protocols of the maximum over reached leaves.
# ---------------------------------------------------------------------------

class BobLocal:
    def __init__(self, M, k):
        self.M, self.k = M, k
        self.nx, self.ny = len(M), len(M[0])
        self.xs = list(itertools.product(range(self.nx), repeat=k))
        self.class_cache = {}

    def classes(self, box):
        """For the box, map each x in X^k to its projective row class."""
        if box in self.class_cache:
            return self.class_cache[box]
        ys = list(itertools.product(*[members(Bj) for Bj in box]))
        ids, cls = {}, []
        for x in self.xs:
            v = norm_vec(tuple(math.prod(self.M[x[i]][y[i]] for i in range(self.k)) for y in ys))
            cls.append(ids.setdefault(v, len(ids)))
        masks = {}
        for idx, cid in enumerate(cls):
            masks[cid] = masks.get(cid, 0) | (1 << idx)
        res = list(masks.values())
        self.class_cache[box] = res
        return res

    def is_phase(self, A, box):
        return any(A & ~cm == 0 for cm in self.classes(box))

    def solve(self, gamma):
        memo = {}

        def V(A, box):
            key = (A, box)
            if key in memo:
                return memo[key]
            if self.is_phase(A, box):
                memo[key] = 0
                return 0
            best = math.inf
            for A0, A1 in proper_splits(A):
                v = 1 + max(V(A0, box), V(A1, box))
                if v < best:
                    best = v
            for j in range(self.k):
                for B0, B1 in proper_splits(box[j]):
                    b0 = box[:j] + (B0,) + box[j + 1:]
                    b1 = box[:j] + (B1,) + box[j + 1:]
                    v = gamma + max(V(A, b0), V(A, b1))
                    if v < best:
                        best = v
            memo[key] = best
            return best

        full_A = (1 << len(self.xs)) - 1
        full_B = tuple([(1 << self.ny) - 1] * self.k)
        return V(full_A, full_B)


# ---------------------------------------------------------------------------
# Checks
# ---------------------------------------------------------------------------

def check_lemma_4_1():
    """Lemma 4.1 on all pairs of 2x2 sign matrices and all nonempty A."""
    mats = list(all_sign_matrices(2, 2))
    pairs = list(itertools.product(range(2), repeat=2))
    for M1, M2 in itertools.product(mats, mats):
        M = kron(M1, M2)
        for A in subsets(4):
            Arows = [pairs[i] for i in members(A)]
            S1 = sorted({x[0] for x in Arows})
            Q1 = q(M1, S1)
            Q2 = max(q(M2, sorted({x[1] for x in Arows if x[0] == u})) for u in S1)
            qA = q(M, [2 * x[0] + x[1] for x in Arows])
            check(qA >= Q1 * Q2, "Lemma 4.1 (ordered fibres)", (M1, M2, A))
            if len(Arows) == len(S1) * len({x[1] for x in Arows}):
                check(qA == q(M1, S1) * q(M2, sorted({x[1] for x in Arows})),
                      "Lemma 4.1 (product case)", (M1, M2, A))


def check_multiplicativity():
    """Theorem 1(a): W_lambda(M1 (x) M2) = W_lambda(M1) W_lambda(M2)."""
    m22 = list(all_sign_matrices(2, 2))
    for M1, M2 in itertools.product(m22, m22):
        for lam in (0, 1, 2):
            check(W(kron(M1, M2), lam) == W(M1, lam) * W(M2, lam),
                  "Theorem 1(a) on 2x2 (x) 2x2, lambda in {0,1,2}", (M1, M2, lam))
    rng = random.Random(1)
    m23 = list(all_sign_matrices(2, 3))
    for _ in range(40):
        M1, M2 = rng.choice(m23), rng.choice(m23)
        check(W(kron(M1, M2)) == W(M1) * W(M2), "Theorem 1(a) on 2x3 (x) 2x3", (M1, M2))
    # three or more factors, and a 3x3 factor
    m33 = list(all_sign_matrices(3, 3))
    for _ in range(3 if not DEEP else 20):
        M1, M2, M3 = rng.choice(m22), rng.choice(m22), rng.choice(m22)
        check(W(kron(kron(M1, M2), M3)) == W(M1) * W(M2) * W(M3),
              "Theorem 1(a) with three 2x2 factors", (M1, M2, M3))
    for _ in range(8 if not DEEP else 100):
        M1, M2 = rng.choice(m33), rng.choice(m22)
        check(W(kron(M1, M2), 2) == W(M1, 2) * W(M2, 2), "Theorem 1(a) on 3x3 (x) 2x2, lambda = 2", (M1, M2))
        check(W(kron(M1, M2)) == W(M1) * W(M2), "Theorem 1(a) on 3x3 (x) 2x2", (M1, M2))


def check_theorem_1_single(mats, label):
    """Theorem 1(b) and Lemma 4.3 on one copy."""
    for M in mats:
        R, m, w = rank(M), m_proj(M), W(M)
        d, h, L, _ = DhL(M)
        t2 = T2(M)
        Hm = harmonic(m)
        check(R <= w, "Theorem 1(b): rank <= W", (label, M))
        check(m <= 2 ** (R - 1), "Theorem 1(b): m_proj <= 2^(R-1)", (label, M))
        check(Hm <= R, "Lemma 4.5: H_m <= R", (label, M))
        check(2 ** t2 >= w, "Theorem 1(b): log2 W <= T_2", (label, M))
        check(2 ** t2 <= 4 * w * Hm, "Theorem 1(b): T_2 <= log2 W + log2 H_m + 2", (label, M))
        check(2 ** d <= 16 * w * Hm, "Theorem 1(b): D <= log2 W + log2 H_m + 4", (label, M))
        check(h <= d <= h + 2, "Section 2.2: h <= D <= h + 2", (label, M))
        check((h == 0) == (R == 1), "Section 2.2: h = 0 iff rank 1", (label, M))
        check(3 ** h <= L * L * 2 ** h, "Lemma 5.6: h <= (2/log2(3/2)) log2 L", (label, M))
        check(L <= 2 ** h, "L <= 2^h", (label, M))
        # Lemma 4.3: W is unchanged by the projective row quotient
        reps, seen = [], set()
        for row in M:
            if norm_vec(row) not in seen:
                seen.add(norm_vec(row))
                reps.append(row)
        check(W(tuple(reps)) == w, "Lemma 4.3: W(M) = W(quotient)", (label, M))


def check_theorem_1_copies(mats, k, label):
    """Theorem 1(c), (d) (finite form) for k copies of M (and mixed pairs)."""
    for M in mats:
        w = W(M)
        d = DhL(M)[0]
        P = kron_power(M, k)
        t2 = T2(P)
        check(2 ** t2 >= w ** k, "Theorem 1(c): T_2(M^(x)k) >= k log2 W", (label, k, M))
        check(Fr(2) ** (d - 4) <= w * w, "Theorem 1(c): log2 W >= (D - 4)/2", (label, M))
        Hmk = harmonic(m_proj(P))
        check(2 ** t2 <= 4 * w ** k * Hmk,
              "Theorem 1(d), finite form: T_2 <= k log2 W + log2 H_{m^k} + 2", (label, k, M))


def check_theorem_1_mixed():
    m22 = list(all_sign_matrices(2, 2))
    m23 = list(all_sign_matrices(2, 3))
    rng = random.Random(2)
    for _ in range(60):
        M1, M2 = rng.choice(m22), rng.choice(m23)
        check(2 ** T2(kron(M1, M2)) >= W(M1) * W(M2),
              "Theorem 1(c), different functions", (M1, M2))


def check_theorem_2(mats, k, label):
    """Theorem 2(a) (path inequality) and 2(b) by exact DP over all
    Bob-local protocols for f^{xor k}.  Logarithms in floating point."""
    for M in mats:
        R = rank(M)
        d, h, L, _ = DhL(M)
        nx = len(M)
        H = float(harmonic(nx))
        C = H * (1 + math.log(L))
        gamma = 1 + math.log2(C)
        BL = BobLocal(M, k)
        tph = BL.solve(1)
        path = BL.solve(gamma)
        rhs = k * (math.log2(L) - math.log2(H))
        check(path >= rhs - 1e-9, "Theorem 2(a): path inequality", (label, k, M, path, rhs))
        check(tph >= k * math.log2(R) - 1e-9, "Fact 2.2: T_ph >= k log2 rank", (label, M))
        if h >= 1:
            check(tph >= k * d / (26 * math.log2(d)) - 1e-9 if d >= 2 else True,
                  "Theorem 2(b): T >= (1/26) k D / log2 D", (label, M))
        check(tph >= k * h / (26 * math.log2(h + 2)) - 1e-9,
              "Theorem 2(b): T >= (1/26) k h / log2(h + 2)", (label, M))
        check(tph <= k * h, "upper bound: k copies one after another", (label, M))


def check_lemmas_5_2_5_3(mats):
    """Lemma 5.2 and Lemma 5.3 (in the support-function form used in the
    proof) by exact LP; the constants H and C are compared in floating point."""
    rng = random.Random(3)
    for M in mats:
        R = Rect(M)
        nx, ny = len(M), len(M[0])
        Lf = R.L((1 << nx) - 1, (1 << ny) - 1)
        Hx = harmonic(nx)

        def N(Bmask, z):
            A, b = [], []
            for U in subsets(nx):
                mem = members(U)
                A.append([1 if j in mem else 0 for j in range(nx)])
                b.append(R.L(U, Bmask))
            return lp_certified(z, A, b, "N_B")

        for Bmask in subsets(ny):
            for S in subsets(nx):
                ind = [1 if (S >> j) & 1 else 0 for j in range(nx)]
                v = N(Bmask, ind)
                LSB = R.L(S, Bmask)
                check(Fr(LSB) / Hx <= v <= LSB, "Lemma 5.2", (M, Bmask, S))
        C = float(Hx) * (1 + math.log(Lf))
        for _ in range(4):
            parts = [1 << y for y in range(ny)]
            z = [rng.randint(0, 5) for _ in range(nx)]
            if not any(z):
                continue
            lhs = N((1 << ny) - 1, z)
            rhs = C * sum(float(N(p, z)) for p in parts)
            check(float(lhs) <= rhs + 1e-9, "Lemma 5.3 (support functions)", (M, z))


def check_examples():
    # Section 6.1 and Remark 3.2
    XOR = from_bool(((0, 1), (1, 0)))
    PROJ = from_bool(((0, 0), (1, 1)))  # f(x, y) = x
    d, h, L, _ = DhL(XOR)
    check((d, h, rank(XOR), W(XOR)) == (2, 0, 1, 1), "Remark 3.2 / 6.1: x xor y")
    for k in (1, 2, 3):
        check(T2(kron_power(XOR, k)) == 0, "Section 6.1: T_2(x xor y, k copies) = 0")
    check(BobLocal(XOR, 2).solve(1) == 0, "Section 6.1: T_ph(x xor y, 2 copies) = 0")
    check(DhL(PROJ)[0] == 1, "Section 6.1: D(x) = 1")

    # Section 6.2: index function
    for n in (2, 3):
        F = tuple(tuple((x >> y) & 1 for y in range(n)) for x in range(2 ** n))
        M = from_bool(F)
        check(q(M, list(range(2 ** n))) == n, "Section 6.2: q(X) = n for IDX_n", n)
        check(W(M) <= n, "Section 6.2: W(IDX_n) <= n", n)
        for k in (1, 2, 3):
            if n == 3 and k == 3 and not DEEP:
                continue
            P = kron_power(M, k)
            check(len(set(P)) == 2 ** (k * (n - 1) + 1),
                  "Section 6.2: M^(x)k has 2^(k(n-1)+1) distinct rows", (n, k))

    # Section 6.3: AND and the diagonal
    AND = from_bool(((0, 0), (0, 1)))
    P = kron(AND, AND)
    check(q(P, [0, 3]) == 2 and q(P, [0, 1, 2, 3]) == 4 and q(AND, [0, 1]) ** 2 == 4,
          "Section 6.3: q(diagonal) = 2, q(product of projections) = 4")
    check(q(AND, [0, 1]) == 2 and q(AND, [0]) == 1 and q(AND, [1]) == 1,
          "Section 6.3: Q_1 = 2, Q_2 = 1")
    # IP_2 on the diagonal of 2 copies: 2^h versus 2^{kh}
    IP2 = from_bool(tuple(tuple(bin(x & y).count("1") % 2 for y in range(4)) for x in range(4)))
    P = kron(IP2, IP2)
    diag = [4 * x + x for x in range(4)]
    check(q(P, diag) == 4 and q(P, list(range(16))) == 16,
          "Section 6.3: IP_2, diagonal 2^h vs product 2^(kh)")
    # rank-2 projections in the Bob-mixing example
    check(rank(AND) == 2, "Section 6.3: M[proj_i(A), proj_i(B)] has rank 2")
    # k = 3: N_Y(1_X) = 2 for AND, C < 2.54, 8 > C * (1 + 1)
    R = Rect(AND)
    nY = R.L(3, 3)
    check(nY == 2, "Section 6.3: L(AND) = 2")
    A = [[1, 0], [0, 1], [1, 1]]
    b = [R.L(1, 3), R.L(2, 3), R.L(3, 3)]
    check(lp_certified([1, 1], A, b, "N_Y") == 2, "Section 6.3: N_Y(1_X) = 2 for AND")
    C = 1.5 * (1 + math.log(2))
    check(C < 2.54 and 8 > C * 2, "Section 6.3: C < 2.54 and 8 > C(Phi_0 + Phi_1)")

    # Proposition 6.1: switching inequalities on all 3x3 sign matrices
    for M in all_sign_matrices(3, 3):
        rows, cols = (0, 1, 2), (0, 1, 2)
        w = W(M, 1, rows, cols)
        for i in range(3):
            r0 = (i,)
            r1 = tuple(x for x in rows if x != i)
            check(w <= W(M, 1, r0, cols) + W(M, 1, r1, cols), "Proposition 6.1 (rows)", M)
            c0 = (i,)
            c1 = tuple(y for y in cols if y != i)
            check(w <= 2 * W(M, 1, rows, c0) * W(M, 1, rows, c1), "Proposition 6.1 (columns)", M)
    for T in range(0, 40):
        for b in range(0, T + 1):
            F = 2 ** b * (T - b + 1)
            if T >= 1:
                Fa = 2 ** min(b, T - 1) * (T - 1 - min(b, T - 1) + 1)
                check(1 + Fa <= F, "Proposition 6.1: Alice step of F(T, b)", (T, b))
            if b >= 1:
                check(2 * 2 ** (b - 1) * (T - 1 - (b - 1) + 1) == F,
                      "Proposition 6.1: Bob step of F(T, b)", (T, b))

    # Proposition 6.2: addressing function, n = 2
    n = 2
    xs = list(itertools.product(range(n), repeat=n))
    cols = [(j, y) for j in range(n) for y in itertools.product((0, 1), repeat=n)]
    G = from_bool(tuple(tuple(y[x[j]] for (j, y) in cols) for x in xs))
    check(W(G) >= 2 ** (n - 1), "Proposition 6.2: W(M_{g_2}) >= 2")
    for nn in range(1, 41):
        for s in range(1, nn + 1):
            check(s ** nn * 2 ** (nn - 1) <= 2 ** (s - 1) * nn ** nn,
                  "Proposition 6.2: uniform dual weight is feasible", (nn, s))
    # the three-message protocol for F_2 (one copy): correctness of phase leaves
    ok = True
    for xa in xs:
        for (jp, yp) in cols:
            for (j, y) in cols:
                for xb in xs:
                    val = y[xa[j]] ^ yp[xb[jp]]  # g(x; (j,y)) xor g(x'; (j',y'))
                    alice_sign = yp[xb[jp]]      # Alice learns x'_{j'} and knows y'
                    bob_sign = y[xa[j]]          # Bob learns x_j and knows y
                    ok = ok and (alice_sign ^ bob_sign) == val
    check(ok, "Proposition 6.2: three-message protocol is correct (n = 2, k = 1)")

    # Section 6.6: the k = 3 example
    M = ((1, 1, 1), (1, 1, -1), (1, -1, 1))
    d, h, L, _ = DhL(M)
    check(h == 2 and W(M) == 3, "Section 6.6: h = 2 and W = 3")
    P = kron_power(M, 3)
    check(len({norm_vec(r) for r in P}) == 27 and clog2(27) == 5 and 5 < 3 * h,
          "Section 6.6: Alice's joint encoding gives cost 5 < 6 = k h")
    check(2 ** 5 >= W(M) ** 3, "Section 6.6: consistent with Theorem 1 (5 >= 3 log2 3)")

    # Section 7: EQ_2, DISJ_2, IP_2 have W = 4 = rank
    EQ2 = from_bool(tuple(tuple(int(x == y) for y in range(4)) for x in range(4)))
    DISJ2 = from_bool(tuple(tuple(int(x & y == 0) for y in range(4)) for x in range(4)))
    for name, Mx in (("EQ_2", EQ2), ("DISJ_2", DISJ2), ("IP_2", IP2)):
        check(W(Mx) == 4 and rank(Mx) == 4, "Section 7: W = rank = 2^n", name)


# ----- Remark 5.7 and Proposition 5.8: protocols in which Alice is silent --

def bobs_only_min_cost(leaf_ok, ny_list):
    """Minimum depth of a Bobs-only protocol (reading (A1)): a binary tree
    whose inner nodes split one factor of the box of Bobs' inputs."""
    memo = {}
    ell = len(ny_list)

    def V(box):
        if box in memo:
            return memo[box]
        if leaf_ok(box):
            memo[box] = 0
            return 0
        best = math.inf
        for j in range(ell):
            for B0, B1 in proper_splits(box[j]):
                b0 = box[:j] + (B0,) + box[j + 1:]
                b1 = box[:j] + (B1,) + box[j + 1:]
                best = min(best, 1 + max(V(b0), V(b1)))
        memo[box] = best
        return best

    return V(tuple((1 << ny) - 1 for ny in ny_list))


def relation_leaf_ok(rels, box):
    """Brute force: at a leaf with Bobs' box, Alice (knowing all of x) can
    output a valid tuple z for every promise input reaching the leaf."""
    ell = len(rels)
    Xs = [range(r["nx"]) for r in rels]
    for x in itertools.product(*Xs):
        ys = list(itertools.product(*[members(box[i]) for i in range(ell)]))
        prom = [y for y in ys if all((x[i], y[i]) in rels[i]["dom"] for i in range(ell))]
        if not prom:
            continue
        found = False
        for z in itertools.product(*[range(r["nz"]) for r in rels]):
            if all((x[i], y[i], z[i]) in rels[i]["P"] for y in prom for i in range(ell)):
                found = True
                break
        if not found:
            return False
    return True


def kappa(rel):
    """Minimum number of good sets covering Y (brute force)."""
    ny = rel["ny"]

    def good(S):
        for x in range(rel["nx"]):
            ys = [y for y in members(S) if (x, y) in rel["dom"]]
            if not any(all((x, y, z) in rel["P"] for y in ys) for z in range(rel["nz"])):
                return False
        return True

    goods = [S for S in subsets(ny) if good(S)]
    full = (1 << ny) - 1
    for t in range(1, ny + 1):
        for combo in itertools.combinations(goods, t):
            u = 0
            for S in combo:
                u |= S
            if u == full:
                return t
    return None


def total_relation(M):
    """The total Boolean function with sign matrix M, as a relation."""
    nx, ny = len(M), len(M[0])
    P = {(x, y, 0 if M[x][y] == 1 else 1) for x in range(nx) for y in range(ny)}
    return {"nx": nx, "ny": ny, "nz": 2, "P": P,
            "dom": {(x, y) for x in range(nx) for y in range(ny)}}


def check_bobs_only():
    # Remark 5.7: total functions, D_2^B(f^(ell)) = ell * ceil(log2 #distinct columns)
    cases = [(M, 2) for M in all_sign_matrices(2, 3)] + [(M, 2) for M in all_sign_matrices(3, 2)]
    rng = random.Random(4)
    m33 = list(all_sign_matrices(3, 3))
    cases += [(rng.choice(m33), 2) for _ in range(30)]
    for M, ell in cases:
        rel = total_relation(M)
        cnum = len(set(transpose(M)))
        cost = bobs_only_min_cost(lambda box: relation_leaf_ok([rel] * ell, box), [rel["ny"]] * ell)
        check(cost == ell * clog2(cnum), "Remark 5.7: D_2^B(f^(l)) = l * ceil(log2 c)", M)
        check(kappa(rel) == cnum, "Remark 5.9(iii): kappa = number of distinct columns", M)
    # Remark 5.9(ii): equality on three elements, ell = 3: 6 (not 5)
    EQ3 = from_bool(tuple(tuple(int(x == y) for y in range(3)) for x in range(3)))
    rel = total_relation(EQ3)
    cost = bobs_only_min_cost(lambda box: relation_leaf_ok([rel] * 3, box), [3, 3, 3])
    check(cost == 6 and clog2(27) == 5, "Remark 5.9(ii): sum of ceilings 6, not 5")
    # Proposition 5.8 on random finite relations with nonempty domains
    for trial in range(60 if not DEEP else 300):
        rels = []
        for i in range(2):
            nx, ny, nz = rng.randint(1, 2), rng.randint(1, 3), rng.randint(1, 3)
            P = {(x, y, z) for x in range(nx) for y in range(ny) for z in range(nz)
                 if rng.random() < 0.5}
            dom = {(x, y) for (x, y, z) in P}
            if not dom:
                P = {(0, 0, 0)}
                dom = {(0, 0)}
            rels.append({"nx": nx, "ny": ny, "nz": nz, "P": P, "dom": dom})
        kap = [kappa(r) for r in rels]
        # D^1 by brute force: Bob's one message partitions the useful y's into
        # classes on which Alice's answer depends only on (x, message)
        d1 = []
        for r in rels:
            useful = [y for y in range(r["ny"]) if any((x, y) in r["dom"] for x in range(r["nx"]))]
            best = None
            for part in set_partitions(useful):
                okp = all(kappa_good(r, cell) for cell in part)
                if okp:
                    best = len(part) if best is None else min(best, len(part))
            d1.append(clog2(best))
        check(d1 == [clog2(k) for k in kap], "Proposition 5.8(a): D^1 = ceil(log2 kappa)", rels)
        cost = bobs_only_min_cost(lambda box: relation_leaf_ok(rels, box), [r["ny"] for r in rels])
        check(cost == sum(clog2(k) for k in kap), "Proposition 5.8(b): D_2^B = sum D^1", rels)
    # Remark 5.9(i): without (A1), equality on three elements, two copies, 3 bits
    # (Bob_1 sends one bit if y_1 in {0,1} and yields if y_1 = 2; Bob_2 sends y_2
    # with the code 0, 10, 11).  Transcripts carry the sender of each bit.
    code = {0: "0", 1: "10", 2: "11"}
    seen = {}
    worst = 0
    for y1 in range(3):
        for y2 in range(3):
            t = ([("B1", str(y1))] if y1 < 2 else []) + [("B2", c) for c in code[y2]]
            worst = max(worst, len(t))
            seen.setdefault(tuple(t), set()).add((y1, y2))
    check(worst == 3 and all(len(v) == 1 for v in seen.values()),
          "Remark 5.9(i): the protocol without (A1) separates all inputs with 3 < 4 bits")
    # Remark 5.9(v): kappa(INBA_n) by brute force for n = 1, 2, and Sperner
    for n in (1, 2):
        N = 2 ** n
        pairs = [(u, v) for u in range(N) for v in range(N) if u != v]
        best = None
        for k in range(1, 6):
            for combo in itertools.product(range(1 << N), repeat=k):
                if all(any((U >> u) & 1 and not (U >> v) & 1 for U in combo) for (u, v) in pairs):
                    best = k
                    break
            if best:
                break
        sperner = next(k for k in range(1, 20) if math.comb(k, k // 2) >= N)
        check(best == sperner and best >= n + 1, "Remark 5.9(v): kappa(INBA_n), Sperner", n)


def kappa_good(rel, cell):
    for x in range(rel["nx"]):
        ys = [y for y in cell if (x, y) in rel["dom"]]
        if not any(all((x, y, z) in rel["P"] for y in ys) for z in range(rel["nz"])):
            return False
    return True


def check_constants():
    """Arithmetic in the proofs of Lemma C and Theorem 2(b)."""
    # Lemma C counting: 1 + (r+2)^r + (r+1)(r+2)^r = 1 + (r+2)^(r+1) <= 2 (r+2)^(r+1)
    for r in range(0, 60):
        a = 1 + (r + 2) ** r + (r + 1) * (r + 2) ** r
        check(a == 1 + (r + 2) ** (r + 1) and a <= 2 * (r + 2) ** (r + 1), "Lemma C: counting", r)
    # Lemma C, second statement: s = floor(d/2), log2(r0+1) < d/3
    for d in range(6, 900):
        check(Fr(d, 2) + Fr(d, 3) + 1 <= d, "Lemma C: s + ceil(log2(r0+1)) < d/2 + d/3 + 1 <= d", d)
        lhs = (2 + 2 ** (d / 3) * (d / 3 + 1)) * 2 ** (d / 2)
        check(lhs <= (d / 3 + 3) * 2 ** (5 * d / 6) * (1 + 1e-12), "Lemma C: size bound", d)
    # Lemma 5.6 constant
    check(math.log2(1.5) / 2 > 0.29248, "Lemma 5.6: log2(3/2)/2 > 0.29248")
    # Theorem 2(b), cases (i)-(iii); d from 100 to 10^5 (floating point)
    for d in range(100, 100001):
        check(math.log2(2 ** (d / 3) - 2) >= 0.32 * d if d < 3000 else True,
              "Theorem 2(b) case (i): log2 R >= 0.32 d", d)
        lnX = math.log(d / 3 + 3) + (5 * d / 6) * math.log(2)
        check(1 + lnX < 0.64 * d, "Theorem 2(b) case (ii): 1 + ln|X'| < 0.64 d", d)
        check(math.log2(0.64 * d) < math.log2(d) - 0.64, "case (ii): log2 H < log2 d - 0.64", d)
        check(1 + math.log2(0.41 * d * d) < 2 * math.log2(d) and 0.64 * 0.64 < 0.41,
              "case (ii): 1 + log2 C' < 2 log2 d", d)
        check(0.29248 * (d / 2 - 2) - (math.log2(d) - 0.64) > 0.14624 * d - math.log2(d)
              and 0.14624 * d - math.log2(d) > 0.0797 * d,
              "case (ii): chain of inequalities", d)
    check(99 / math.log2(99) < 15, "case (iii): d / log2 d < 15 for d <= 99")
    check(max(t / math.log2(t) for t in range(2, 100)) < 15, "case (iii): max over 2..99")
    check(Fr(797, 10000) / 2 > Fr(1, 26) and Fr(32, 100) > Fr(1, 26) and 15 < 26,
          "Theorem 2(b): c = 1/26")
    # Remark 3.3 and H_{2^n} <= n + 1
    for n in range(1, 16):
        check(harmonic(2 ** n) <= n + 1, "Remark 3.3: H_{2^n} <= n + 1", n)


def main():
    t0 = time.time()
    print("verify.py: small-case checks (%s mode)" % ("deep" if DEEP else "default"))

    print("[1] Lemma 4.1 on all 3,840 triples (two 2x2 matrices, row set)")
    check_lemma_4_1()
    print("[2] Theorem 1(a): multiplicativity of W_lambda by exact LP")
    check_multiplicativity()
    print("[3] Theorem 1(b) and Lemmas 4.3-4.5, 5.6 on all 2x2, 2x3, 3x2, 3x3 sign matrices")
    for (r, c) in ((2, 2), (2, 3), (3, 2), (3, 3)):
        check_theorem_1_single(list(all_sign_matrices(r, c)), "%dx%d" % (r, c))
    print("[4] Theorem 1(c),(d): two-message cost of k copies by brute force")
    check_theorem_1_copies(list(all_sign_matrices(2, 2)), 2, "2x2")
    check_theorem_1_copies(list(all_sign_matrices(2, 2)), 3, "2x2")
    check_theorem_1_copies(list(all_sign_matrices(2, 3)), 2, "2x3")
    check_theorem_1_mixed()
    if DEEP:
        rng = random.Random(5)
        m33 = list(all_sign_matrices(3, 3))
        check_theorem_1_copies([rng.choice(m33) for _ in range(12)], 2, "3x3")
    print("[5] Theorem 2(a),(b): exact DP over all Bob-local protocols, k = 2")
    check_theorem_2(list(all_sign_matrices(2, 2)), 2, "2x2")
    check_theorem_2(list(all_sign_matrices(2, 3)), 2, "2x3")
    rng = random.Random(6)
    check_theorem_2([rng.choice(list(all_sign_matrices(3, 2))) for _ in range(8)], 2, "3x2")
    check_theorem_2([rng.choice(list(all_sign_matrices(2, 2))) for _ in range(4)], 3, "2x2,k=3")
    if DEEP:
        check_theorem_2(list(all_sign_matrices(3, 2)), 2, "3x2")
        m33 = list(all_sign_matrices(3, 3))
        check_theorem_2([rng.choice(m33) for _ in range(15)], 2, "3x3")
    print("[6] Lemmas 5.2 and 5.3 by exact LP")
    rng = random.Random(7)
    m33 = list(all_sign_matrices(3, 3))
    check_lemmas_5_2_5_3([rng.choice(m33) for _ in range(6 if not DEEP else 60)])
    print("[7] Examples of Sections 6 and 7")
    check_examples()
    print("[8] Remark 5.7, Proposition 5.8, Remark 5.9")
    check_bobs_only()
    print("[9] Constants in Lemma C and Theorem 2(b)")
    check_constants()

    total = sum(COUNTS.values())
    print()
    for name in sorted(COUNTS):
        print("  %6d  %s" % (COUNTS[name], name))
    print()
    print("checks: %d, failures: %d, time: %.1f s" % (total, len(FAILURES), time.time() - t0))
    if FAILURES:
        print("FAILED")
        sys.exit(1)
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
