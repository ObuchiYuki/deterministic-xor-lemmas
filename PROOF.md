# Two XOR lemmas for deterministic communication in restricted models: two-message protocols and protocols with one coordinate-local party

Mathematical text of the note. The proofs were developed with AI assistance and checked by AI models of two different families (see [README.md](README.md)). There is no Lean formalization; the proofs are on paper only. Small cases are recomputed by [verify.py](verify.py).

## Abstract

For a total Boolean function `f : X × Y → {0,1}` let `D(f)` be its deterministic communication complexity and let `f^{⊕k}` be the XOR of `k` independent copies. For general deterministic protocols the known lower bound in terms of `D(f)` is `D(f^{⊕k}) = Ω(k · √D(f))` (Iyer and Rao [IR24], with an observation of Yang reported in [Iye25]). This note records two lower bounds for restricted classes of protocols, both for all total `f` and all `k ≥ 1`.

(1) Two-message protocols (Alice sends a message, Bob replies, and the transcript ends in a rectangle on which the sign matrix of the function has rank one; this includes the convention of [KKN95] in which Alice then outputs). The cost `T_2` satisfies `T_2(f^{⊕k}) ≥ k · log₂ W(M_f) ≥ k · (D(f) − 4)/2`, where `W(M_f)` is the value of a fractional covering linear program attached to the sign matrix `M_f`; moreover `lim_k T_2(f^{⊕k})/k = log₂ W(M_f)`. The quantity `W` is multiplicative under tensor products. The proof follows the weighted fractional cover method of [KKN95] and transfers it to the XOR; one step of that method, which is false for the XOR, is replaced by an inequality. The equality of the limit fails if one insists on two messages and monochromatic leaves known to both parties (Section 6.2).

(2) Protocols with an unbounded number of alternations in which Alice's bits are arbitrary functions of `(x_1, …, x_k)` while each bit of Bob depends on a single coordinate `y_i`, chosen by the history. Equivalently: one Alice holding `x_1, …, x_k` and `k` parties `Bob_1, …, Bob_k` holding `y_1, …, y_k`, communicating on a blackboard. This is the Broadcast Model (M2) introduced by Hazan and Kushilevitz [HK17] as an intermediate model for the two-party direct-sum question. If the sign matrix of `f` has real rank at least 2 (in particular if `D(f) ≥ 3`), every such protocol for `f^{⊕k}` has cost at least `k · D(f) / (26 log₂ D(f))`. The bound is shown for the weakest output convention (rank-one leaves); the statement in which Alice learns all `k` values (the direct-sum form of [HK17]) is a corollary. In the terms of [HK17], for total Boolean functions whose sign matrix has real rank at least 2, the deterministic cost in M2 and the cost in the model M5 of `k` independent two-party computations (`k` times the two-party complexity with Alice knowing the output, which is at most `k · D(f)`) differ by at most a factor `O(log D(f))`.

Neither statement says anything about general two-party protocols: there the exponent `1/2` is unchanged, and Section 6 gives examples showing where each argument stops. Lower bounds for general protocols in other units (the rank of the sign matrix, randomized or information complexity) apply to the protocols considered here as well. The deterministic results of [HK17] are of one-round type (their Claim 21 and Observation 18); statement (2) does not bound the number of rounds, but it has a logarithmic factor, so it does not reach a loss-free direct sum (the form of Question 1 of [HK17], transported to M2), and it says nothing about their Question 22 (whose unit is the one-round complexity; for total functions, and under the reading of the model in Section 2.4 for finite relations with nonempty domain, the inequality asked for holds with equality by an elementary argument, Remark 5.7 and Proposition 5.8) or about their conjecture on the partial function INBA. One step of the proof of (2), a one-sided hardness condensation, is Lemma 5.2 of Mackenzie [Mac26] with rows and columns exchanged (the covering principle is due to Hrubeš [Hru25]); a proof is included for completeness.

## 1. Introduction

### 1.1 Setting and known results

Let `X, Y` be nonempty finite sets and `f : X × Y → {0,1}` a total function. Write `f^{(k)}(x, y) = (f(x_1, y_1), …, f(x_k, y_k))` for the direct sum and `f^{⊕k}(x, y) = f(x_1, y_1) ⊕ ⋯ ⊕ f(x_k, y_k)` for the XOR of `k` independent copies. Since the XOR can be computed from the `k` values, `D(f^{⊕k}) ≤ D(f^{(k)}) ≤ k · D(f)`.

Known lower bounds for general deterministic protocols (unbounded rounds):

- Direct sum. Feder, Kushilevitz, Naor and Nisan [FKNN95, Corollary 8]: the amortized complexity is at least `√(D(f)/2) − log n − O(1)` for total functions on `n`-bit inputs. Their Section 7 names the quadratic gap as the main open problem. Mackenzie and Saffidine [MS25] show that the form `D(f^{(k)}) ≥ k(D(f) − O(1))` fails for a family of total functions; whether `D(f^{(k)}) ≥ c · k · D(f)` holds for an absolute constant `c > 0` is stated as open in [CKMS26, Question 7.1].
- XOR. Iyer and Rao [IR24, Theorem 3]: `D(f^{⊕k}) ≥ k · (Ω(D(f))/log rk(f) − log rk(f))`, where `rk(f)` is the rank of the sign matrix. Together with the tensor-multiplicativity of rank (an observation attributed to Yang in [Iye25]) this gives `D(f^{⊕k}) = Ω(k · √D(f))` for all `f` with `D(f)` large enough. We are not aware of a general bound with an exponent above `1/2`.
- A limit of one family of methods. If `χ(f)` denotes the minimum number of monochromatic rectangles in a partition of `X × Y`, then `χ(f^{⊕k}) ≤ χ(f)^k`, and by Ambainis, Kokainis and Kothari [AKK16] there are functions `h` with `D(h) ≥ (log χ(h))^{2−o(1)}`. Hence a method that only bounds the number of terminal rectangles of a protocol for `h^{⊕k}` cannot give more than `k · D(h)^{1/2+o(1)}`.

Known results for restricted protocols:

- One round and two rounds, direct sum. [FKNN95, Theorem 2 to Corollary 5] treat one-way protocols. Karchmer, Kushilevitz and Nisan [KKN95, Theorem 4.2] prove a direct-sum theorem for two-round protocols (the convention "`P1` sends a message to `P2`, who sends another message to `P1`, who computes the answer"): the amortized two-round complexity is `Θ` of the two-round complexity minus `O(log n)`. Both concern the direct sum (all `k` outputs). We did not find, in the literature we searched, an XOR version of the two-round theorem with the deterministic complexity as the unit (Section 1.3).
- Bounded rounds, XOR, randomized unit. Yu [Yu22] proves an XOR lemma for randomized protocols with a bounded number of messages: computing `f^{⊕k}` with `r` messages and success probability slightly above `1/2` costs at least `k · (r^{−O(r)} · R^{(r)}(f) − 1)`, where `R^{(r)}(f)` is the randomized `r`-message complexity of `f` with constant error. Since a deterministic protocol is in particular a randomized one, this is also a lower bound for deterministic `r`-message protocols for `f^{⊕k}`, but its unit is `R^{(r)}(f)`, which can be much smaller than the deterministic complexity (for the equality function on `n` bits it is at most `O(log n)`, against `n + 1`). It does not give a bound of the form `k · Ω(D(f))`. Bounds for general protocols in an information-theoretic unit (Section 1.3) apply to two-message protocols in the same way.
- One global party and `k` local parties. Hazan and Kushilevitz [HK17] introduce models M1 to M5 between the two-party direct sum (M1) and `k` independent two-party computations (M5). In M2, the Broadcast Model, there are one Alice holding `(x_1, …, x_k)` and `k` Bobs, `Bob_i` holding `y_i`; all messages are broadcast; at the end Alice knows all `k` outputs. In their framing, the question is whether a saving is possible when one party sees all instances at once and may send messages that are global, while each of the other parties sees a single instance and sends messages that depend only on that instance and on the communication so far. Their deterministic results in M2 to M5 are for protocols of one-round type: Observation 18 (M3, M4, M5) and Claim 21 (M2, each Bob sends one message), with the one-round complexity `D^1` as the unit. For unbounded rounds in M2 they state a conjecture for a partial function (INBA) and, for protocols in which Alice is silent, Question 22.

### 1.2 Results

Precise definitions are in Section 2 and the statements in Section 3.

- Theorem 1 (two messages). For sign matrices `M_1, …, M_k` and every `λ ≥ 0`, the covering value `W_λ` is multiplicative: `W_λ(M_1 ⊗ ⋯ ⊗ M_k) = W_λ(M_1) ⋯ W_λ(M_k)`. For total `f_1, …, f_k`, every two-message protocol (Alice, then Bob, rank-one leaves) for `f_1 ⊕ ⋯ ⊕ f_k` has cost at least `∑_i log₂ W(M_{f_i}) ≥ ∑_i (D(f_i) − 4)/2`, and `lim_k T_2(f^{⊕k})/k = log₂ W(M_f)`.
- Theorem 2 (one coordinate-local party, unbounded alternation). Every protocol for `f^{⊕k}` in which each bit of Bob depends on one coordinate `y_i` has a leaf, reached by an actual input, on which Alice has sent `a` bits and Bob `b` bits with `a + (1 + log₂ C) · b ≥ k · (log₂ L(f) − log₂ H_{|X|})`, where `L(f)` is the minimum number of leaves of a protocol for one copy with rank-one leaves, `H_m` is the harmonic number and `C = H_{|X|}(1 + ln L(f))`. Consequently the cost is at least `c · k · h(f)/log₂(h(f) + 2)` for all total `f`, and at least `c · k · D(f)/log₂ D(f)` whenever the sign matrix of `f` has real rank at least 2; here `h(f) ∈ [D(f) − 2, D(f)]` is the minimum depth of a protocol for one copy with rank-one leaves and `c = 1/26`.
- Lemma C (one-sided condensation; known). If `D(f) > s + ⌈log₂(r₀ + 1)⌉`, where `r₀` is the real rank of the 0/1 matrix of `f`, then there is a set `X′` of at most `(2 + (r₀ + 1) log₂(r₀ + 2)) · 2^s + 1` rows with `D(f|_{X′ × Y}) ≥ s + 1`. This is [Mac26, Lemma 5.2] with rows and columns exchanged and constants of the same form (compared after the statement in Section 3); it is used to remove the dependence of the path inequality on `|X|`.
- Corollary 3 (direct sum in the Broadcast Model). In the model M2 of [HK17], for total `f` whose sign matrix has real rank at least 2, every deterministic protocol after which Alice knows `f(x_i, y_i)` for all `i` has cost at least `c · k · D(f)/log₂ D(f)` with `c = 1/26`.

The ingredients are known: weighted fractional covers, linear programming duality and greedy rounding in the manner of [KKN95, Section 4] and Chvátal [Chv79]; Kraft's inequality; the layer-cake decomposition; support functions of convex sets; balancing of protocol trees; multiplicativity of rank under tensor products; and the counting-and-covering argument of [Mac26] and [Hru25] for Lemma C. The proof of Theorem 1 follows the method of [KKN95, Section 4]; the points at which it departs from it are listed in Section 1.3. For Theorem 2 the steps specific to this note are an approximate Minkowski decomposition of a one-copy polytope (Lemma 5.3) and a potential that is followed along one actual history of the protocol (Lemmas 5.4 and 5.5).

### 1.3 Relation to known results (summary; details in Sections 6 and 7)

- Theorem 1 and [KKN95]. The proof of Theorem 1 follows the method of [KKN95, Section 4]: a weighted fractional cover of the rows, in which the weight of a row set counts the messages of a one-round protocol on it; the multiplicativity of the weighted fractional cover number, obtained from products of dual solutions [KKN95, Theorem 4.4(2)]; and greedy rounding [KKN95, Theorem 4.4(1)]. [KKN95, Theorem 4.2] states, for relations `R, S` on `n`-bit inputs with tuples as outputs, that `D_2(R) D_2(S)/poly(n) ≤ D_2(R × S) ≤ D_2(R) D_2(S)` and that the amortized two-round complexity is `Θ` of the two-round complexity minus `O(log n)`. Theorem 1 is not a corollary of that statement: the XOR is a weaker requirement than the tuple of outputs, so a lower bound for the direct sum does not transfer to it. For `f(x, y) = x ⊕ y` on one bit, in the two-round convention the direct sum of `k` copies costs `k` (Alice has to learn every `y_i`), while the XOR costs 1 (Bob sends `y_1 ⊕ ⋯ ⊕ y_k`). Nor does the proof of [KKN95] apply as it stands: its Lemma 4.5(2) (the weight of a row set equals the weight of the product of its projections) uses that the output is a tuple, and it is false for the XOR already for `f = AND` on one bit and `k = 2` (Section 6.3). The argument given here transfers the method to the XOR with three changes. (i) Columns are counted up to a global sign (the quantity `q` of Section 2.5); with the count of distinct columns the one-copy value can be twice as large, as for `x ⊕ y`, and the value for `k` copies is then not the `k`-th power of the one-copy value. (ii) The equality of Lemma 4.5(2) is replaced by the inequality of Lemma 4.1 for ordered prefix fibres, which suffices for the product of dual solutions to be feasible on row sets that are not products. (iii) The rank of the sign matrix is used (Lemmas 4.3 and 4.5) to bound the loss of the rounding step by `log₂ W` itself, so that the bound `k(D(f) − 4)/2` does not depend on the size of the domain. With these changes the multiplicativity of `W_λ` holds as an equality. That the amortized cost equals `log₂ W` uses, in addition, the allocation of the lengths of the two messages by Kraft's inequality (Lemmas 4.2 and 4.4); [KKN95] relates the logarithm of the cover number and the two-round complexity up to a constant factor. In the other direction, Theorem 1 implies a two-round direct-sum bound for total Boolean functions (Remark 3.3); it says nothing about relations.
- Theorem 2 and [HK17]. The model of Theorem 2 is M2 of [HK17] with the output changed from all `k` values to their XOR (a weaker requirement, so the lower bound transfers to the direct sum). [HK17] does not pose the unbounded-round deterministic direct sum in M2 for total functions as a named question; their named deterministic questions are Question 1 (model M1, additive loss `O(1)`), Question 22 (Alice silent, unit `D^1`), the INBA conjecture (a partial function) and a remark in their Section 5 on model M4. Theorem 2 does not address any of these as stated: its loss is the multiplicative factor `log D(f)`, its unit is the two-party complexity `D(f)`, and it is restricted to total Boolean functions. Applied to protocols of one-round type it is weaker than Claim 21 of [HK17]. What it gives, in the terms of the programme of [HK17] (dividing the passage from M1 to M5 into steps), is that for total Boolean functions whose sign matrix has rank at least 2 the step from M2 to M5 costs at most a factor `O(log D(f))` for deterministic protocols. Consequently, if for some total function the deterministic direct sum or XOR in M1 admitted a saving larger than a factor `O(log D(f))`, then M1 and M2 would be separated for that function, and the saving would come from the ability of the second party to mix coordinates. The savings known for total functions [MS25] are by a constant factor and do not meet this condition; no separation of M1 and M2 is claimed. Separately from Theorem 2, for protocols of M2 in which Alice is silent an elementary adversary argument gives, under the reading of the model stated in Section 2.4, the equality `D_2^B(P_1 × ⋯ × P_ℓ) = ∑_i D^1(P_i)` for finite relations with nonempty domains (Proposition 5.8; the assumptions and the relation to Question 22 are discussed in Remark 5.9); it is recorded for completeness and is not one of the two main statements. Two further comparisons. Lower bounds for general two-party protocols hold in M2 as well (up to the bits needed to announce the output), since a protocol of M2 is a two-party protocol. With `D(f)` as the unit, the bounds inherited in this way (for the XOR, `Ω(k · √D(f))`, obtained from the bound `k · (Ω(D(f))/log rk(f) − log rk(f))` of [IR24, Theorem 3] and the rank bound `k · log rk(f)`; for the direct sum, [FKNN95]) are, apart from the one-round results above, the lower bounds for deterministic protocols in M2 that we found in the literature. Bounds in an information-theoretic or randomized unit are inherited in the same way, because a deterministic protocol is a protocol with error 0. For example, the preprint of Sherstov [She26] states an XOR lemma and a direct-sum theorem for information complexity (its Theorems 1.3 and 1.1); the unit of such bounds is the information complexity of `f`, not `D(f)`. Secondly, the randomized results of [HK17] have deterministic consequences, because a deterministic protocol is a public-coin protocol with error 0. Their Theorem 12 gives, for the point-to-point model M4 and all `ε, δ ∈ (0, 1)` with `2(√ε + δ) ≤ 1`, that a deterministic protocol for `f^{(ℓ)}` in M4 costs at least `δ² · ℓ · R^{pub}(f, 2(√ε + δ))`: a bound with a constant loss whose unit is the public-coin randomized complexity of `f`. Their Claim 20 is the corresponding statement for protocols of M2 in which Alice is silent, with the one-round public-coin complexity of `f` as the unit (its proof is omitted in [HK17]; for deterministic protocols and total functions Remark 5.7 gives more). For protocols of M2 in which Alice speaks, [HK17] remark that the averaging argument behind these results "seems to provide a very weak bound in the general case", because the bits broadcast by Alice are heard on every channel; so these two consequences do not cover the protocols of Theorem 2. In comparison with Theorem 2, a bound in a randomized or information-theoretic unit has no logarithmic factor and is the stronger one, for large `D(f)`, for functions whose complexity in that unit is of the order of `D(f)`; it is the weaker one for functions whose complexity in that unit is much smaller than `D(f)/log D(f)`, such as equality in the randomized unit (for equality, however, the rank bound of Fact 2.2 already gives `k · n`).
- Both theorems and the general bound. The models of Theorems 1 and 2 are incomparable (Section 6.5). In the general two-party model the bound `Ω(k · √D(f))` and the limit of rectangle counting described in Section 1.1 are unchanged. The lower bounds of Theorems 1 and 2 are not obtained by counting terminal rectangles (they constrain the tree of the protocol), which is why they are compatible with the functions of [AKK16] (Section 7).
- Lemma C. The statement is that of [Mac26, Lemma 5.2] after transposition; [Mac26] attributes the covering principle to Hrubeš [Hru25, Lemma 3.1]. It is included with a proof so that the note does not depend on a preprint.

### 1.4 Why the two statements are presented together

Both statements concern the same question (a lower bound for `f^{⊕k}` in terms of `k · D(f)` for deterministic protocols), use the same conventions (sign matrices of total functions, rank-one leaves) and the same type of certificate: a linear program attached to one copy, whose dual solutions are multiplied over the `k` coordinates and shown to remain feasible on the row sets `A ⊆ X^k` produced by Alice, which need not be products. The two proofs differ in how they treat such sets. In Theorem 1 Bob is unrestricted, the projection of `A` to its coordinates is useless (the same example as in Section 6.3), and ordered prefix fibres are used. In Theorem 2 Bob's set stays a product box, and at a leaf the coordinate projections of `A` can be used. In both, the step that fails for partial functions or for general protocols is the cancellation `M(x, y)² = 1` in the coordinates that are not being examined. The symmetrised addressing function of Section 6.4 marks the boundary from both sides: it shows that the quantity of Theorem 1 cannot bound three-message protocols, and it is computed with `O(k log n)` bits by a three-message protocol of the type considered in Theorem 2. The proofs are otherwise independent: neither theorem is used in the proof of the other.

## 2. Preliminaries

### 2.1 Functions and sign matrices

`X, Y` are nonempty finite sets and `f : X × Y → {0,1}` is total. The sign matrix is `M_f(x, y) = (−1)^{f(x, y)}`, with entries in `{+1, −1}`. For `f_i : X_i × Y_i → {0,1}`, the sign matrix of `f_1 ⊕ ⋯ ⊕ f_k` on `(∏ X_i) × (∏ Y_i)` is the Kronecker product `M_{f_1} ⊗ ⋯ ⊗ M_{f_k}`; for equal `f_i = f` we write `M_f^{⊗k}`. Throughout, rank means rank over the reals. We write `R = rank(M_f) ≥ 1` and `r₀` for the rank of the 0/1 matrix `N = (f(x, y))`; since `M_f = J − 2N` with `J` the all-ones matrix, `r₀ ≤ R + 1`. (The rank used here is the ordinary real rank of the `±1` matrix. It is not the sign-rank of Forster; for the greater-than function the two differ.)

Because `f` is total, no entry of `M_f` is zero. Two columns restricted to a row set `S` are called projectively equal on `S` if they are equal up to a global sign; this is an equivalence relation. `H_m = 1 + 1/2 + ⋯ + 1/m` is the harmonic number, `H_m ≤ 1 + ln m`. All logarithms written `log₂` are binary.

### 2.2 Protocols, leaves and output conventions

A deterministic protocol is a finite binary tree. Each internal node is owned by Alice or by Bob; the owner sends one bit, a function of the owner's input (and of the node). The set of inputs reaching a node `v` is a rectangle `A_v × B_v`. The cost is the maximum, over inputs, of the number of bits sent. (Messages that are words of a prefix code are expanded into bits; a party who has only one possible word sends the empty word.)

Leaf conventions for a function `F` with sign matrix `M`. A leaf `ℓ` with `A_ℓ × B_ℓ ≠ ∅` is

- monochromatic if `F` is constant on `A_ℓ × B_ℓ` (both parties know the output);
- an Alice-output leaf if for every `x ∈ A_ℓ` the value `F(x, y)` does not depend on `y ∈ B_ℓ`; a Bob-output leaf symmetrically;
- a phase leaf (rank-one leaf) if `M[A_ℓ, B_ℓ]` has rank 1, that is, `M(x, y) = α(x) β(y)` on the leaf with `α, β ∈ {+1, −1}`.

Monochromatic, Alice-output and Bob-output leaves are phase leaves. Hence a lower bound for protocols with phase leaves holds for the other three conventions. `D(F)` denotes the usual complexity (monochromatic leaves) and `h(F)` the minimum depth of a protocol with phase leaves; at a phase leaf each party can send its local sign, so `h(F) ≤ D(F) ≤ h(F) + 2`. We write `L(F)` for the minimum number of nonempty leaves of a protocol with phase leaves, and `L(S, B)`, `h(S, B)` for the same quantities of the restriction of `f` to `S × B` (`S ⊆ X`, `B ⊆ Y` nonempty). `h(f) = 0` if and only if `R = 1`, which holds if and only if `f(x, y) = g(x) ⊕ g′(y)`; in particular `D(f) ≥ 3` implies `R ≥ 2`.

### 2.3 Two-message protocols

In a two-message protocol with order `AB`, Alice sends a word `m_1(x)` of a prefix code (length `a(x)`), and Bob replies with a word `m_2(m_1, y)` of a prefix code that may depend on `m_1` (length `b(m_1, y)`). The cost is `max_{x, y} (a(x) + b(m_1(x), y))`.

- `T_2^{ph,AB}(M)`: the minimum cost when every reached leaf is a phase leaf.
- `D_2^{AB→A}(f)`: the minimum cost when, after the two messages, Alice outputs `f(x, y)` (the two-round convention of [KKN95, footnote 12]).

Every `AB→A` protocol is a phase protocol of the same cost, and in a phase protocol Bob can append his local sign to his reply. Hence `T_2^{ph,AB}(M_f) ≤ D_2^{AB→A}(f) ≤ T_2^{ph,AB}(M_f) + 1`. For a total function `F` we also write `T_2^{ph,AB}(F)` for `T_2^{ph,AB}(M_F)`. If in addition Alice announces the output in a third message of one bit, both parties know it at cost `≤ T_2^{ph,AB}(M_f) + 2`. The order `BA` is defined symmetrically and corresponds to the transposed matrix.

### 2.4 Protocols with one coordinate-local party; the Broadcast Model

Inputs are `x = (x_1, …, x_k) ∈ X^k` for Alice and `y = (y_1, …, y_k) ∈ Y^k` for Bob. A protocol is one-sided local (Bob local) if at every node `v` owned by Bob there are an index `i(v) ∈ {1, …, k}` and a function `β_v : Y → {0,1}` such that Bob's bit is `β_v(y_{i(v)})`. Alice's bits are arbitrary functions of `x`. The index `i(v)` may depend on the history in any way, the same coordinate may be visited any number of times, and the number of alternations is not bounded.

Invariant. In such a protocol, for every node `v` the set `B_v` is a product box `B_v = B_{v,1} × ⋯ × B_{v,k}` with `B_{v,i} ⊆ Y`, while `A_v ⊆ X^k` is an arbitrary set.

We write `T_ph`, `T_{A-out}`, `T_{B-out}`, `T_mono` for the minimum cost of a Bob-local protocol for `f^{⊕k}` under the four leaf conventions; `T_mono ≥ max(T_{A-out}, T_{B-out}) ≥ min(T_{A-out}, T_{B-out}) ≥ T_ph`.

The blackboard formulation. Consider `k + 1` parties: Alice with `x ∈ X^k` and `Bob_i` with `y_i ∈ Y` (`i = 1, …, k`), writing on a blackboard seen by all; the history determines who writes the next bit. The protocol trees of this model are exactly the Bob-local trees above (the speaker at `v` is Alice or `Bob_{i(v)}`). The conventions `T_mono` and `T_{A-out}` are literally the same in both formulations. The phase convention is also the same: if on a leaf `∏_i M_f(x_i, y_i) = α(x) β(y)`, fix a reference point `x⁰ ∈ A_ℓ`; then `β(y) = α(x⁰) ∏_i M_f(x⁰_i, y_i)`, so each `Bob_i` can compute a local sign from `y_i` and the history, and the product of all local signs is the value. Only `T_{B-out}` differs between the two formulations, and the lower bounds below are proved for `T_ph`.

The model M2 of [HK17] is the blackboard model with the requirement that at the end Alice knows `f(x_i, y_i)` for every `i`, with asynchronous protocols and cost equal to the total number of bits. (The description of the model here follows the conference version [HK17]; we have not consulted a full version.) Reading their convention ("each party knows when it is its turn to speak based on its view") as saying that at every history exactly one party speaks, the next speaker is a function of the history: the set of inputs consistent with a history is a product over the parties, and if the turn indicator of some party took two values on its factor, then starting from a consistent input at which another party is to speak and changing only the input of that party one would obtain a consistent input at which two parties are to speak. Under the same reading, whether the protocol has ended is a function of the history as well (otherwise the absence of a message would carry information, which the asynchronous model excludes). So the protocols of M2 are the trees above, with the Alice-output convention for the tuple `f^{(k)}`. The model M3 of [HK17] (the Bobs do not hear each other) is a restriction of M2: a protocol of M3 is a protocol of M2 of the same cost.

### 2.5 The covering quantities

For Theorem 1. For a sign matrix `M ∈ {+1, −1}^{X × Y}` and a nonempty `S ⊆ X` let `q_M(S)` be the number of classes of columns of `M[S, Y]` under projective equality on `S`. Thus `1 ≤ q_M(S) ≤ min(|Y|, 2^{|S|−1})`. For `λ ≥ 0` put

`W_λ(M) = min { ∑_S w_S · q_M(S)^λ : w ≥ 0, ∑_{S ∋ x} w_S ≥ 1 for all x ∈ X }`
`= max { ∑_x p_x : p ≥ 0, ∑_{x ∈ S} p_x ≤ q_M(S)^λ for all nonempty S ⊆ X }`,

the two values being equal by linear programming duality (the minimum ranges over weights on nonempty subsets `S ⊆ X`). `W(M) = W_1(M)`. Let `m_proj(M)` be the number of classes of rows of `M` under projective equality.

The weight of [KKN95] for one-round protocols counts distinct columns without identifying a column with its negative; for a single matrix the two counts differ by at most a factor 2. For the XOR the count up to sign is the one that is multiplicative: for `f(x, y) = x ⊕ y` the number of distinct columns is 2 for one copy and again 2 for `k` copies, while `q = 1` in both cases.

For Theorem 2. For a nonempty `B ⊆ Y` put

`K(B) = { w ∈ ℝ^X, w ≥ 0 : ∑_{x ∈ S} w_x ≤ L(S, B) for all nonempty S ⊆ X }`, `N_B(z) = max_{w ∈ K(B)} w · z` for `z ∈ ℝ^X, z ≥ 0`.

`K(B)` is compact, convex and downward closed, contains the unit vectors `e_x` (a single row is a phase leaf) and is contained in `[0,1]^X`. For nonempty `A ⊆ X^k` and a box `B = B_1 × ⋯ × B_k` put

`Φ(A, B) = max { ∑_{x ∈ A} ∏_{i=1}^k w_i(x_i) : w_i ∈ K(B_i) }`, `Φ(∅, B) = 0`.

### 2.6 Two standard facts

Fact 2.1 (greedy rounding, [Chv79]). Let `c(U) > 0` be costs on the nonempty subsets `U` of a finite set `S`, and let `w` be a fractional cover of `S` (`w ≥ 0`, `∑_{U ∋ x} w_U ≥ 1` for all `x ∈ S`) of cost `∑ w_U c(U) = V`. Then there is a family of sets covering `S` of total cost at most `H_{|S|} · V`. (While a set `U′` of `u ≥ 1` elements is uncovered, `∑_U w_U |U ∩ U′| ≥ u`, so some `U` has `c(U)/|U ∩ U′| ≤ V/u`; choose it and repeat.)

Fact 2.2 (rank). `rank(M_1 ⊗ M_2) = rank(M_1) · rank(M_2)`. If a protocol of depth `T` for a function with sign matrix `M` has phase leaves, then `rank(M) ≤ 2^T`. Hence every protocol with phase leaves for `f^{⊕k}`, in any of the models above, has cost at least `k · log₂ R`.

## 3. Statements

Theorem 1 (two-message protocols). Let `X_i, Y_i` be nonempty finite sets and `M_i ∈ {+1, −1}^{X_i × Y_i}`, `i = 1, …, k`.

(a) For every real `λ ≥ 0`: `W_λ(M_1 ⊗ ⋯ ⊗ M_k) = W_λ(M_1) ⋯ W_λ(M_k)`.

(b) For every total `f : X × Y → {0,1}` with `M = M_f`, `R = rank(M)` and `m = m_proj(M)`:
`R ≤ W(M)`, `m ≤ 2^{R−1}`,
`log₂ W(M) ≤ T_2^{ph,AB}(M) ≤ log₂ W(M) + log₂ H_m + 2 ≤ 2 log₂ W(M) + 2`,
`D(f) ≤ log₂ W(M) + log₂ H_m + 4 ≤ 2 log₂ W(M) + 4`.

(c) For total `f_1, …, f_k`:
`D_2^{AB→A}(f_1 ⊕ ⋯ ⊕ f_k) ≥ T_2^{ph,AB}(M_{f_1} ⊗ ⋯ ⊗ M_{f_k}) ≥ ∑_{i=1}^k log₂ W(M_{f_i}) ≥ ∑_{i=1}^k (D(f_i) − 4)/2`.

(d) For every total `f`: `lim_{k→∞} T_2^{ph,AB}(f^{⊕k})/k = lim_{k→∞} D_2^{AB→A}(f^{⊕k})/k = log₂ W(M_f)`.

The same holds for the order `BA` with `M_f` replaced by its transpose, and for protocols that may choose the order: `min(log₂ W(M_f), log₂ W(M_f^⊤)) ≥ (D(f) − 4)/2`.

Remark 3.1 (output conventions). Parts (c) and (d) hold for rank-one leaves, for the convention in which Alice outputs, and for the convention in which Alice then announces the output with one more bit. Part (d), and the upper bound in (b), are false for protocols with exactly two messages whose leaves are monochromatic (Section 6.2). The lower bound in (c) holds for that convention as well, since monochromatic leaves are phase leaves.

Remark 3.2 (the constant 4). In `D(f) ≤ 2 log₂ W(M_f) + c` the constant cannot be taken below 2: for `f(x, y) = x ⊕ y`, `D(f) = 2` and `W(M_f) = 1`. For this function `T_2^{ph,AB}(f^{⊕k}) = 0` and `D_2^{AB→A}(f^{⊕k}) = 1` for all `k`.

Remark 3.3 (a two-round direct-sum consequence). A protocol computing all `k` values `f_i(x_i, y_i)` in the convention `AB→A` computes their XOR with no further communication. Hence, for total `f` on `{0,1}^n × {0,1}^n`, parts (b) and (c) give `D_2^{AB→A}(f^{(k)}) ≥ k · log₂ W(M_f) ≥ k · (D_2^{AB→A}(f) − log₂ H_{2^n} − 3) ≥ k · (D_2^{AB→A}(f) − log₂(n + 1) − 3)`, a bound of the form of [KKN95, Theorem 4.2] for total Boolean functions, and also `D_2^{AB→A}(f^{(k)}) ≥ k · (D_2^{AB→A}(f) − 3)/2`, which does not depend on `n`.

Theorem 2 (one coordinate-local party, unbounded alternation). Let `f : X × Y → {0,1}` be total and `k ≥ 1`.

(a) Path inequality. In every Bob-local protocol with phase leaves for `f^{⊕k}` there is a leaf `ℓ`, reached by some input `(x, y) ∈ X^k × Y^k`, such that the numbers `a_ℓ` and `b_ℓ` of bits sent by Alice and by Bob on the path to `ℓ` satisfy

`a_ℓ + (1 + log₂ C) · b_ℓ ≥ k · (log₂ L(f) − log₂ H_{|X|})`, where `C = H_{|X|} · (1 + ln L(f))`.

(b) Lower bound. Let `c = 1/26`. The cost `T` of every Bob-local protocol for `f^{⊕k}`, under any of the four leaf conventions of Section 2.4, satisfies

`T ≥ c · k · h(f) / log₂(h(f) + 2) ≥ c · k · max(0, D(f) − 2) / log₂(D(f) + 2)` for all total `f`, and

`T ≥ c · k · D(f) / log₂ D(f)` whenever `rank(M_f) ≥ 2` (equivalently `h(f) ≥ 1`; in particular whenever `D(f) ≥ 3`).

The same bounds hold in the blackboard model with one Alice and `k` Bobs, and with the roles exchanged (Alice local, Bob unrestricted; exchange `X` and `Y`).

Remark 3.4 (the constant). The value `c = 1/26` comes from the numerical estimates in Section 5.5.

Remark 3.5 (the condition on the rank). The condition `rank(M_f) ≥ 2` cannot be dropped from the second bound of (b), and `D(f)` cannot replace `h(f)` in the numerator of the bound for all `f`: see Section 6.1.

Remark 3.6 (several functions). The proof of (a) gives, for total `f_1, …, f_k` on the same `X × Y`, a leaf with `a_ℓ + (1 + log₂ C) · b_ℓ ≥ ∑_i (log₂ L(f_i) − log₂ H_{|X|})`, `C = H_{|X|}(1 + ln max_i L(f_i))`. We do not state a bound of the form (b) for different functions.

Lemma C (one-sided condensation; [Mac26, Lemma 5.2] after transposition; for the covering principle cf. [Hru25, Lemma 3.1]). Let `f : X × Y → {0,1}` be total, `d = D(f)`, `r₀` the rank of the 0/1 matrix of `f`, and `s ≥ 0` an integer. If `d > s + ⌈log₂(r₀ + 1)⌉`, then there is a nonempty `X′ ⊆ X` with `|X′| ≤ (2 + (r₀ + 1) log₂(r₀ + 2)) · 2^s + 1` and `D(f|_{X′ × Y}) ≥ s + 1`. In particular, if `d ≥ 6`, then either `log₂(r₀ + 1) ≥ d/3`, or there is `X′ ⊆ X` with `|X′| ≤ (d/3 + 3) · 2^{5d/6}` and `D(f|_{X′ × Y}) > d/2`.

Only rows are restricted; all columns are kept. This is what Theorem 2 needs, because restricting Alice's side keeps the protocol Bob-local. In [Mac26, Lemma 5.2] the hypothesis is `rank ≤ r` for an integer `r ≥ 1`, the restricted side has at most `((r + 1)⌈log(r + 1)⌉ + 2) · 2^s` elements and the additive term is `⌈log r⌉`. The constants of Lemma C are of the same form: with `r = r₀`, the size bound here is the smaller one for some values of the rank and the larger one for others, and the additive term `⌈log₂(r₀ + 1)⌉` is never smaller than `⌈log r₀⌉`.

Corollary 3 (direct sum in the Broadcast Model of [HK17]). Let `f` be total and let `D_{M2}(f^{(k)})` be the minimum cost of a deterministic protocol in M2 after which Alice knows `f(x_i, y_i)` for all `i`. Then `D_{M2}(f^{(k)}) ≥ T_{A-out}(f^{⊕k}) ≥ T_ph(f^{⊕k})`. Hence, with `c = 1/26`, `D_{M2}(f^{(k)}) ≥ c · k · D(f)/log₂ D(f)` if `rank(M_f) ≥ 2`, and `D_{M2}(f^{(k)}) ≥ c · k · h(f)/log₂(h(f) + 2)` for all total `f`. The same holds in the model M3.

## 4. Proof of Theorem 1

### 4.1 Ordered fibres

Let `A ⊆ X_1 × ⋯ × X_k` be nonempty. For `i ∈ {1, …, k}` and a prefix `u ∈ X_1 × ⋯ × X_{i−1}` let `S_i(u) = { x_i : (u, x_i, w) ∈ A for some suffix w }`. Put `Q_i = max { q_{M_i}(S_i(u)) : S_i(u) ≠ ∅ }`. Since `A ≠ ∅`, every coordinate has a prefix with nonempty fibre, so `Q_i ≥ 1`.

Lemma 4.1 (ordered fibre inequality). `q_{M_1 ⊗ ⋯ ⊗ M_k}(A) ≥ Q_1 ⋯ Q_k`. If `A = S_1 × ⋯ × S_k` is a product, then `q_{M_1 ⊗ ⋯ ⊗ M_k}(A) = q_{M_1}(S_1) ⋯ q_{M_k}(S_k)`.

Proof. For each `i` fix a prefix `u^{(i)}` attaining `Q_i` (the prefixes for different `i` are chosen independently and need not come from a common row), and fix a set `Y′_i ⊆ Y_i` of `Q_i` columns of `M_i` that are pairwise projectively different on `S_i(u^{(i)})`. Let `y ≠ y′` be two elements of `Y′ = Y′_1 × ⋯ × Y′_k`, and let `j` be the largest coordinate with `y_j ≠ y′_j`. Since `y_j, y′_j` are projectively different on `S_j(u^{(j)})`, the function `a ↦ M_j(a, y_j) M_j(a, y′_j)` is not constant there: there are `a, b ∈ S_j(u^{(j)})` on which it takes different values. By the definition of the fibre there are suffixes `w^a, w^b` (possibly different) with `x = (u^{(j)}, a, w^a) ∈ A` and `x′ = (u^{(j)}, b, w^b) ∈ A`. Write `M = M_1 ⊗ ⋯ ⊗ M_k` and compare `M(x, y) M(x, y′)` with `M(x′, y) M(x′, y′)`, coordinate by coordinate. For `i < j` the rows `x` and `x′` agree, so these coordinates contribute a common factor `σ ∈ {+1, −1}`. For `i > j` we have `y_i = y′_i`, so the contribution is `M_i(·, y_i)² = 1` for both rows, whatever the suffixes are; this uses that the entries are `±1`. The coordinate `j` contributes `M_j(a, y_j) M_j(a, y′_j)` and `M_j(b, y_j) M_j(b, y′_j)`, which differ. Hence the columns `y, y′` of `M` are not projectively equal on `A`. So the `Q_1 ⋯ Q_k` columns in `Y′` are pairwise projectively different on `A`.

For a product `A = ∏ S_i` every prefix has fibre `S_i`, so the inequality gives `≥`. For `≤`: a column of `M[A, ·]` is the tensor product of the columns `M_i[S_i, y_i]`, and replacing each factor by a projectively equal one changes the product by a sign. ∎

The lemma replaces [KKN95, Lemma 4.5(2)], which states that the one-round weight of `A` equals that of the product of the projections of `A`. For the XOR that statement is false (Section 6.3).

### 4.2 Multiplicativity: proof of Theorem 1(a)

Upper bound. Let `w^{(i)}` be a minimum-cost fractional cover for `M_i`. Give the product set `S_1 × ⋯ × S_k` the weight `∏_i w^{(i)}_{S_i}` and all other sets weight 0. Every `x` is covered with total weight `∏_i ∑_{S_i ∋ x_i} w^{(i)}_{S_i} ≥ 1`, and by the product case of Lemma 4.1 the cost is `∏_i ∑_{S_i} w^{(i)}_{S_i} q_{M_i}(S_i)^λ = ∏_i W_λ(M_i)`.

Lower bound. Let `p^{(i)}` be a maximising dual solution for `M_i`, and put `p(x) = ∏_i p^{(i)}_{x_i}`. Its total is `∏_i W_λ(M_i)`. We show that `p` is dual feasible for `M = M_1 ⊗ ⋯ ⊗ M_k`, that is, `∑_{x ∈ A} p(x) ≤ q_M(A)^λ` for every nonempty `A`, by proving

`∑_{x ∈ A} ∏_{i=1}^k p^{(i)}_{x_i} ≤ (Q_1 ⋯ Q_k)^λ`

by induction on `k`; Lemma 4.1 and `λ ≥ 0` then give the claim. For `k = 1` this is the feasibility of `p^{(1)}`. For `k ≥ 2` let `A′` be the set of prefixes `u ∈ X_1 × ⋯ × X_{k−1}` with `S_k(u) ≠ ∅`. It is nonempty, and its fibres in the coordinates `i ≤ k − 1` are those of `A`. For each `u ∈ A′`, `∑_{x_k ∈ S_k(u)} p^{(k)}_{x_k} ≤ q_{M_k}(S_k(u))^λ ≤ Q_k^λ`. Multiplying by `∏_{i<k} p^{(i)}_{u_i} ≥ 0`, summing over `u ∈ A′` and applying the induction hypothesis to `A′` gives the inequality. ∎

### 4.3 One copy: the two-message cost and `W`

Lemma 4.2 (lower bound). `T_2^{ph,AB}(M) ≥ log₂ W(M)` for every sign matrix `M`.

Proof. Take a protocol of cost `T`. Let `I` be the set of words of Alice that are sent for at least one `x`, with lengths `a_t` and cells `A_t = { x : m_1(x) = t }`, `t ∈ I`. By Kraft's inequality `∑_{t ∈ I} 2^{−a_t} ≤ 1`. For fixed `t`, let `J_t` be the set of replies of Bob that occur, with lengths `b_s`. Since `A_t ≠ ∅`, every `s ∈ J_t` occurs together with some `x ∈ A_t`, so `a_t + b_s ≤ T`, and Kraft's inequality for `J_t` gives `|J_t| ≤ 2^{T − a_t}`. Each leaf `A_t × B_{t,s}` has rank 1, so the columns in `B_{t,s}` are pairwise projectively equal on `A_t`; hence `q_M(A_t) ≤ |J_t| ≤ 2^{T − a_t}`. The cells `A_t` cover `X`, so they form a feasible (integral) cover and `W(M) ≤ ∑_t q_M(A_t) ≤ 2^T ∑_t 2^{−a_t} ≤ 2^T`. ∎

Lemma 4.3 (projective row quotient). Let `X̃ ⊆ X` contain one row from each class of projectively equal rows, `M̃ = M[X̃, Y]`, and `π : X → X̃` the map to the representative, so that `M(x, y) = τ(x) M(π(x), y)` with `τ(x) ∈ {+1, −1}`. Then `q_M(S) = q_{M̃}(π(S))` for all nonempty `S`, `W(M) = W(M̃)` and `T_2^{ph,AB}(M) = T_2^{ph,AB}(M̃)`.

Proof. `M(x, y) M(x, y′) = τ(x)² M(π(x), y) M(π(x), y′)`, which gives the statement on `q`. A cover of `X̃` pulls back along `π` to a cover of `X` of the same cost; a cover of `X` restricts to a cover of `X̃` of at most the same cost, since `q` is monotone in the row set. For protocols, Alice with input `x` behaves as with input `π(x)` and multiplies her local sign by `τ(x)`; conversely `M̃` is a submatrix of `M`. ∎

Lemma 4.4 (upper bound). `T_2^{ph,AB}(M) ≤ log₂ W(M) + log₂ H_m + 2`, where `m = m_proj(M)`.

Proof. By Lemma 4.3 we may assume `X = X̃`, `|X| = m`. Let `w` be a fractional cover of cost `W(M)`. By Fact 2.1 there are sets `S_1, …, S_r` covering `X` with `Q := ∑_j q_M(S_j) ≤ H_m · W(M)`. If `r = 1`, Alice sends the empty word and Bob sends the index of the projective class of his column on `S_1 = X` with `⌈log₂ Q⌉ < log₂ Q + 1` bits. If `r ≥ 2`, then `Q > q_M(S_j) ≥ 1` for every `j`, the integers `ℓ_j = ⌈log₂(Q/q_M(S_j))⌉ ≥ 1` satisfy `∑_j 2^{−ℓ_j} ≤ ∑_j q_M(S_j)/Q = 1`, and there is a prefix code with these lengths. Alice sends the word of the least `j` with `x ∈ S_j`; Bob, who now knows `S_j`, sends the index of the projective class of his column on `S_j` with `⌈log₂ q_M(S_j)⌉` bits. The total is less than `(log₂(Q/q_M(S_j)) + 1) + (log₂ q_M(S_j) + 1) = log₂ Q + 2`. On a leaf all columns are projectively equal on `S_j`, hence on Alice's cell, so the leaf has rank 1. (Explicitly: with `x_0` a fixed element of `S_j` and `v` the representative of the class normalised by `v_{x_0} = +1`, Alice outputs `v_x` and Bob outputs `M(x_0, y)`.) ∎

### 4.4 Rank

Lemma 4.5. For a sign matrix `M` of rank `R ≥ 1` with `m = m_proj(M)`: `W(M) ≥ R`, `m ≤ 2^{R−1}` and `H_m ≤ R`. Hence `log₂ H_m ≤ log₂ R ≤ log₂ W(M)`.

Proof. Let `B_row ⊆ X` index `R` linearly independent rows and put `p_x = 1` for `x ∈ B_row` and `p_x = 0` otherwise. For nonempty `S`, the rows in `S ∩ B_row` are independent, so `∑_{x ∈ S} p_x = |S ∩ B_row| ≤ rank(M[S, Y]) ≤ q_M(S)`, the last inequality because the column space of `M[S, Y]` is spanned by one column from each projective class. So `p` is dual feasible and `W(M) ≥ R`. Let `B_col ⊆ Y` index `R` columns spanning the column space. Every column is a fixed linear combination of these, so two rows are projectively equal if and only if they are projectively equal on `B_col`; hence `m ≤ |{+1, −1}^R|/2 = 2^{R−1}`. If `R = 1` then `m = 1` and `H_1 = 1`. If `R ≥ 2` then `H_m ≤ 1 + ln(2^{R−1}) = 1 + (R − 1) ln 2 < R`. ∎

### 4.5 Conclusion

(b) is Lemmas 4.2, 4.4 and 4.5, together with `D(f) ≤ T_2^{ph,AB}(M_f) + 2` (at a phase leaf each party sends its local sign). (c): the inequality between `D_2^{AB→A}` and `T_2^{ph,AB}` is in Section 2.3; then Lemma 4.2 applied to `M_{f_1} ⊗ ⋯ ⊗ M_{f_k}`, part (a) with `λ = 1`, and (b). Note that Lemma 4.2 is applied to the tensor product as a single matrix: the cells `A_t` of Alice are arbitrary subsets of `∏ X_i`, and it is part (a), through Lemma 4.1, that handles them. (d): the matrix `M^{⊗k}` has at most `m^k` projective row classes, so by (a) and Lemma 4.4, `k log₂ W(M) ≤ T_2^{ph,AB}(M^{⊗k}) ≤ k log₂ W(M) + log₂ H_{m^k} + 2`, and `log₂ H_{m^k} ≤ log₂(1 + k ln m) = O(log(k + 1))`. The statement for `D_2^{AB→A}` follows from Section 2.3. The statements for the order `BA` follow by transposition. ∎

Remark 4.6 (a second proof of the lower bound). The inequality `T ≥ k log₂ W(M_f)` for two-message protocols can also be derived without part (a): for a distribution `p` on `X`, choose by Kraft's inequality a cell `A` of Alice with `p^{⊗k}(A) ≥ 2^{−a}`, apply the chain rule for the divergence of the conditional distribution on `A` relative to `p^{⊗k}`, and use the inequality `∏_i q(S_i(z_{<i})) ≤ q(A)` for a reference point `z ∈ A` (the special case of Lemma 4.1 in which all prefixes come from `z`). This yields a nonempty `U ⊆ X` with `p(U)/q(U) ≥ 2^{−T/k}` for every `p`, which by duality is `W(M_f) ≤ 2^{T/k}`.

## 5. Proof of Theorem 2

### 5.1 The one-copy polytope and its approximate decomposition

Lemma 5.1 (monotonicity and subadditivity of `L`). (i) If `∅ ≠ S′ ⊆ S` and `∅ ≠ B′ ⊆ B` then `1 ≤ L(S′, B′) ≤ L(S, B)`. (ii) If `B = B_1 ∪ ⋯ ∪ B_r` with nonempty `B_b` (overlaps allowed), then `L(S, B) ≤ ∑_b L(S, B_b)`. (iii) If `S = U_1 ∪ ⋯ ∪ U_r` with nonempty `U_j`, then `L(S, B) ≤ ∑_j L(U_j, B)`.

Proof. (i) Restrict a protocol for `S × B` with the minimum number of leaves to `S′ × B′` and remove empty branches. (ii) Put `B′_b = B_b ∖ (B_1 ∪ ⋯ ∪ B_{b−1})`. Bob announces the index `b` with `y ∈ B′_b` through a binary tree whose leaves are the indices with `B′_b ≠ ∅`, and then a protocol for `S × B′_b` with `L(S, B′_b)` leaves is run. The number of nonempty leaves of the resulting tree is `∑_b L(S, B′_b) ≤ ∑_b L(S, B_b)` by (i). (iii) The same with Alice announcing an index. ∎

Lemma 5.2. For nonempty `S ⊆ X`, `B ⊆ Y`, with `1_S` the indicator vector of `S`: `L(S, B)/H_{|X|} ≤ N_B(1_S) ≤ L(S, B)`.

Proof. Setting the coordinates outside `S` to zero and using Lemma 5.1(i), `N_B(1_S)` is the maximum of `∑_{x ∈ S} w_x` over `w ≥ 0` on `S` with `w(U) ≤ L(U, B)` for all nonempty `U ⊆ S`. By duality it equals the minimum cost of a fractional cover of `S` by sets `U ⊆ S` with costs `L(U, B)`. The cover consisting of `S` alone gives `N_B(1_S) ≤ L(S, B)`. By Fact 2.1 there is a cover `U_1, …, U_r` of `S` with `∑_j L(U_j, B) ≤ H_{|S|} N_B(1_S)`, and by Lemma 5.1(iii) `L(S, B) ≤ ∑_j L(U_j, B)`. ∎

Lemma 5.3 (approximate Minkowski decomposition). Let `B = B_1 ∪ ⋯ ∪ B_r` with nonempty `B_b ⊆ Y`. Then

`K(B) ⊆ C · (K(B_1) + ⋯ + K(B_r))`, `C = H_{|X|} · (1 + ln L(f))`.

The constant does not depend on the number `r` of parts.

Proof. Step 1 (indicators). By Lemmas 5.2 and 5.1(ii), `N_B(1_S) ≤ L(S, B) ≤ ∑_b L(S, B_b) ≤ H_{|X|} ∑_b N_{B_b}(1_S)`.

Step 2 (layer cake). Let `z ≥ 0`, `z ≠ 0`, `M_z = max_x z_x`, and `S_u = { x : z_x ≥ u }` for `0 < u ≤ M_z`. Then `z = ∫_0^{M_z} 1_{S_u} du` (a finite sum), and since `N_B` is sublinear, `N_B(z) ≤ ∫_0^{M_z} N_B(1_{S_u}) du ≤ H_{|X|} ∑_b ∫_0^{M_z} N_{B_b}(1_{S_u}) du`.

Step 3 (one part). Fix `b` and write `N = N_{B_b}`. Since `e_x ∈ K(B_b)`, `N(z) ≥ M_z`. Since `u · 1_{S_u} ≤ z` coordinatewise and `K(B_b)` lies in the nonnegative orthant, `u · N(1_{S_u}) ≤ N(z)`. Also `N(1_{S_u}) ≤ L(S_u, B_b) ≤ L(f)`. Hence `N(1_{S_u}) ≤ min(L(f), N(z)/u)`. Put `u_0 = N(z)/L(f)`. If `u_0 ≤ M_z`, then `∫_0^{M_z} min(L(f), N(z)/u) du = L(f) u_0 + N(z) ln(M_z/u_0) = N(z)(1 + ln(L(f) M_z/N(z))) ≤ (1 + ln L(f)) N(z)`. If `u_0 > M_z`, the integral is `L(f) M_z < L(f) u_0 = N(z) ≤ (1 + ln L(f)) N(z)`.

Step 4 (support functions). Steps 2 and 3 give `N_B(z) ≤ C ∑_b N_{B_b}(z)` for all `z ≥ 0`. The right-hand side is the support function of `C ∑_b K(B_b)` at `z`. Both `K(B)` and `C ∑_b K(B_b)` are compact, convex and downward closed in the nonnegative orthant, so their support functions at an arbitrary `z ∈ ℝ^X` equal their values at the positive part of `z`. Thus the support function of `K(B)` is dominated everywhere by that of `C ∑_b K(B_b)`, and the inclusion follows by separation. ∎

### 5.2 The potential along one history

Lemma 5.4. Let `A ⊆ X^k` and let `B = B_1 × ⋯ × B_k` be a box with all `B_i` nonempty.

(i) `Φ(X^k, Y^k) = N_Y(1_X)^k ≥ (L(f)/H_{|X|})^k`.

(ii) (Alice) If `A = A_0 ⊔ A_1`, then `Φ(A, B) ≤ Φ(A_0, B) + Φ(A_1, B)`.

(iii) (Bob, one coordinate) If `B_j = B_{j,0} ⊔ B_{j,1}` with both parts nonempty, and `B^0`, `B^1` denote the boxes obtained from `B` by replacing `B_j` with `B_{j,0}`, `B_{j,1}`, then `Φ(A, B) ≤ C · (Φ(A, B^0) + Φ(A, B^1))` with `C` as in Lemma 5.3.

Proof. (i) The maximum of a product of nonnegative factors `w_i(X)`, `w_i ∈ K(Y)`, is attained by taking each factor maximal; then use Lemma 5.2. (ii) Use the maximising `(w_1, …, w_k)` for `A` on both parts. (iii) Let `(w_1, …, w_k)` be maximising for `(A, B)`. By Lemma 5.3, `w_j = C(w_{j,0} + w_{j,1})` with `w_{j,b} ∈ K(B_{j,b})`. The sum `∑_{x ∈ A} ∏_i w_i(x_i)` is linear in `w_j`, and the other factors `w_i ∈ K(B_i)` are admissible for both `B^0` and `B^1`. ∎

### 5.3 Phase leaves, and the proof of Theorem 2(a)

Lemma 5.5 (leaves). Let `ℓ` be a phase leaf of a Bob-local protocol for `f^{⊕k}` with `A_ℓ ≠ ∅` and `B_ℓ = B_{ℓ,1} × ⋯ × B_{ℓ,k} ≠ ∅`. Then for every `i` the matrix `M_f[proj_i(A_ℓ), B_{ℓ,i}]` has rank 1, and `Φ(A_ℓ, B_ℓ) ≤ 1`.

Proof. Fix `i` and `u, v ∈ proj_i(A_ℓ)`; choose `x, x′ ∈ A_ℓ` with `x_i = u`, `x′_i = v` (the other coordinates of `x` and `x′` may differ). Because `B_ℓ` is a box, we can fix `y⁰_r ∈ B_{ℓ,r}` for `r ≠ i` and let `y_i` range over `B_{ℓ,i}`; the resulting points `y(y_i)` lie in `B_ℓ`. On the leaf `M_f^{⊗k}(z, w) = α(z) β(w)`, so, using `β(y(y_i))² = 1`,

`M_f(u, y_i) M_f(v, y_i) = α(x) α(x′) · ∏_{r ≠ i} M_f(x_r, y⁰_r) M_f(x′_r, y⁰_r)`,

which does not depend on `y_i`. So any two rows of `M_f[proj_i(A_ℓ), B_{ℓ,i}]` are projectively equal, the matrix has rank 1, and `L(proj_i(A_ℓ), B_{ℓ,i}) = 1`. Therefore `w_i(proj_i(A_ℓ)) ≤ 1` for every `w_i ∈ K(B_{ℓ,i})`, and since `A_ℓ ⊆ ∏_i proj_i(A_ℓ)` and the weights are nonnegative, `∑_{x ∈ A_ℓ} ∏_i w_i(x_i) ≤ ∏_i w_i(proj_i(A_ℓ)) ≤ 1`. ∎

The set `A_ℓ` may be strongly correlated; the argument uses only that Bob's side is a box, which is the invariant of Section 2.4.

Proof of Theorem 2(a). Start at the root, where `Φ > 0` by Lemma 5.4(i), and descend: at a node of Alice go to the child with the larger value of `Φ`, which by (ii) is at least half the current value; at a node of Bob on coordinate `j`, if one part of `B_{v,j}` is empty go to the other child (the value of `Φ` is unchanged), otherwise go to the child with the larger value, which by (iii) is at least the current value divided by `2C`. Along this path `Φ` stays positive, so the sets `A_v` and `B_v` are nonempty: the path is the history of an actual input. At the leaf `ℓ` reached, with `a_ℓ` bits of Alice and `b_ℓ` bits of Bob,

`1 ≥ Φ(A_ℓ, B_ℓ) ≥ (L(f)/H_{|X|})^k · 2^{−a_ℓ} · (2C)^{−b_ℓ}`

by Lemma 5.5, which is the claim after taking logarithms. ∎

The same proof with factors `w_i ∈ K_{f_i}(B_i)` gives Remark 3.6.

### 5.4 Proof of Lemma C

Let `N` be the 0/1 matrix of `f`, of rank `r₀`. Rows of `N` are determined by their restriction to `r₀` independent columns, so there are at most `2^{r₀}` distinct rows; let `X_0 ⊆ X` contain one copy of each. `D(f|_{X_0 × Y}) = D(f)`.

Skeletons and domains. Fix an integer `s ≥ 0`. A skeleton consists of the complete binary tree of depth `s`, an owner (Alice or Bob) for each internal node, a function `β_v : Y → {0,1}` for each node of Bob, and an output bit `b_ℓ` for each leaf. For a leaf `ℓ` let `Y_ℓ` be the set of columns consistent with the functions `β_v` along the path to `ℓ`; it is determined by the skeleton. Put `Dom(ℓ) = { x ∈ X_0 : N(x, y) = b_ℓ for all y ∈ Y_ℓ }` (all of `X_0` if `Y_ℓ = ∅`), and going up the tree, `Dom(v) = Dom(v_0) ∪ Dom(v_1)` at a node of Alice and `Dom(v) = Dom(v_0) ∩ Dom(v_1)` at a node of Bob. Then:

- if `S ⊆ X_0` and `D(f|_{S × Y}) ≤ s`, then `S ⊆ Dom(root)` for the skeleton of a protocol of depth at most `s` for `S × Y` (padded to a complete tree); and
- for every skeleton, `D(f|_{Dom(root) × Y}) ≤ s`: a row `x ∈ Dom(v)` at a node `v` of Alice chooses a child whose domain contains it, and at a node of Bob it lies in both.

Counting. If `Y_ℓ ≠ ∅`, the vectors `N(·, y) − b_ℓ 1`, `y ∈ Y_ℓ`, span a space of dimension at most `r₀ + 1`, so there are `m′ ≤ r₀ + 1` columns `y_1, …, y_{m′} ∈ Y_ℓ` with the same common zero set, namely `Dom(ℓ)`. Because the entries are 0 or 1, with `w = ∑_j N(·, y_j)` the condition is `w(x) = 0` if `b_ℓ = 0` and `w(x) = m′` if `b_ℓ = 1`. The vector `w` lies in the column space of `N` and is therefore determined by its values on `r₀` rows forming a basis of the row space; these values lie in `{0, …, r₀ + 1}`. Counting also the case `Y_ℓ = ∅`, the number of possible sets `Dom(ℓ)` is at most `1 + (r₀ + 2)^{r₀} + (r₀ + 1)(r₀ + 2)^{r₀} = 1 + (r₀ + 2)^{r₀+1} ≤ 2(r₀ + 2)^{r₀+1}`, independently of `|Y|`. The set `Dom(root)` is determined by the owners of the `2^s − 1` internal nodes and the sets `Dom(ℓ)` of the `2^s` leaves. So the number `N_dom` of possible sets `Dom(root)` satisfies

`log₂ N_dom ≤ (2 + (r₀ + 1) log₂(r₀ + 2)) · 2^s − 1`.

Sampling and covering. Put `m_0 = ⌊log₂ N_dom⌋ + 1`, so that `N_dom · 2^{−m_0} < 1`. Suppose that `D(f|_{S × Y}) ≤ s` for every `S ⊆ X_0` with `|S| ≤ m_0`. Let `U ⊆ X_0` be nonempty. A sample of `m_0` independent uniform elements of `U` is, with probability 1, contained in some set `Dom(root)`. If every such set contained at most half of `U`, a union bound would give probability at most `N_dom · 2^{−m_0} < 1`. So some set `Dom(root)` contains more than half of `U`. Starting from `U = X_0` and removing the covered rows, after at most `max(r₀, 1)` steps all of `X_0` is covered (as `|X_0| ≤ 2^{r₀}`). Alice announces the index of a covering domain containing her row with `⌈log₂(r₀ + 1)⌉` bits (`⌈log₂ max(r₀, 1)⌉` bits would do; we use the weaker form of the statement), and the protocol of depth `s` for that domain is run. Hence `D(f) ≤ s + ⌈log₂(r₀ + 1)⌉`. Contrapositively, if `d > s + ⌈log₂(r₀ + 1)⌉` there is `S ⊆ X_0` with `|S| ≤ m_0 ≤ (2 + (r₀ + 1) log₂(r₀ + 2)) · 2^s` and `D(f|_{S × Y}) ≥ s + 1`.

The second statement: let `d ≥ 6`, `log₂(r₀ + 1) < d/3` and `s = ⌊d/2⌋`. Then `s + ⌈log₂(r₀ + 1)⌉ < d/2 + d/3 + 1 ≤ d`, and `m_0 ≤ (2 + 2^{d/3}(d/3 + 1)) · 2^{d/2} ≤ (d/3 + 3) · 2^{5d/6}`. ∎

### 5.5 Balancing and the proof of Theorem 2(b)

Lemma 5.6 (balancing). For every total `f′` (on any finite domain), `h(f′) ≤ (2/log₂(3/2)) · log₂ L(f′)`. Consequently `log₂ L(f′) ≥ (log₂(3/2)/2) · (D(f′) − 2)`, and in particular `log₂ L(f′) ≥ 0.29248 · (D(f′) − 2)`.

Proof. Induction on `L = L(f′)`; for `L = 1` both sides are 0. In a protocol with `L ≥ 2` nonempty phase leaves there is a node `w`, with rectangle `S_w × B_w`, whose subtree has more than `L/3` and at most `2L/3` of the leaves. Alice says whether `x ∈ S_w`, and if so Bob says whether `y ∈ B_w`. In each of the three resulting rectangles the original tree, restricted, has at most `⌊2L/3⌋` nonempty leaves, and restrictions of phase leaves are phase leaves. So `h(L) ≤ 2 + h(⌊2L/3⌋)`, and the induction gives the bound without an additive constant. For the second statement use `D ≤ h + 2`. The numerical form follows from `log₂(3/2)/2 > 0.29248` when `D(f′) > 2`, and from `log₂ L(f′) ≥ 0` when `D(f′) ≤ 2`. ∎

Proof of Theorem 2(b). By Section 2.4 it suffices to bound `T = T_ph`. Let `d = D(f)`, `R = rank(M_f)`.

If `R = 1` then `h(f) = 0` and the bound in terms of `h` is trivial. Assume `R ≥ 2`; then `d ≥ 2`. We show `T ≥ c · k · d/log₂ d`. Since `t ↦ t/log₂(t + 2)` is increasing and `D(f) − 2 ≤ h(f) ≤ D(f)`, this implies the two bounds stated for all `f`.

Case (i): `d ≥ 100` and `log₂(r₀ + 1) ≥ d/3`. Then `R ≥ r₀ − 1 ≥ 2^{d/3} − 2`, so `log₂ R ≥ 0.32 d`, and by Fact 2.2, `T ≥ k log₂ R ≥ 0.32 · k · d`.

Case (ii): `d ≥ 100` and `log₂(r₀ + 1) < d/3`. By Lemma C there is `X′ ⊆ X` with `|X′| ≤ (d/3 + 3) · 2^{5d/6}` such that `f′ = f|_{X′ × Y}` has `d′ = D(f′) > d/2`. The given protocol, restricted to inputs in `X′^k × Y^k`, is a Bob-local protocol with phase leaves for `f′^{⊕k}` of cost at most `T`; all columns have been kept, so Bob's bits are the same functions as before. Since Alice can announce her row, `L(f′) ≤ |X′|`. Numerically, for `d ≥ 100`: `1 + ln L(f′) ≤ 1 + ln |X′| < 0.64 d`; `H_{|X′|} ≤ 1 + ln |X′| < 0.64 d`, so `log₂ H_{|X′|} < log₂ d − 0.64`; and with `C′ = H_{|X′|}(1 + ln L(f′))`, `1 + log₂ C′ < 1 + log₂(0.41 d²) < 2 log₂ d`. By Lemma 5.6, `log₂ L(f′) − log₂ H_{|X′|} > 0.29248 (d/2 − 2) − (log₂ d − 0.64) > 0.14624 d − log₂ d > 0.0797 d`. Theorem 2(a) for `f′` gives a leaf with `a_ℓ + (1 + log₂ C′) b_ℓ > 0.0797 · k · d`, and since `a_ℓ + b_ℓ ≤ T` and `1 + log₂ C′ ≥ 1`, `T > (0.0797/2) · k · d/log₂ d`.

Case (iii): `2 ≤ d ≤ 99`. By Fact 2.2, `T ≥ k log₂ R ≥ k`, and `d/log₂ d ≤ 99/log₂ 99 < 15` on this range.

In all three cases `T ≥ c · k · d/log₂ d` with an absolute constant; the numbers above give `c = 1/26` (`0.0797/2 > 1/26`, `0.32 > 1/26`, `15 < 26`). The statements for the blackboard model follow from Section 2.4, and the statement with the roles exchanged by exchanging `X` and `Y`. ∎

### 5.6 Proof of Corollary 3

By Section 2.4 a deterministic protocol of M2 is a Bob-local tree. If at the end Alice knows `f(x_i, y_i)` for all `i`, then on every leaf `ℓ` and for every `x ∈ A_ℓ` the tuple `f^{(k)}(x, ·)` is constant on `B_ℓ`; hence so is `f^{⊕k}(x, ·)`, and the protocol is a protocol for `f^{⊕k}` with Alice-output leaves. Thus `D_{M2}(f^{(k)}) ≥ T_{A-out}(f^{⊕k}) ≥ T_ph(f^{⊕k})`, and Theorem 2(b) applies. A protocol of M3 is a protocol of M2 of the same cost. ∎

Remark 5.7 (protocols in which Alice is silent). Question 22 of [HK17] asks whether `D_2^B(P^ℓ) ≥ ℓ · D^1(P)` for every problem `P` and every `ℓ ≥ 1`. Here `D_2^B` is the cost in M2 of protocols in which Alice sends nothing while the Bobs may write any number of messages, and `D^1(P)` is the two-party cost when only Bob sends and Alice outputs. For a total function `f` the inequality holds, with equality, by a direct argument that does not use Theorem 2. Let `c` be the number of distinct columns of `f`. Then `D^1(f) = ⌈log₂ c⌉`: Bob's message has to separate any two columns that differ, and the index of his column suffices. In a protocol for `f^{(k)}` in which Alice is silent, `A_ℓ = X^k` at every leaf `ℓ`, so Alice knows all `k` values only if, for every `i`, all columns in `B_{ℓ,i}` are equal. Follow the history in which, at every node of `Bob_i`, the part of `B_{v,i}` that contains at least half of the distinct columns still present in coordinate `i` is chosen; the other coordinates are not affected by this bit. Coordinate `i` is reduced to one column only after at least `⌈log₂ c⌉` bits of `Bob_i`, so this history has at least `k · ⌈log₂ c⌉` bits; running `k` one-round protocols gives the matching upper bound. Question 22 is asked for arbitrary problems `P`, which include partial functions and relations; Theorem 2 does not apply to those, and for total functions it gives less than the argument above. The argument itself extends to finite relations when the number of distinct columns is replaced by a covering number; this is Proposition 5.8.

Notation for Proposition 5.8. A finite relation is a set `P ⊆ X × Y × Z` with `X, Y, Z` finite; `dom(P) = {(x, y) : (x, y, z) ∈ P for some z}`. Partial functions (at most one `z` for each `(x, y)`) and total functions (`dom(P) = X × Y`) are special cases. A set `S ⊆ Y` is good for `P` if for every `x ∈ X` there is a `z ∈ Z` such that `(x, y, z) ∈ P` for all `y ∈ S` with `(x, y) ∈ dom(P)`. Subsets of good sets are good. For `S ⊆ Y` let `κ_P(S)` be the minimum number of good sets whose union contains `S`; if `dom(P) ≠ ∅`, every one-element set is good and `1 ≤ κ_P(Y) ≤ |Y|`. `D^1(P)` is the minimum cost of a two-party protocol in which only Bob sends (a self-terminating word depending on `y`) and Alice then outputs some `z` with `(x, y, z) ∈ P` whenever `(x, y) ∈ dom(P)`. For relations `P_i ⊆ X_i × Y_i × Z_i` (`i = 1, …, ℓ`), a Bobs-only protocol for `P_1 × ⋯ × P_ℓ` in M2 is a protocol in which Alice holds `(x_1, …, x_ℓ)`, `Bob_i` holds `y_i`, Alice sends nothing, the Bobs broadcast any number of messages, and at the end Alice outputs `(z_1, …, z_ℓ)`, a function of `(x_1, …, x_ℓ)` and of the transcript, with `(x_i, y_i, z_i) ∈ P_i` for all `i` whenever `(x_i, y_i) ∈ dom(P_i)` for all `i` (the promise is coordinatewise). `D_2^B(P_1 × ⋯ × P_ℓ)` is the minimum cost of such a protocol, and `D_2^1(P_1 × ⋯ × P_ℓ)` the minimum cost when each Bob sends one message. Costs are worst-case numbers of bits; taking the worst case over all inputs or only over the inputs satisfying the promise gives the same values below. We use the reading of the model of Section 2.4 in the following form.

(A1) For every transcript `h` (the sequence of bits broadcast so far), whether the protocol has ended at `h`, and if not, which `Bob_{i(h)}` broadcasts the next bit, are determined by `h` alone.

Proposition 5.8 (protocols in which Alice is silent; finite relations). Let `ℓ ≥ 1` and let `P_i ⊆ X_i × Y_i × Z_i` (`i = 1, …, ℓ`) be finite relations with `dom(P_i) ≠ ∅` for every `i`.

(a) `D^1(P_i) = ⌈log₂ κ_{P_i}(Y_i)⌉` for every `i`.

(b) For Bobs-only protocols in M2 satisfying (A1), `D_2^B(P_1 × ⋯ × P_ℓ) = D_2^1(P_1 × ⋯ × P_ℓ) = ∑_i D^1(P_i) = ∑_i ⌈log₂ κ_{P_i}(Y_i)⌉`. In particular, `D_2^B(P^ℓ) = ℓ · D^1(P) = ℓ · ⌈log₂ κ_P(Y)⌉` for every finite relation `P` with `dom(P) ≠ ∅`.

Proof. Write `κ_i = κ_{P_i}` and let `Y′_i` be the set of `y ∈ Y_i` with `(x, y) ∈ dom(P_i)` for some `x`; it is nonempty. If `G ⊆ Y′_i` is good, so is `G ∪ (Y_i ∖ Y′_i)`; hence `κ_i(Y_i) = κ_i(Y′_i)`.

(a) Upper bound: since subsets of good sets are good, `Y_i` is a disjoint union of `κ_i(Y_i)` good sets; Bob sends the index of the part containing `y` with `⌈log₂ κ_i(Y_i)⌉` bits, and Alice outputs a `z` that witnesses the goodness of that part for her `x`. Lower bound: in a protocol of cost `d`, the words sent on the inputs `y ∈ Y′_i` have length at most `d` (each such `y` occurs in an input satisfying the promise) and form a prefix code, so at most `2^d` words occur. For each word `w` the set of `y ∈ Y′_i` on which `w` is sent is good, because Alice's output is a function of `x` and `w`. Hence `κ_i(Y′_i) ≤ 2^d`.

(b) Upper bound: the Bobs run the protocols of (a) one after another in a fixed order; this is a protocol in which each Bob sends one message, it satisfies (A1), and its cost is `∑_i ⌈log₂ κ_i(Y_i)⌉`. Such protocols are Bobs-only protocols, so `D_2^B ≤ D_2^1 ≤ ∑_i D^1(P_i)`. Lower bound: by (A1) a Bobs-only protocol is a finite binary tree in which every inner node `v` has a speaker `Bob_{i(v)}`, whose bit is a function of `y_{i(v)}` and `v`. As Alice is silent, the set of `(y_1, …, y_ℓ) ∈ Y′_1 × ⋯ × Y′_ℓ` reaching `v` is a box `B_{v,1} × ⋯ × B_{v,ℓ}`, and a node of `Bob_i` splits `B_{v,i}` in two and leaves the other factors unchanged. Leaves: if `λ` is a leaf with `B_{λ,j} ≠ ∅` for all `j`, then every `B_{λ,i}` is good for `P_i`. Indeed, fix `i`, and for `j ≠ i` fix `y⁰_j ∈ B_{λ,j}` and `x⁰_j` with `(x⁰_j, y⁰_j) ∈ dom(P_j)`. For `x_i ∈ X_i` let `z_i` be the `i`-th component of Alice's output at `λ` on `(x_i, (x⁰_j)_{j ≠ i})`. For every `y_i ∈ B_{λ,i}` with `(x_i, y_i) ∈ dom(P_i)` the input `((x_i, x⁰), (y_i, y⁰))` satisfies the promise and reaches `λ`, so `(x_i, y_i, z_i) ∈ P_i`. (Alice's output may depend on all of `x`; only one point is used in the other coordinates.) Adversary: let `Φ(v) = ∑_i ⌈log₂ κ_i(B_{v,i})⌉`; at the root the box is `Y′_1 × ⋯ × Y′_ℓ`, every `κ_i` is at least 1, and `Φ = ∑_i ⌈log₂ κ_i(Y_i)⌉`. At a node `v` of `Bob_i` with all `κ_j(B_{v,j}) ≥ 1`, the two parts `B′, B″` of `B_{v,i}` satisfy `κ_i(B′) + κ_i(B″) ≥ κ_i(B_{v,i})`; go to the child with the larger value. There `κ_i` is at least `κ_i(B_{v,i})/2`, hence at least 1, and `⌈log₂ κ_i⌉` has decreased by at most 1; the other terms of `Φ` are unchanged. The path so defined ends at a leaf `λ` with all `B_{λ,j}` nonempty, where `Φ(λ) = 0` by the statement on leaves. So the path has at least `∑_i ⌈log₂ κ_i(Y_i)⌉` bits, and it is followed by an input satisfying the promise (take `y_j ∈ B_{λ,j} ⊆ Y′_j` and a matching `x_j`). By (a) this number is `∑_i D^1(P_i)`. ∎

Remark 5.9 (on Proposition 5.8). (i) The model. (A1) is the reading of the asynchronous model of [HK17] described in Section 2.4. For protocols in which each Bob sends one message, [HK17] state that the identity of the next speaker is determined by the previous messages; for Bobs-only protocols the conference version does not say how the speaker is determined, beyond the general convention quoted in Section 2.4. An assumption of this kind is needed: if every bit carries the identity of its sender and `Bob_1` may, depending on `y_1`, leave the opening to `Bob_2` (who starts if `Bob_1` has not spoken within a fixed waiting time, or by a fixed priority rule), then for the equality function on a three-element set, for which `κ = 3` and `D^1 = 2`, two copies can be handled with at most `3 < 4` bits (`Bob_1` sends one bit if `y_1 ∈ {0, 1}` and yields if `y_1 = 2`; `Bob_2` sends `y_2` with the code `0, 10, 11`). In that protocol the order of the speakers carries information, and `Bob_2` has to detect that `Bob_1` is silent; (A1) excludes this. The condition `dom(P_i) ≠ ∅` cannot be dropped either: if `dom(P_1) = ∅` and `Z_1 ≠ ∅`, the promise is void and the cost of `P_1 × P_2` is 0 for every `P_2` with `Z_2 ≠ ∅`, while `D^1(P_1) + D^1(P_2) = D^1(P_2)` can be positive. (ii) Rounding. The value in (b) is `∑_i ⌈log₂ κ_i⌉` and not `⌈∑_i log₂ κ_i⌉`; for `κ = 3` and `ℓ = 3` these are 6 and 5. Each bit of a Bob splits one factor of the box, so a fractional remainder in one coordinate cannot be used in another. (iii) Special cases. For a total function a set is good if and only if all its columns are equal, so `κ` is the number `c` of distinct columns and Remark 5.7 is the case of total functions. Since protocols in which each Bob sends one message are Bobs-only protocols, the lower bound in (b) implies that of [HK17, Claim 21] for such relations. (iv) Question 22. Under the reading (A1) of the model, the inequality asked for in Question 22 of [HK17] holds, with equality, for every finite relation with nonempty domain. We did not find this statement in the conference version of [HK17] or in the literature we searched; we have not seen the full version of [HK17]. (v) The function INBA. [HK17, Example 25] derive `D_2^B(INBA^ℓ) ≥ ℓ log n` from Claim 21, which is a bound for `D_2^1`, and state in the next paragraph that proving `D_2^B(INBA^ℓ) = Ω(ℓ log n)` "would strengthen the gap"; so the superscript `B` in the former formula should presumably be read as `1`. For the partial function `INBA_n` of [HK17, Definition 24] (Alice holds `x ∈ {0,1}^n`, Bob holds `(u, v)` with `u ≠ v`, the promise is `x ∈ {u, v}`, and the output says whether `x = u`), a set of pairs is good if and only if it is contained in `U_1 × U_0` for some partition `{0,1}^n = U_1 ⊔ U_0` (pairs with `u = v` are outside the domain and do not change `κ`). A cover of all pairs by `k` good sets, with partitions `(U_1^{(r)}, U_0^{(r)})`, therefore exists if and only if the sets `A_x = {r : x ∈ U_1^{(r)}}` form an antichain of `2^n` subsets of `{1, …, k}`. These sets are distinct, so `k ≥ n` (by Sperner's theorem, `κ(INBA_n)` is the least `k` with `C(k, ⌊k/2⌋) ≥ 2^n`, which is at least `n + 1`). Hence, under (A1), `D_2^B(INBA_n^ℓ) = ℓ · D^1(INBA_n) ≥ ℓ · ⌈log₂ n⌉`. The upper bound for M1 in [HK17, Example 25] is stated there without proof, so no separation of M1 from Bobs-only protocols in M2 is claimed here; and nothing is said about protocols in which Alice speaks, in particular about the conjecture `D_2(INBA^ℓ) = Ω(ℓ log n)` of [HK17]. (vi) Scope. The argument is for deterministic protocols and finite sets; it does not apply to randomized or nondeterministic protocols.

## 6. Limits and examples

### 6.1 Functions of rank one

- `f(x, y) = x` on one bit (it does not depend on `y`; `D(f) = 1`). Alice sends `x_1 ⊕ ⋯ ⊕ x_k`, so `T_mono(f^{⊕k}) = 1` for all `k`. A bound `Ω(k)` is false already for monochromatic leaves.
- `f(x, y) = x ⊕ y` (`D(f) = 2`, `rank(M_f) = 1`, `h(f) = 0`, `W(M_f) = 1`). For all `k`, `T_ph(f^{⊕k}) = 0` and `T_{B-out}(f^{⊕k}) ≤ 1` in the model of Theorem 2, and `T_2^{ph,AB}(f^{⊕k}) = 0`, `D_2^{AB→A}(f^{⊕k}) = 1` in the model of Theorem 1.

So in Theorem 2(b) the bound with `D(f)` in the numerator needs the condition `rank(M_f) ≥ 2`, and for all `f` the numerator must be `h(f)` (or `max(0, D(f) − 2)`); the denominator `log₂(· + 2)` avoids division by zero. In Theorem 1 the additive constant in `(D(f) − 4)/2` must allow the value to be nonpositive (Remark 3.2).

### 6.2 Two messages and monochromatic leaves

Consider protocols with exactly two messages (Alice, then Bob; no third message) whose leaves are monochromatic. If two rows `x, x′` in the same cell of Alice differ in some column `y`, then `(x, y)` and `(x′, y)` reach the same leaf, which is then not monochromatic. So all rows in a cell of Alice must be equal, and the model degenerates to one-way communication from Alice. For the index function `IDX_n : {0,1}^n × [n] → {0,1}`, `IDX_n(x, y) = x_y`, we have `q(X) = n`, hence `W ≤ n` and the limit in Theorem 1(d) is at most `log₂ n`; but `M^{⊗k}` has `2^{k(n−1)+1}` distinct rows, so the cost in the degenerate convention is at least `k(n − 1) + 1`. Theorem 1(d) therefore requires one of the conventions of Remark 3.1.

### 6.3 Row sets that are not products; Bob mixing coordinates

Let `f = AND` on one bit, `M = [[+1, +1], [+1, −1]]`, `k = 2`, and `A = {(0,0), (1,1)}` (the diagonal). On `A`, `(x_1 ∧ y_1) ⊕ (x_2 ∧ y_2) = x ∧ (y_1 ⊕ y_2)`.

- For Theorem 1. The projections of `A` are `{0,1}` and `{0,1}`, and `q_{M ⊗ M}({0,1}²) = 4 = q_M({0,1})²`, but `q_{M ⊗ M}(A) = 2`. So the statement "the weight of `A` equals the weight of the product of its projections" ([KKN95, Lemma 4.5(2)], valid for tuple outputs) is false for the XOR. Lemma 4.1 gives the correct value here: `Q_1 = 2`, `Q_2 = 1`. For `IP_h` and the diagonal of `k` copies the two quantities are `2^h` and `2^{kh}`.
- For Theorem 2. Let Alice restrict to `A` with one bit and let Bob send the bit `y_1 ⊕ y_2`, which depends on two coordinates. On the part `B = {(0,0), (1,1)}` the function is constant, so `A × B` is a monochromatic leaf. But `B` is not a box, and `M[proj_i(A), proj_i(B)]` has rank 2 for `i = 1, 2`: the conclusion of Lemma 5.5 fails, and the potential evaluated on the box of projections is `2 > 1`. For `IP_m` and the diagonal `A = {(x, …, x)}`, suppose that Alice sends nothing further. An unrestricted Bob reaches a phase leaf by sending the `m` bits of `y_1 ⊕ ⋯ ⊕ y_k`. For a coordinate-local Bob, Lemma 5.5 requires every `M[proj_i(A), B_{ℓ,i}]` to have rank 1; here `proj_i(A)` is the set of all rows, and two different columns of the matrix of `IP_m` are not projectively equal, so every `B_{ℓ,i}` is a single column and Bob sends `k · m` bits. (If Alice may speak, she can send `x` with `m` bits, after which every leaf consists of one row; the comparison concerns the bits of Bob.)

This is the point at which the proof of Theorem 2 does not extend to general two-party protocols. When Bob's bits depend on several coordinates, the conclusion of Lemma 5.5 fails, as the example with `k = 2` shows. The splitting step has no counterpart either. Lemma 5.4(iii) is stated for a box and a split of one factor. If, for a set `B` that is not a box, the potential is taken on the box of the projections of `B`, then one bit of Bob can shrink several projections at once, while Lemma 5.3 accounts for a loss `C` in one factor only. For example, let `f = AND` on one bit, `k = 3`, `A = X³` and `B = {(0,0,0), (1,1,1)}` (reached from `Y³` by the bits `y_1 ⊕ y_2` and `y_2 ⊕ y_3`). The box of projections of `B` is `Y³`, on which the potential is `N_Y(1_X)³ = 2³ = 8`. The bit `y_1` splits `B` into two points, and on each of them the potential is 1. Here `C = H_2 (1 + ln 2) < 2.54`, so the inequality `Φ ≤ C · (Φ_0 + Φ_1)` fails (`8 > 5.08`).

### 6.4 Three messages: the addressing function

For a rectangle `A × B` let `W(A, B)` denote `W` of the submatrix. The capacity `W` obeys the following rules along a protocol tree.

Proposition 6.1 (switching inequalities). For a split of the rows `A = A_0 ⊔ A_1`: `W(A, B) ≤ W(A_0, B) + W(A_1, B)`. For a split of the columns `B = B_0 ⊔ B_1`: `W(A, B) ≤ 2 · W(A, B_0) · W(A, B_1)`. Consequently, if a protocol with phase leaves for `f^{⊕k}` (any number of rounds) has depth at most `T` and on every path Bob sends at most `b` bits in total (`0 ≤ b ≤ T`), then `k · log₂ W(M_f) + 1 ≤ 2^b · (T − b + 1)`.

Proof. Rows: the union of two covers. Columns: let `w^0, w^1` be minimum-cost covers for `(A, B_0)` and `(A, B_1)`, with costs `W_0, W_1`; give `S ∩ S′` the weight `w^0_S w^1_{S′}`. This is a cover, and `q_B(S ∩ S′) ≤ q_{B_0}(S) + q_{B_1}(S′)`, so its cost is at most `W_0 ∑ w^1 + W_1 ∑ w^0 ≤ 2 W_0 W_1` (as `q ≥ 1`, `∑ w ≤ W`). With `Q = log₂(2W)`: `Q ≤ 1 + max(Q_0, Q_1)` at a node of Alice, `Q ≤ Q_0 + Q_1` at a node of Bob, and `Q = 1` at a phase leaf. Induction on the tree gives `Q(root) ≤ F(T, b) = 2^b(T − b + 1)`: at a node of Alice `1 + F(T − 1, min(b, T − 1)) ≤ F(T, b)`, at a node of Bob `2F(T − 1, b − 1) = F(T, b)`. If one of the two children of a node is empty, `W` is that of the other child, and `F(T − 1, b′) ≤ F(T, b)` for `b′ ≤ min(b, T − 1)`. Finally `W(M_f^{⊗k}) = W(M_f)^k` by Theorem 1(a). ∎

Here `b` is the total number of bits of Bob on a path, for all `k` copies together, not per copy. For `b = 0` this is a one-way bound; once `2^b ≥ k · log₂ W(M_f) + 1` the inequality is implied by `T ≥ b` and has no content. That this is not an artefact is shown by the following example.

Proposition 6.2 (addressing). Let `g_n(x; (j, y)) = y_{x_j}` for `x ∈ [n]^n`, `j ∈ [n]`, `y ∈ {0,1}^n`, and `F_n = g_n ⊕ g_n^⊤` on independent inputs. Then `W(M_{F_n}) ≥ 2^{n−1}` and `W(M_{F_n}^⊤) ≥ 2^{n−1}`, so two-message protocols for `F_n^{⊕k}`, in either order, cost at least `k(n − 1)`; but there is a three-message protocol with phase leaves for `F_n^{⊕k}` of cost `4k⌈log₂ n⌉`, in which every bit of Bob depends on one coordinate.

Proof. For a row set `S ⊆ [n]^n` let `s = max_j |proj_j S|`. Then `|S| ≤ s^n`, and `q(S) ≥ 2^{s−1}` (for the maximising `j`, the columns `(j, y)` realise all sign patterns on `proj_j S`). The function `φ(s) = (s − 1) ln 2 − n ln s` is decreasing on `[1, n]`, so `s^n · 2^{n−1}/n^n ≤ 2^{s−1}`: the uniform weight `2^{n−1}/n^n` is dual feasible and `W(M_{g_n}) ≥ 2^{n−1}`. By Theorem 1(a), `W(M_{F_n}) = W(M_{g_n}) W(M_{g_n}^⊤) ≥ 2^{n−1}`, and symmetrically for the transpose. For the protocol, in each copy Alice holds `(x, (j′, y′))` and Bob holds `((j, y), x′)`: Alice sends `j′`, Bob sends `x′_{j′}` and `j`, Alice sends `x_j`. Then Alice knows `y′_{x′_{j′}}` and Bob knows `y_{x_j}`, and the product of their local signs is the value. ∎

So the quantity `log₂ W`, which equals the amortized two-message cost, exceeds the amortized cost of general protocols exponentially for this function, and Theorem 1 cannot be extended to three messages with the same quantity.

### 6.5 The two models are incomparable

Two-message protocols allow Bob to mix coordinates but have one alternation; Bob-local protocols have unbounded alternation but Bob's bits are local. The protocol of Proposition 6.2 is Bob-local with three messages and cost `O(k log n)`, while every two-message protocol for the same function costs at least `k(n − 1)`; so Theorem 2 does not follow from Theorem 1, and the inequality of Proposition 6.1 is void for protocols in which Bob sends `Ω(k)` bits. Conversely, the bound of Theorem 1 holds for two-message protocols that are not Bob-local. Theorem 2 is not a consequence of the one-round and two-round direct-sum theorems of [FKNN95] and [KKN95] either, nor of their bound for unbounded rounds, which has the exponent `1/2`.

### 6.6 What is not claimed

- Nothing is claimed for general two-party deterministic protocols; the exponent `1/2` of the general XOR bound, and of the direct-sum bound, is unchanged.
- Partial functions and relations are outside the scope of Theorems 1 and 2 (the only statement of this note about them is Proposition 5.8, for protocols in which Alice is silent): Lemma 4.1 and Lemma 5.5 use `M(x, y)² = 1` at points that, for a partial function, may lie outside the domain.
- Theorem 2 has a factor `log D(f)`. It does not show that the direct sum holds without loss in M2, and we do not know whether the factor is necessary. The lower bound `k · h(f)` is false in both models: for `M = [[+1,+1,+1],[+1,+1,−1],[+1,−1,+1]]` (`h = 2`, `W = 3`) three copies cost `5 < 6`, because Alice can encode the three rows jointly.
- For the point-to-point model M4 of [HK17], a simulation in M2 has to pay for the addresses of Alice's messages; we do not state a bound for M4. (A deterministic bound for M4 in a randomized unit follows from [HK17, Theorem 12]; see Section 1.3.)
- Remark 3.6 is the only statement for different functions `f_1, …, f_k` in the setting of Theorem 2.
- The loss in Theorem 2 is multiplicative, `1/log₂ D(f)`. It should not be described as an additive loss `O(log n)` of the kind in [FKNN95] and [KKN95]; and its unit is `D(f)`, not the one-round complexity, which can be exponentially larger.

## 7. Sanity checks

- Upper bounds. In both models `k` copies can be handled one after another. In the model of Theorem 2, Alice alone can send the projective classes of her `k` rows, so `T_ph(f^{⊕k}) ≤ ⌈k log₂ m_proj⌉`; when `rank(M_f) ≥ 2` we have `D(f) ≤ ⌈log₂ m_proj⌉ + 2 ≤ 4 log₂ m_proj`, and the lower bound of Theorem 2(b) is below this upper bound. When `m_proj = 1` the upper bound is 0, in agreement with Section 6.1.
- One copy. For `k = 1` a Bob-local protocol is an arbitrary protocol, and the bounds of Theorem 2 are at most `log₂ L(f) ≤ h(f)`.
- Standard functions for Theorem 1. For `EQ_n` and `DISJ_n` (`n ≥ 2`) and `IP_n`, the rank is `2^n` and `q(X) = 2^n`, so `W = 2^n` and `log₂ W = n`, equal to the one-way upper bound per copy.
- Partition number. For the functions `h` of [AKK16] with `D(h) ≥ (log χ(h))^{2−o(1)}`, both theorems give bounds far above `k · log χ(h)`. There is no contradiction with `χ(h^{⊕k}) ≤ χ(h)^k`: a small partition of `h` into monochromatic rectangles is not the set of leaves of a two-message protocol (already for one copy `T_2(h) ≥ (D(h) − 4)/2`), and in the model of Theorem 2 the product partition of `h^{⊕k}` is not generated by a Bob-local protocol tree; the proofs constrain the branching of the tree and do not count terminal rectangles. In this sense the two lower bounds lie outside the reach of counting terminal rectangles, in models where one party is restricted.
- Small cases by computer. The script `verify.py` of the repository recomputes the quantities of this note by brute force on small sign matrices and small `k` (exact linear programs with primal and dual certificates for `W_λ` and `N_B`, exhaustive dynamic programming over all two-message protocols and over all Bob-local protocols, and over all protocols in which Alice is silent) and checks the inequalities and the examples of Sections 3 to 7 on these instances. At these sizes the constants `H` and `C` are far from being attained, so the computations test the components of the proofs and the examples, not the strength of the bounds.

## 8. Questions

1. Is the factor `log D(f)` in Theorem 2(b) necessary? Is there a total `f` for which Bob-local protocols for `f^{⊕k}` save more than a constant factor against `k · D(f)`? Do the savings of [MS25] occur in the Broadcast Model?
2. Is there a quantity for three-message protocols (or for protocols with a bounded number of alternations) that is multiplicative under the XOR and equals the amortized cost, as `W` does for two messages?
3. Can the cost of making Bob's bits coordinate-local be bounded for general protocols? The examples of Section 6.3 show that this is where an exponent above `1/2` for general protocols would have to be paid for.
4. Do Theorems 1 and 2 extend to partial functions, in particular to the function INBA of [HK17] (for protocols in which Alice speaks; Proposition 5.8 treats those in which she is silent)?
5. Does Theorem 2(b) hold for different functions `f_1, …, f_k`, with `∑_i D(f_i)/log₂ D(f_i)`?

## 9. Formalization status

None of the statements of this note has been formalized; the proofs are on paper only.

## References

- [AKK16] A. Ambainis, M. Kokainis, R. Kothari. Nearly optimal separations between communication (or query) complexity and partitions. CCC 2016, LIPIcs 50, 4:1–4:14, DOI 10.4230/LIPIcs.CCC.2016.4. Predecessors: arXiv:1512.00661, arXiv:1512.01210.
- [Chv79] V. Chvátal. A greedy heuristic for the set-covering problem. Mathematics of Operations Research 4(3) (1979), 233–235.
- [CKMS26] N. Chukhin, A. S. Kulikov, I. Mihajlin, A. V. Smal. Solving one of many instances is almost as hard as solving one. arXiv:2611.36230 (v1, 2026).
- [FKNN95] T. Feder, E. Kushilevitz, M. Naor, N. Nisan. Amortized communication complexity. SIAM Journal on Computing 24(4) (1995), 736–750.
- [HK17] I. Hazan, E. Kushilevitz. Two-party direct-sum questions through the lens of multiparty communication complexity. DISC 2017, LIPIcs 91, 26:1–26:15. (Conference version; the full version was not consulted.)
- [Hru25] P. Hrubeš. Hard submatrices for non-negative rank and communication complexity. Computational Complexity 34(2) (2025), Article 9, DOI 10.1007/s00037-025-00269-4. Preliminary version: CCC 2024, LIPIcs 300, 13:1–13:12 (the results are numbered differently there; lemma numbers in this note refer to the journal version).
- [IR24] S. Iyer, A. Rao. An XOR lemma for deterministic communication complexity. FOCS 2024, pp. 429–432; arXiv:2407.01802.
- [Iye25] S. Iyer. Lifting for arbitrary gadgets. arXiv:2503.24351 (2025).
- [KKN95] M. Karchmer, E. Kushilevitz, N. Nisan. Fractional covers and communication complexity. SIAM Journal on Discrete Mathematics 8(1) (1995), 76–92.
- [Mac26] S. Mackenzie. Lossless hardness condensation in deterministic communication complexity. arXiv:2609.28691 (v1, 2026). (Preprint.)
- [MS25] S. Mackenzie, A. Saffidine. Refuting the direct sum conjecture for total functions in deterministic communication complexity. STOC 2025, pp. 572–583; arXiv:2411.19003.
- [She26] A. A. Sherstov. Optimal XOR lemmas for information complexity. arXiv:2611.30432 (v1, 2026). (Preprint.)
- [Yu22] H. Yu. Strong XOR lemma for communication with bounded rounds. FOCS 2022, pp. 1186–1192; arXiv:2208.11152.
