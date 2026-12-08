# Two XOR Lemmas for Deterministic Communication in Restricted Models

**For two-message protocols, computing the XOR of k copies of a total Boolean function f costs at least k·log₂ W(M_f) ≥ k·(D(f) − 4)/2, where W is a fractional covering number of the sign matrix that is multiplicative under tensor products. For protocols with any number of rounds in which every bit of Bob depends on a single coordinate (the Broadcast Model M2 of Hazan and Kushilevitz), it costs at least k·D(f)/(26·log₂ D(f)) whenever the sign matrix of f has real rank at least 2.**

[![verify](https://github.com/ObuchiYuki/deterministic-xor-lemmas/actions/workflows/verify.yml/badge.svg)](https://github.com/ObuchiYuki/deterministic-xor-lemmas/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24968887.svg)](https://doi.org/10.5281/zenodo.24968887)

**Author:** Yuki Obuchi  
**First published:** 2026-12-08  
**DOI:** [10.5281/zenodo.24968887](https://doi.org/10.5281/zenodo.24968887) (all versions)  
**Status:** research note (not peer-reviewed). There is no Lean formalization; the proofs are on paper only. Small cases are recomputed by an exact-arithmetic script ([verify.py](verify.py)).

## Setting

`X, Y` are nonempty finite sets and `f : X × Y → {0,1}` is a total function. `M_f(x, y) = (−1)^{f(x,y)}` is its sign matrix, `D(f)` its deterministic communication complexity, and `f^{⊕k}(x, y) = f(x_1, y_1) ⊕ ⋯ ⊕ f(x_k, y_k)` the XOR of `k` independent copies. For general deterministic protocols the known lower bound in terms of `D(f)` is `D(f^{⊕k}) = Ω(k·√D(f))` (Iyer and Rao). This note proves bounds that are linear, or linear up to a logarithmic factor, in `k·D(f)` for two restricted classes of protocols.

Leaves. A leaf of a protocol is a *phase leaf* (rank-one leaf) if the sign matrix of the computed function has rank 1 on it. Monochromatic leaves, and leaves on which Alice (or Bob) knows the output, are phase leaves, so a lower bound for phase leaves holds for all of these conventions.

- **Two-message protocols.** Alice sends a word of a prefix code, Bob replies with a word that may depend on Alice's word, and every reached leaf is a phase leaf. `T_2^{ph,AB}` is the minimum worst-case cost. `D_2^{AB→A}` is the two-round convention of Karchmer, Kushilevitz and Nisan [KKN95] in which Alice outputs after the two messages; `T_2^{ph,AB} ≤ D_2^{AB→A} ≤ T_2^{ph,AB} + 1`.
- **Bob-local protocols.** Alice holds `x ∈ X^k` and her bits are arbitrary functions of `x`; Bob holds `y ∈ Y^k` and each of his bits is a function of one coordinate `y_{i(v)}`, where the index `i(v)` may depend on the history; there is no bound on the number of alternations. Equivalently: one Alice and `k` parties `Bob_1, …, Bob_k` on a blackboard. With the requirement that Alice learns all `k` values, this is the Broadcast Model M2 of Hazan and Kushilevitz [HK17] (we follow the conference version of [HK17]; we have not consulted a full version).

`W(M) = W_1(M)`, where for `λ ≥ 0`

`W_λ(M) = min { ∑_S w_S · q_M(S)^λ : w ≥ 0, ∑_{S ∋ x} w_S ≥ 1 for all x ∈ X }`

and `q_M(S)` is the number of columns of `M[S, Y]` up to a global sign. `h(f)` and `L(f)` are the minimum depth and the minimum number of nonempty leaves of a protocol for one copy with phase leaves; `D(f) − 2 ≤ h(f) ≤ D(f)`. `H_m` is the harmonic number. All ranks are real ranks (not sign-rank).

## Results

**Theorem 1 (two-message protocols).** Let `M_i ∈ {+1,−1}^{X_i × Y_i}` (`i = 1, …, k`) be sign matrices on nonempty finite sets, and `f, f_1, …, f_k` total Boolean functions.

- (a) `W_λ(M_1 ⊗ ⋯ ⊗ M_k) = W_λ(M_1) ⋯ W_λ(M_k)` for every real `λ ≥ 0`.
- (b) With `R = rank(M_f)` and `m` the number of rows of `M_f` up to sign: `R ≤ W(M_f)`, `m ≤ 2^{R−1}`, `log₂ W(M_f) ≤ T_2^{ph,AB}(M_f) ≤ log₂ W(M_f) + log₂ H_m + 2 ≤ 2 log₂ W(M_f) + 2`, and `D(f) ≤ log₂ W(M_f) + log₂ H_m + 4 ≤ 2 log₂ W(M_f) + 4`.
- (c) `D_2^{AB→A}(f_1 ⊕ ⋯ ⊕ f_k) ≥ T_2^{ph,AB}(M_{f_1} ⊗ ⋯ ⊗ M_{f_k}) ≥ ∑_i log₂ W(M_{f_i}) ≥ ∑_i (D(f_i) − 4)/2`.
- (d) `lim_{k→∞} T_2^{ph,AB}(f^{⊕k})/k = lim_{k→∞} D_2^{AB→A}(f^{⊕k})/k = log₂ W(M_f)`.

The same holds for the order `BA` with `M_f^⊤`, and `min(log₂ W(M_f), log₂ W(M_f^⊤)) ≥ (D(f) − 4)/2`. The lower bound (c) holds for every output convention. The upper bound in (b) and the limit (d) hold for phase leaves, for the convention in which Alice outputs, and for the convention in which she then announces the output with one more bit; they are **false** for protocols with exactly two messages and monochromatic leaves (index function, Section 6.2 of [PROOF.md](PROOF.md)).

**Theorem 2 (one coordinate-local party, unbounded alternation).** Let `f` be total and `k ≥ 1`.

- (a) Path inequality. Every Bob-local protocol with phase leaves for `f^{⊕k}` has a leaf, reached by an actual input, on which Alice has sent `a` bits and Bob `b` bits with `a + (1 + log₂ C)·b ≥ k·(log₂ L(f) − log₂ H_{|X|})`, where `C = H_{|X|}·(1 + ln L(f))`.
- (b) Lower bound. The cost `T` of every Bob-local protocol for `f^{⊕k}`, under any of the leaf conventions (phase, Alice-output, Bob-output, monochromatic), satisfies `T ≥ (1/26)·k·h(f)/log₂(h(f) + 2) ≥ (1/26)·k·max(0, D(f) − 2)/log₂(D(f) + 2)` for all total `f`, and `T ≥ (1/26)·k·D(f)/log₂ D(f)` whenever `rank(M_f) ≥ 2` (equivalently `h(f) ≥ 1`; in particular whenever `D(f) ≥ 3`).

The same bounds hold in the blackboard model with one Alice and `k` Bobs, and with the roles exchanged. The rank condition cannot be dropped from the second bound (`f(x, y) = x ⊕ y`).

**Corollary 3 (direct sum in the Broadcast Model).** In the model M2 of [HK17] (and in its restriction M3), every deterministic protocol after which Alice knows `f(x_i, y_i)` for all `i` costs at least `(1/26)·k·D(f)/log₂ D(f)` if `rank(M_f) ≥ 2`, and at least `(1/26)·k·h(f)/log₂(h(f) + 2)` for all total `f`.

Also in the note:
- **Lemma C** (one-sided hardness condensation; known): [Mac26, Lemma 5.2] with rows and columns exchanged, with the covering principle of Hrubeš [Hru25]. A proof is included so that the note does not depend on a preprint.
- **Proposition 6.1 and 6.2** (limits of Theorem 1): switching inequalities for `W` along a protocol tree, and a symmetrised addressing function `F_n` for which every two-message protocol for `F_n^{⊕k}` costs at least `k(n − 1)` while a three-message protocol costs `4k⌈log₂ n⌉`. So `W` does not bound three-message protocols.
- **Proposition 5.8** (protocols of M2 in which Alice is silent): under a stated reading (A1) of the asynchronous model, `D_2^B(P_1 × ⋯ × P_ℓ) = ∑_i D^1(P_i)` for finite relations with nonempty domains. This is an elementary adversary argument, recorded for completeness; it is not one of the main statements.

## The idea

Both proofs use a linear program attached to one copy, multiply its dual solutions over the `k` coordinates, and show that the product stays feasible on the row sets `A ⊆ X^k` produced by Alice, which need not be products.

- **Theorem 1** follows the weighted fractional cover method of [KKN95, Section 4] and transfers it to the XOR. The step of that method that uses tuple outputs ([KKN95, Lemma 4.5(2)]) is false for the XOR; it is replaced by an inequality for ordered prefix fibres (Lemma 4.1). Columns are counted up to a global sign, and the rank of the sign matrix bounds the rounding loss, so that the bound does not depend on the size of the domain.
- **Theorem 2** keeps Bob's set a product box (because his bits are coordinate-local). A potential built from a one-copy polytope is followed along one actual history of the protocol: a bit of Alice loses a factor 2, a bit of Bob a factor `2C` (an approximate Minkowski decomposition of the polytope, Lemma 5.3), and at a phase leaf the potential is at most 1 (Lemma 5.5). Balancing of protocol trees and the condensation Lemma C remove the dependence on `|X|`.

The two models are incomparable, and both arguments stop at clear points; Section 6 of [PROOF.md](PROOF.md) gives the examples.

## Where this sits

- **General protocols.** Nothing is claimed for general two-party deterministic protocols. The exponent 1/2 of the general XOR bound (Iyer–Rao [IR24], with an observation of Yang [Iye25]) and of the direct-sum bound (Feder, Kushilevitz, Naor and Nisan [FKNN95]) is unchanged. Whether `D(f^{(k)}) ≥ c·k·D(f)` holds in general is stated as open in [CKMS26]; Mackenzie and Saffidine [MS25] refute the form with additive loss `O(1)`.
- **Theorem 1 and [KKN95].** [KKN95, Theorem 4.2] is a two-round direct-sum theorem (all `k` outputs). Theorem 1 is not a corollary of it: the XOR is a weaker requirement (for `x ⊕ y` on one bit, the two-round direct sum of `k` copies costs `k` and the XOR costs 1), and one step of the proof of [KKN95] fails for the XOR. Theorem 1 is the method of [KKN95, Section 4] transferred to the XOR with that step replaced. XOR lemmas are known for bounded-round randomized protocols with a randomized unit (Yu [Yu22]) and for information complexity (Sherstov [She26]); in our literature search we did not find a deterministic XOR lemma for a constant number of rounds with the deterministic complexity as the unit.
- **Theorem 2 and [HK17].** The model is M2 of [HK17], with the output changed from all `k` values to their XOR. The deterministic results of [HK17] in M2 are of one-round type. Theorem 2 bounds protocols with any number of rounds, but it has a multiplicative loss `1/log₂ D(f)`, its unit is the two-party complexity `D(f)`, and it is restricted to total Boolean functions. It does not answer any named question of [HK17] (Question 1, Question 22, the INBA conjecture, the remark on M4), and it does not show that the direct sum holds without loss in M2. In the terms of [HK17], it says that for total Boolean functions with `rank(M_f) ≥ 2` the deterministic step from M2 to M5 costs at most a factor `O(log D(f))`. In our literature search we did not find an unbounded-round deterministic lower bound of this form in M2; the model and the condensation lemma are known.
- **Counting terminal rectangles.** By Ambainis, Kokainis and Kothari [AKK16], methods that only count terminal rectangles cannot go beyond `k·D(h)^{1/2+o(1)}` for some functions `h`. The bounds here constrain the protocol tree in the restricted models; they say nothing about this limit for general protocols.

This does not establish priority. The proofs use known ingredients (fractional covers, LP duality and greedy rounding [Chv79], Kraft's inequality, support functions of convex sets, balancing of protocol trees, multiplicativity of rank).

## Verifier

[verify.py](verify.py) uses only the Python standard library (3.10+). Linear programs are solved exactly over the rationals and each optimum is certified by a primal and a dual solution; quantities involving natural logarithms (the constants `H` and `C`) are compared in floating point with a small margin. It checks, on small instances:
- Lemma 4.1 on all 3,840 triples (two 2×2 sign matrices, a row set) and the multiplicativity of `W_λ` (Theorem 1(a)) on all pairs of 2×2 matrices for `λ ∈ {0, 1, 2}` and on samples of larger products;
- Theorem 1(b) on all 2×2, 2×3, 3×2 and 3×3 sign matrices (rank, `W`, the two-message cost by exhaustive search, `D`, `h`, `L`), and Theorem 1(c) and the finite form of (d) for `k = 2, 3` copies;
- Theorem 2(a) and 2(b) by exact dynamic programming over all Bob-local protocols for `k = 2` (and some `k = 3`) on small matrices, and Lemmas 5.2, 5.3 by exact LP;
- the examples of Sections 6 and 7 (the index function, AND on the diagonal, the switching inequalities, the addressing function for `n = 2`, the `k = 3` example with cost `5 < 6`, `W = rank` for `EQ_2`, `DISJ_2`, `IP_2`);
- Remark 5.7 and Proposition 5.8 by exhaustive search over protocols in which Alice is silent, on small total functions and random small relations, and the examples of Remark 5.9;
- the numerical estimates in the proofs of Lemma C and Theorem 2(b) (the constant 1/26), over a finite range of `D(f)`.

These are checks of small instances and of the arithmetic, not a proof of the theorems. At these sizes the constants `H` and `C` are far from being attained.

```sh
python3 verify.py          # about 15 s
python3 verify.py --deep   # adds 3×3 matrices with k = 2 and more LPs, about 70 s
```

## Scope and limits

- Only total Boolean functions. Partial functions and relations are outside the scope of Theorems 1 and 2 (the proofs use `M(x, y)² = 1` at points that may lie outside a promise). The only statement about relations is Proposition 5.8, for protocols in which Alice is silent.
- Theorem 2 has a multiplicative factor `log D(f)`; we do not know whether it is necessary. The bound `k·h(f)` is false in both models (an example with `k = 3`, Section 6.6).
- Theorem 2 needs `rank(M_f) ≥ 2` for the form with `D(f)` in the numerator. For different functions `f_1, …, f_k` only the path inequality is stated (Remark 3.6).
- No bound is stated for the point-to-point model M4 of [HK17].
- Theorem 1 does not extend to three messages with the same quantity `W` (Proposition 6.2).
- [PROOF.md](PROOF.md), Section 6.6, lists what is not claimed.

## How it was checked

- The proofs were developed with AI assistance (Claude by Anthropic).
- Theorem 1, and Theorem 2 with Lemma C, each passed independent adversarial checks by AI agents of the same model family and a cross-family check by Gemini (Google). The cross-family checks re-derived the proofs from scratch and checked the explicit constant 1/26 and the degenerate cases (rank one, `D(f) ≤ 2`).
- The English text of the note was checked once more in each family, re-deriving every step from the text alone; Proposition 5.8 and its text were also checked in both families. When this repository was prepared, some comparison sentences in the related-work part were removed or reduced to plain citations.
- There is no Lean formalization; the proofs are on paper only.
- No human expert has reviewed the proofs, and the note is not peer-reviewed.

## References

- [AKK16] A. Ambainis, M. Kokainis, R. Kothari. Nearly optimal separations between communication (or query) complexity and partitions. CCC 2016.
- [Chv79] V. Chvátal. A greedy heuristic for the set-covering problem. Math. Oper. Res. 4(3), 1979.
- [CKMS26] N. Chukhin, A. S. Kulikov, I. Mihajlin, A. V. Smal. Solving one of many instances is almost as hard as solving one. arXiv:2611.36230.
- [FKNN95] T. Feder, E. Kushilevitz, M. Naor, N. Nisan. Amortized communication complexity. SIAM J. Comput. 24(4), 1995.
- [HK17] I. Hazan, E. Kushilevitz. Two-party direct-sum questions through the lens of multiparty communication complexity. DISC 2017 (conference version).
- [Hru25] P. Hrubeš. Hard submatrices for non-negative rank and communication complexity. Computational Complexity 34(2), 2025.
- [IR24] S. Iyer, A. Rao. An XOR lemma for deterministic communication complexity. FOCS 2024; arXiv:2407.01802.
- [Iye25] S. Iyer. Lifting for arbitrary gadgets. arXiv:2503.24351.
- [KKN95] M. Karchmer, E. Kushilevitz, N. Nisan. Fractional covers and communication complexity. SIAM J. Discrete Math. 8(1), 1995.
- [Mac26] S. Mackenzie. Lossless hardness condensation in deterministic communication complexity. arXiv:2609.28691 (preprint).
- [MS25] S. Mackenzie, A. Saffidine. Refuting the direct sum conjecture for total functions in deterministic communication complexity. STOC 2025; arXiv:2411.19003.
- [She26] A. A. Sherstov. Optimal XOR lemmas for information complexity. arXiv:2611.30432 (preprint).
- [Yu22] H. Yu. Strong XOR lemma for communication with bounded rounds. FOCS 2022; arXiv:2208.11152.

Full entries are in [PROOF.md](PROOF.md).

## How to cite

Use GitHub's "Cite this repository" button, or see [CITATION.cff](CITATION.cff).

> Yuki Obuchi. *Two XOR Lemmas for Deterministic Communication in Restricted Models.* Research note, 2026. Zenodo. https://doi.org/10.5281/zenodo.24968887. https://github.com/ObuchiYuki/deterministic-xor-lemmas

## Acknowledgments

The proofs, the text and the verifier were developed and checked with the help of AI assistants: Claude by Anthropic for drafting, the search for proofs and the checks, and Gemini by Google for the cross-family check.

## License

Code (`verify.py`): [MIT](LICENSE). Text (README, PROOF.md, STATEMENTS.md, `paper/`): [CC BY 4.0](LICENSE-docs).
