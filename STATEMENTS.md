# Statements and check levels

Check levels count independent adversarial checks by AI agents: "same-family" means checkers built on the same model family as the derivation (Claude by Anthropic); "cross-family" means a checker built on a different model family (Gemini by Google). No statement has been reviewed by a human expert, and none is formalized in Lean. Numbering follows [PROOF.md](PROOF.md).

All statements are for total Boolean functions on nonempty finite sets, deterministic protocols, and worst-case cost.

| Statement | Hypotheses | Check level |
|---|---|---|
| Theorem 1(a): `W_λ(M_1 ⊗ ⋯ ⊗ M_k) = ∏ W_λ(M_i)` | sign matrices on nonempty finite sets, real `λ ≥ 0` | same-family ≥ 1 / cross-family 1 |
| Theorem 1(b): `R ≤ W`, `m ≤ 2^{R−1}`, `log₂ W ≤ T_2^{ph,AB} ≤ log₂ W + log₂ H_m + 2`, `D(f) ≤ log₂ W + log₂ H_m + 4` | total `f` | same-family ≥ 1 / cross-family 1 |
| Theorem 1(c): `D_2^{AB→A}(⊕ f_i) ≥ T_2^{ph,AB}(⊗ M_{f_i}) ≥ ∑ log₂ W(M_{f_i}) ≥ ∑ (D(f_i) − 4)/2` | total `f_1, …, f_k`; any output convention for the lower bound | same-family ≥ 1 / cross-family 1 |
| Theorem 1(d): amortized two-message cost equals `log₂ W(M_f)` | phase leaves, Alice-output, or Alice-output plus one announced bit; false for exactly two messages with monochromatic leaves | same-family ≥ 1 / cross-family 1 |
| Proposition 6.1 (switching inequalities) and Proposition 6.2 (addressing function `F_n`) | as stated | same-family ≥ 1 / cross-family 1 |
| Theorem 2(a): path inequality | Bob-local protocols with phase leaves for `f^{⊕k}` | same-family 1 / cross-family 1 |
| Theorem 2(b): `T ≥ (1/26)·k·h(f)/log₂(h(f) + 2)` for all `f`; `T ≥ (1/26)·k·D(f)/log₂ D(f)` if `rank(M_f) ≥ 2` | Bob-local protocols, any leaf convention; also the blackboard model with one Alice and `k` Bobs | same-family 1 / cross-family 1 (the explicit constant 1/26: cross-family 1, and both checks of the text) |
| Corollary 3: direct sum in M2 and M3 | as Theorem 2(b) | checks of Theorem 2 and of the text (both families) |
| Lemma C (one-sided condensation; known, [Mac26, Lemma 5.2] after transposition) | total `f` | same-family 1 / cross-family 1 |
| Lemma 5.6 (balancing) | total `f` | as Theorem 2 (part of its proof) |
| Remark 5.7 (total functions, Alice silent) | total `f` | same-family 2 / cross-family 1 |
| Proposition 5.8 (Alice silent, finite relations) | reading (A1) of the model; `dom(P_i) ≠ ∅` | statement: same-family 2 / cross-family 1; text: same-family 1 / cross-family 1 |

In addition, the English text of the note (all sections) was checked once in each family by re-deriving every step from the text alone. When this repository was prepared, some comparison sentences in Section 1.3 were removed or reduced to plain citations, and one sentence after the proof of Corollary 3 was removed; the description of `verify.py` in Section 7 is new.

## What is not claimed

- Nothing for general two-party protocols; the exponent `1/2` of the general XOR and direct-sum bounds is unchanged.
- No loss-free direct sum in M2: the loss in Theorem 2 is the multiplicative factor `log₂ D(f)`, not an additive `O(log n)`, and its unit is `D(f)`, not the one-round complexity.
- No answer to a named question of [HK17]. Proposition 5.8 shows, under the reading (A1), that the inequality asked for in their Question 22 holds with equality for finite relations with nonempty domain; we did not find this in the conference version of [HK17] or in the literature we searched, and we have not seen the full version.
- No statement for partial functions or relations except Proposition 5.8; no statement for the point-to-point model M4; no separation of M1 and M2.
- Lemma C is not new; it is included with a proof for completeness.
