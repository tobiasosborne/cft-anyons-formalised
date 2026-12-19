# Review 1 of heat-trace
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-19.
Verdict: ACCEPT

No blocker, no major, 2 minor, 3 nits. Both outputs are true as stated and every step of the proof holds.

## Findings
1. **minor**, interface, types of `limit` and `scalar`: `∀ ε > 0` has no type. In `limit` ε is compared with a value in
   `ℝ≥0∞`, in `scalar` with a real. Repair: `(ε : ℝ) (hε : 0 < ε)` in both, with `< ENNReal.ofReal ε` twice in `limit` and
   `< ε` in `scalar`, as `heat-bands.limit_tail` has it. This is equivalent to ε in `ℝ≥0∞`: for ε = ⊤ use ε = 1. The same
   repair is *necessary* in `smeared-products.trace`, where one ε is compared with both kinds of value, so that the type as
   written cannot elaborate.
2. **minor**, interface, output `scalar`: the TeX statement speaks of the sum `Σ ⟨b_n, X w(θ) b_n⟩`, but its type does not say
   that the family is summable, and Lean's `tsum` is `0` if it is not. The proof does show it (<1>11, with <1>12<2>1), so
   this is no gap. Repair: add the conjunct `(∀ θ, Summable fun n ↦ ⟪b n, (X ∘L w θ) (b n)⟫_ℂ) ∧ …`, outside the
   "eventually", and "the sum converges absolutely" in the TeX. Otherwise say in the docstring that it follows from
   `trace-in-bases.trace` and `extended-trace-norm.ideal`; every user can then get it in two lines.
3. **nit**, interface, gloss of the input `regular`: "finitely many spectral points above r" is the half that is not used.
   <1>6<2>2 uses the other half, "the band at a regular threshold has finite rank".
4. **nit**, <1>10: the Zorn argument repeats what `mathlib-exists-hilbert-basis` gives. Drop it. The prose has only the Zorn
   argument and should cite the truth.
5. **nit**, the definition `extended-trace-norm` is a declared input but is never cited. It is used in every step through the
   macro, so keep it and cite it once, at the statement.

For the Lean prover, no findings:
- `isStarProjection_energyBand` in `Defs/EnergyBand.lean` gives the projection in <1>6<2>2 from `0 ≤ X` and `s ∉ spectrum ℝ X`.
- State <1>6 as a lemma with the bound and the forward limits as hypotheses, not `FullOutput`. Both halves of `limit` use it.
- `trace-in-bases.trace` takes `V` and `b'` as arguments. In the last step of <1>11 take `H' = G`, `V = 1`, `b' = g`.
- The adjoint of `j i` needs `CompleteSpace (K i)`. `Defs/HeatLimit.lean` has it as a `local instance`, so repeat that here.
- `FullOutput` is not in Lean yet. Uniform convergence is best written there as `∀ ξ, ∀ ε > 0, ∀ᶠ i in l, ∀ θ, ‖…‖ < ε`, which
  <1>7 then reads off directly.

## Checked
**1. The outputs, independently of the proof.**
- *Order `W X`.* With `Ŵ = j W j†`: `j W X_i j† − J w X J† = Ŵ D_i + (ŴJ − Jw) X J†`. The first term is at most `M‖D_i‖_tr`. The
  second is a bounded net going strongly to 0 times a fixed trace class operator, so it goes to 0 in trace norm, also along a
  filter without a countable base. True.
- *Order `X W`.* It fails without the adjoint half. Take `X_i = diag(x_0,…,x_{i−1})`, `x_n = e^{−n}`, `X = diag(x_n)` and
  `W_i = |e_0⟩⟨e_{i−1}|`, `w = 0`. Then `W_i → 0` on each vector and `‖W_i X_i‖_tr = x_{i−1} → 0`, but `X_i W_i = x_0|e_0⟩⟨e_{i−1}|` has trace
  norm `x_0 = 1` for all `i`. Here `W_i† e_0 = e_{i−1}` does not tend to 0. The definition `full-output-convergence` demands
  `sup_θ ‖j_i W_i(θ)† j_i† Jξ − J w(θ)† ξ‖ → 0` explicitly, with the same Θ and the same bound M. That is what is needed.
- *Uniformity.* Threshold, basis `v_k` and their number depend on ε, M and X only. The limits are used at the finitely many
  fixed vectors `X v_k`, where the hypothesis is already uniform in θ. So one eventual set serves all θ, for any infinite Θ.
- *Degenerate cases.* Θ empty, no index, `l = ⊥`: trivially true, and a negative `M` is dealt with in <1>6<2>1. `K_i = 0`,
  `𝓗 = 0`, `G = 0`, `n = 0`, `M = 0`: all terms are 0. No `l.NeBot` is needed.
- *Ranges in general position.* Only `j_i† j_i = 1` enters. `J† J = 1` is not needed in `limit`, and in `scalar` it is inside
  `trace-in-bases.trace`.
- *`scalar`.* True for a Hilbert basis with any index type. The family is summable because
  `‖X w(θ)‖_tr ≤ ‖X‖_tr ‖w(θ)‖ < ∞`, and <1>11 shows it. The trace on `K_i` is the unnormalised `LinearMap.trace`, as in the source.
- *Numerically* (`scratch/heat-trace/review/check.py`): 400 random complex cases with `j`, `J` in general position, random `W`, `b`
  and a random projection that does not commute with `X`. The identity of <1>4 and the adjoint identity of <1>9 hold to `1e-14`, and
  the bounds of <1>5 and <1>11 are never violated. A heat limit with tilted ranges shows both orders going to 0, and the
  one-sided example above shows `X W` staying at 1.

**2. Against the source** (`thermal-probes.md`, unchanged since 7ca309f).
- §2, last paragraph, needs `Tr(X_i W_i(t)) → Tr(X w(t))` for `W_i(t) = (B_t − B)†(B_t − B)`. This is `scalar`, with the heat on the left as
  in `thermal-defect`. `output-words` gives `W_i(t)` in full output on `|t| ≤ T`; differences, adjoints and restriction to
  the diagonal of Θ × Θ' are immediate. `scalar` is uniform in `t`, which is more than the source's pointwise limit, and it
  replaces dominated convergence, which would fail along a general filter.
- "The limit is continuous and zero at time zero" is in no output, but `thermal-probe-criterion` does not need more than
  `scalar`: for fixed `i` the function `t ↦ Tr(X_i W_i(t))` is continuous, and the limit is uniform on `|t| ≤ 1` along a nontrivial
  filter, so the limit function is continuous, with value 0 at 0. Its prover should take this route. Bounding
  the sum term by term by `‖X b_n‖ ‖w(t) b_n‖` does not work in an arbitrary basis, because `Σ ‖X b_n‖` may diverge.
- End of §3: closed words after one final heat. `limit` gives trace-norm convergence with the heat on either side, uniformly on a
  set of kernels, which is what `smeared-products.trace` states. For the Gibbs functions the partition function is `scalar` with
  `W_i = 1`; that `1` converges in full output is `heat-functions` at `t = 0`.
- Labels: the source allows words between sectors. One label here, direct sums in `thermal-sectors`, as the notes say.
Nothing later steps use is missing or weaker.

**3. The steps.**
- <1>1 to <1>3: rank at most 1 and norm at most `‖u‖‖v‖`; induction with the triangle inequality and `‖0‖_tr = 0`;
  `A P x = Σ ⟨v_k, x⟩ A v_k` from `P = P†` and `P v_k = v_k`. Correct, also for `P = 0`.
- <1>4: correct. `Ŵ D_i = j W X_i j† − Ŵ J X J†`, and adding `E X J†` gives the claim.
- <1>5: the split is `X = X P + X(1 − P)`, with `P` on the right, the side of `limit_tail`. <1>3 for `A = E X` gives `Σ ‖E X v_k‖`, so
  the tested operator is `(ŴJ − Jw) X P`, as it must be. `P X` never occurs. All terms are upper bounds added in `[0,∞]`, so
  no finiteness is needed. In <1>6 the three bounds are real, which gives finiteness of the left side afterwards.
- <1>6: `Mε/(3(M+1)) + 2Mε/(6(M+1)) + nε/(3(n+1)) < ε`. The hypotheses of `limit_tail` (`0 ≤ X ≤ 1`, finite trace norm, real
  `τ > 0`) and of `regular` (`s > 0`, `s` not in the real spectrum) are met.
- <1>9: the adjoint of `j W† X_i j† − J w† X J†` is `j X_i W j† − J X w J†`, with `X_i`, `X` self-adjoint. Correct.
- <1>11, <1>12: `S` has finite trace norm by `finite_rank`, `T` by `ideal`. Both sums over the one basis of `G` are summable
  before they are subtracted, and `‖F‖_tr < ∞` is shown before `trace-in-bases.trace` is applied to `F`. Correct.
No step needs an idea that the proof does not give.

**4. Inputs.** Only declared inputs are used, each as its interface states it, and each declared input is used.
Total boundedness is not used, as claimed. This is expected: the heat reduces the question to finitely many fixed vectors. The
condition belongs in the definition for `output-words.product`, where `B_i(θ)` acts on the whole orbit `{c(θ')ξ}`, and both users of this
module get `FullOutput` from modules that prove it. Injectivity is not used either, also as claimed, and points to no
problem. It is there for the unitary groups `X^{it}`, and injectivity of `X` is what makes `j_i j_i† Jξ → Jξ` true for all ξ.
