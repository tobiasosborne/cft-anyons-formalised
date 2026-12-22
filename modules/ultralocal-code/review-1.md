# Review 1 of ultralocal-code

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (orchestrator). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, ⟨1⟩4: "an instance in Mathlib" is not quite right. `SeparableSpace TurnL2` is not found by `inferInstance`, because Mathlib has no instance `Fact ((2 : ℝ≥0∞) ≠ ⊤)`. This elaborates:
   `haveI : Fact ((2 : ENNReal) ≠ ⊤) := ⟨by simp⟩; inferInstance`, with `Mathlib.MeasureTheory.Measure.SeparableMeasure` imported.
2. **nit**, ⟨1⟩4: the letters `ε_x` depend on `n` too. In Lean choose `β`, `ε`, `V` once for each `n` and let the circuits refer to that choice, because the output basis of stage `k` must be the input basis of stage `k+1`.
3. **nit**, hint for ⟨1⟩5: one lemma is enough. Two bounded operators out of `HilbertTensorPow E_n n` that agree on the products of vectors `e(f)`, `P f = f`, are equal (slot by slot, then `ext_ptmul`). It is the same argument as in `exponential-cells`.
   - ⟨1⟩6 is then `R(1/n) ∘ V = V ∘ permUnitary (finRotate n)`, and `permUnitary_finRotate_tensorPow` gives the words.
   - In ⟨1⟩7 ⟨2⟩5 the right-hand side is `⟪ptmul y, ptmul x⟫` with `y_p = D†(ε'_{w'(2p)} ⊗ ε'_{w'(2p+1)})`, by `inner_ptmul`, so it is a bounded functional and needs no multilinear map.
4. **nit**, hint for ⟨1⟩7: prove it for `n`, `m` and `hm : m = 2 * n` and specialise to `2^(k+1)` at the end. The regrouping of `∏ j : ZMod m` over parents and children is `binChildren_bijective`.
   `HilbertTensorPow E 2` is `(ℂ ⊗̂ E) ⊗̂ E`. With `ptmul ![y, z]` this is not visible.
5. **nit**, hint for ⟨1⟩8 ⟨2⟩2: `cellArc n r j` is the interior of the union of the bins of its run (`coe_cellArc_eq_interior`), so disjointness off the run comes from disjoint bins, also across the seam.

## Checked

**Statement against the type and the database.** The type has the hypotheses of the text and no more: the ultralocal net, translations of the turn, and `R x (e f) = e (u x f)` for all `x`, `f`. It elaborates in the worktree examples-ultralocal, proof left out.
`H : Type` is needed because `β : ℕ → Type` and `𝒟 : ℕ → Type`, and it is in the type. Letters are elements of a set of vectors of `E_n ⊆ H`, so they are in `Type`. No property of `R` beyond `hRe` is used, and only at `x = 1/n`.

**Every field of `CyclicVectorCode`.** `n`, `neZero`, `n_succ` (`2^(k+2) = 2·2^(k+1)`), `β`, `countable`, `𝒟`, `basis`: ⟨1⟩4, ⟨1⟩10. `shift`, `isBinShift`: ⟨1⟩6. `code = 1` gives `adjoint_comp_code` and `shift_comp_code`.
`circuit` with `pairOp = 1`, `layers = []`, depth and width 0: `hasSum_pair` and `inner_pairOp` are the two claims of ⟨1⟩7. `summable`: every term is `‖1 - 1‖ = 0`. `lift = a` gives `norm_lift_le`, `adjoint_lift`, `tendsto_lift`. `eventually_isBinSupportedOn` is ⟨1⟩9 along `n_k → ∞`. Nothing is missing.

**Cells, ⟨1⟩2.** The run lengths used are 1 (`0 < 1 < n`), `r` and `n-1` for `n ≥ 2`, and 2 on the ring of `m = 2n ≥ 4`. All lie strictly between 0 and `n` or `m`.
At the first stage `n = 2` the induction of ⟨2⟩3 is only its base, `C_1 = c_0`, and `c_1 = C_1ᶜ` as an open arc. The start at `2^(k+1)` is what makes this work, `n = 1` has no cell arc.

**Shift.** `v·v^i = v^{i+1}` and `v^n = u(1) = 1`, so the factor of bin `n-1` goes to bin 0, and `w'_i = w_{i-1}`. This is the direction of `IsBinShift`.

**Refinement.** `v'^2 = v`, so the left half of cell `p` is cell `2p` and the right half is `2p+1 < 2n`, as in `inner_pairOp`. No wrap occurs. `D` preserves inner products because the exponents add.
With the inner product conjugate linear in the first slot, `d(x;y,z) = ⟪ε'_y ⊗ ε'_z, Dε_x⟫` gives `Σ conj d(x;·) d(x';·) = ⟪Dε_x, Dε_{x'}⟫ = δ`, the order of the factors in `hasSum_pair`.

**Support.** `S e(h) = exp⟪v^i g, h⟫ e(v^i f + (h - P_{c_i} h))` was re-derived. It is literally a generator of `expAlgebra e (arcProjection c_i)` with the fixed vectors `v^i f`, `v^i g`. Only `S ∈ A(c_i)` is needed, not that these operators exhaust the algebra.
The passage to all `x, y ∈ E_n` uses `‖θ_{x,y}‖ ≤ ‖x‖‖y‖`. The operators of ⟨2⟩3 are those of `bin-support-of-commuting.main`, including the order of `x` and `y`, and the lemma asks for them at every bin off the run, which is what ⟨2⟩2 gives.

**Run collar, ⟨1⟩9.** The case `s = t` lies in the open interval because `n > 0`. It gives `I ⊆ C`, and `C` is compactly inside `J` by the same output.

**Computed.** Exact fractions for `n = 2, …, 32`: rotation of the cells with the seam, children, runs of every length `0 < r < n` from every start, and the shift of words.
In a discrete one-particle model for `n = 2, 4, 8`: the refinement identities of ⟨1⟩7 ⟨2⟩2 and ⟨2⟩5, the seam identity of ⟨1⟩6 and the formula for `S`, errors below `1e-14`.

**Inputs.** Every `\mref` and `\dref` of the proof is declared, no module input is unused, the types agree with the outputs, and the hypotheses are met where they are used. I took the inputs as given, also `exponential-cells` and `bin-support-of-commuting`.

**Title and notes.** "Without gates and without error" is what is proved. The notes say that the net is not a conformal field theory and that the code says nothing about gates for an interacting net. I found no overclaim.
