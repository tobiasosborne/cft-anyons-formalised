# Review 1 of trace-in-bases
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-19.
Verdict: ACCEPT
## Findings
1. **minor**, interface, output `finite` (step ⟨1⟩3): the statement says that `Tr X` is a nonnegative real number, the Lean type does not. `ENNReal.ofReal (Tr X).re` says nothing about the imaginary part and is `0` for a negative real part. The type is true, but weaker than the statement. Repair: add the conjunct `0 ≤ LinearMap.trace ℂ H X` (order of `ℂ`, so it contains `im = 0`), which ⟨1⟩3 already proves through `trace-norm.pos`, or delete the clause from the statement.
2. **nit**, interface, output `trace` (step ⟨1⟩11 ⟨2⟩1): the type asserts `Summable` only for the family in `(b n)`. The family in `(b' n)` is proved summable in ⟨1⟩11 ⟨2⟩1, so the equality is not an accident of `tsum = 0`, but a reader of the type cannot see that. Nothing is lost: apply the output to `V T V†` on `H'`, which has finite extended trace norm by `extended-trace-norm.isometry`. Adding `Summable (fun n ↦ ⟪b' n, (V ∘L T ∘L V†) (b' n)⟫_ℂ)` as a conjunct costs nothing and saves later modules that step, for instance when they subtract two such sums.
3. **nit**, step ⟨1⟩10 ⟨2⟩3: I found no ready Mathlib lemma that two mutually orthogonal orthonormal families, joined over a sum type, are orthonormal. It is a four-case check on `Fin n ⊕ Fin m`, with `Submodule.inner_right_of_mem_orthogonal` for the mixed cases. ⟨1⟩1(a) for a general finite index type then avoids any arithmetic with `Fin (n + m)`.
4. **nit**, facts used without a declared source. Mathlib v4.36 has all of them and no new truth is needed:
   - ⟨1⟩4 ⟨2⟩1, convergence `P_F x → x`: `HilbertBasis.hasSum_repr`.
   - ⟨1⟩9, Parseval: `HilbertBasis.hasSum_inner_mul_inner`, in exactly the form used.
   - ⟨1⟩4 ⟨2⟩2, the basis of the span: `OrthonormalBasis.span`; the adjoint of an inclusion in ⟨1⟩4 and ⟨1⟩10: `Submodule.adjoint_subtypeL`.
   - ⟨1⟩7 ⟨2⟩1, `n` independent vectors: `exists_linearIndependent_of_le_rank`.
   - `θ_{u,v}`: `InnerProductSpace.rankOne ℂ u v`, with `rankOne_apply` giving `⟪v, x⟫ • u`.
   - Sums in `[0,∞]`: `ENNReal.tsum_eq_iSup_sum`.

No blocker and no major.

## Checked
**Statements, against the Lean types and before the proof.**
- `basis`: true for every index type. The right side is the supremum of finite partial sums, so an uncountable `κ` is harmless. For `κ` empty, `H = 0` and both sides are `0`. For `X = 1` on `ℓ²` both sides are `∞`. Positivity is needed: for the flip on `ℂ²` in the standard basis the right side is `0` and the norm is `2`.
- `finite`: true, also on the zero space. See finding 1.
- `few_large`: true without `X ≥ 0` and without self-adjointness, because only `Re z ≤ |z|` at unit vectors of `V` enters. `V = ⊥` gives `0 ≤ C`. `V` need not be closed: the vectors used are finite combinations of vectors of `V`. The hypothesis `r > 0` is needed for finite dimension (`X = 0`, `r = 0`). `finrank` is not a junk value, since finite dimension is the first conjunct, and `toReal` is not one, by `hT`.
- `trace`: true for arbitrary `T` of finite norm. `Summable` in `ℂ` is absolute summability, as the statement says. For `V` not surjective, the basis vectors `b'_m` need not lie in or be orthogonal to the range of `V`, and Parseval in `H'` covers this. Without `hT` the equality can fail, so the hypothesis is not idle.

**Steps that need an idea, all re-derived.**
- ⟨1⟩4 and ⟨1⟩5: `X_F : E → E`, `ι† x = P_F x` as a vector of `E`, so `ι X_F ι† = P_F X P_F` on `H`. The isometry output applies with both isometries equal to `ι`. The filter is `atTop` on `Finset κ`, which is directed and nonempty, hence nontrivial also for `κ` empty. `⟪y, P_F X P_F x⟫ = ⟪P_F y, X P_F x⟫` converges by joint continuity of the inner product. The bound by `C` holds for every `F`, and `C = ∞` is allowed by the input.
- ⟨1⟩6 and ⟨1⟩7: the count needs only `n` independent vectors in `V`, then an orthonormal basis of their finite-dimensional span. No closedness and no completeness of `V` is used.
- ⟨1⟩10 ⟨2⟩1: the number `C` is finite, so `C − ε < C` is strict, and the case `C < ε` is covered by `n = 0`.
- ⟨1⟩10 ⟨2⟩3: `(e_k)` and `(f_k)` share the index set of size `n`, `(e'_l)` and `(f'_l)` that of size `m`. Both joined families are therefore indexed by the same disjoint union, with matching pairs, so this is a testing sum of `T`. Since `s` is finite, `s' ≤ C − s ≤ ε` is legitimate. `f'_l ∈ G^⊥` gives `⟪f'_l, j†Tι e'_l⟫ = ⟪f'_l, T e'_l⟫`.
- ⟨1⟩10 ⟨2⟩4: the isometry output is stated for different spaces, as needed for `T' : E^⊥ → G^⊥`.
- ⟨1⟩10 ⟨2⟩5: `T − QTQ' = (1−Q)T + QT(1−Q')`, with first part `Σ θ_{f_k, T†f_k}` and second part `Σ θ_{QTe_k, e_k}`. Slots and conjugations are right for an inner product linear in the second slot.
- ⟨1⟩9: the term is `⟪Vv, b'_m⟫⟪b'_m, Vu⟫`, with sum `⟪Vv, Vu⟫ = ⟪v, u⟫`. Only `V†V = 1` is used.
- ⟨1⟩11: the families of `R` are summable by ⟨1⟩8 (for `V R V†` through the isometry output) and those of `T − R` by ⟨1⟩9, so the sums add in both bases. The finite-rank parts cancel and `2ε` is right. No double sum is exchanged.

**Inputs.** `extended-trace-norm.isometry` (⟨1⟩4, ⟨1⟩10, ⟨1⟩11), `.lower_semicontinuous` (⟨1⟩5), `.finite_dim` and `trace-norm.pos` (⟨1⟩3), `mathlib-trace-orthonormal-basis` (⟨1⟩4) and the four definitions are all used, each as its interface states it. None is unused. No trace class, compactness, spectral theorem or functional calculus enters.

**Numerics.** 400 random complex matrices of dimension up to 6, with isometries into dimension up to 9 (`scratch/trace-in-bases/review/check.py`): the two basis sums agree to `1e-14`, `|Tr T|` never exceeds the trace norm, the decomposition of `T − R` holds to `1e-14`, `‖R‖_tr ≤ ‖T‖_tr − s` holds for arbitrary, not only near-optimal, families, and `few_large` holds in the 278 cases with a non-self-adjoint `X` and `r > 0`. This tests finite dimension only.
