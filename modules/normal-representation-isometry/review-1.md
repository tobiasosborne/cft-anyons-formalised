# Review 1 of normal-representation-isometry
Reviewer: Claude Opus 5.6. Prover: not recorded in the interface (`prover = ""`). 2026-12-22.
Verdict: ACCEPT
## Findings
No blocker, major or minor. Nothing in the statement, the type or the proof needs an edit.

1. **nit**, `module.toml`: `prover` and `reviewer` are empty. Repair: the orchestrator fills them in on acceptance.

## Checked
- **Truth, and each hypothesis.**
  - *Normality.* Needed. For E infinite dimensional, a representation of the Calkin algebra composed with the quotient map is unital and kills every θ_{x,y}. The relation π(a)s = sa with a = θ_{x,x} would then give s = 0.
  - *K ≠ 0.* Needed when E ≠ 0: for K = 0 the zero map is unital and normal, and there is no isometry. For E = K = 0 the conclusion holds with s = 0, so excluding it loses nothing.
  - *E = 0.* Not excluded by the type, and it need not be. `→⋆ₐ[ℂ]` is unital, so E = 0 gives 1 = π(1) = π(0) = 0 on K, against `Nontrivial K`. This is ⟨1⟩2.
- **Type against statement.** They say the same.
  - `s† ∘L s = 1` is the database's `isometry` (V*V = 1), with s bounded. The database names `LinearIsometry` as the Lean form; the operator form is the one other interfaces use, for example W† ∘L W = 1.
  - `∀ a, π a ∘L s = s ∘L a` is π(a)s = sa for every a in B(E).
  - E and K have independent universes. No separability or dimension is assumed in either version.
- **Inner product.** Conjugate linear in the first slot in the database, in Mathlib and in the proof. `rankOne ℂ x y z = ⟪y, z⟫ • x` is θ_{x,y}z, linear in x and conjugate linear in y. The proof uses linearity in x only, so s is linear, not antilinear. In ⟨1⟩6, θ_{ω,x}θ_{y,ω} = ⟨x,y⟩θ_{ω,ω} has the slots in the right order.
- **Normality and the net P_F.** `IsNormalOn M π` asks, for every real r, for `ContinuousOn` on {X ∈ M : ‖X‖ ≤ r} in the topologies of pointwise convergence.
  - It mentions no sequences, so it gives convergence along every filter that stays in one such ball and has its limit there. `IsNormalOn.tendsto_apply` in `Defs/NormalMap.lean` states this for an arbitrary filter.
  - The proof takes M = univ, r = 1 and the filter `atTop` on `Finset B`. Its needs are ‖P_F‖ ≤ 1 (also for F = ∅), ‖1‖ ≤ 1 and P_F v → v for each v. ⟨2⟩2 supplies them for B of any cardinality.
  - Continuity on unbounded sets is never used, so our notion is enough exactly as it stands. The conclusion is strong convergence in K, as ⟨2⟩3 says.
- **Steps.** Re-derived all of them. ⟨2⟩1: θ_{x,ω}θ_{ω,ω}θ_{ω,y} = ⟨ω,ω⟩²θ_{x,y} = θ_{x,y}. The proof by contradiction in ⟨1⟩4 is sound: ⟨2⟩2 and ⟨2⟩3 do not use q = 0.
- **Lean.** I proved the output in a scratch file along these steps, importing only Mathlib and `CftAnyons.Defs.NormalMap`. The binders and the conclusion are the text of `module.toml` verbatim. It elaborates with no `sorry` and uses only `propext`, `Classical.choice` and `Quot.sound`. It has not been through `check.sh`.

## For the Lean prover
- Basis: `exists_hilbertBasis ℂ E`. Convergence of P_F: `HilbertBasis.hasSum_repr`. Bound: `Orthonormal.inner_sum` with `Orthonormal.sum_inner_products_le`.
- `InnerProductSpace.adjoint_rankOne` gives the adjoint. `LinearMap.isometryOfInner` turns ⟨1⟩6 into the isometry.
- Make ζ opaque (`clear_value`) after ⟨1⟩5, otherwise `map_smul` rewrites inside it.
