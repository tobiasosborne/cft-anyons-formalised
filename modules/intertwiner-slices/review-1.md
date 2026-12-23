# Review 1 of intertwiner-slices
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, interface: the input `normal-extension.agree` is not used, as the remark says. `isNormalOn_iff_finite_tests` is in
   `Defs/NormalMap.lean`, so the Lean file does not need the module for it either. Drop the input.
2. **nit**, interface: the type of `extend` writes `centralizer` without `Set.`. Write `Set.centralizer` or `open Set`.

No blocker, no major, no minor.
## Checked
**Statement of *extend*.** True also for K₁ = 0 or K₂ = 0 (then T = 0), and for G = ∅, where the hypothesis says that A(J) is the scalars and
the claim follows from π_i(1) = 1 and linearity. H ≠ 0 because of the vacuum. T is an arbitrary bounded operator between different spaces.
The Lean type agrees with the text; {J} is the singleton family of arcs.

**Statement of *vanish*.** I₁ is bounded through `IsLocalisedIn.bounded`; I₂ may contain or touch ∞. The relation for T is asked on A(I₁)
only, and disjointness is a condition on all bounded arcs, so the extension in ⟨1⟩5 to ⟨1⟩8 is needed, and it is there. If the arc algebras are
scalar, ρ and σ are the identity on them, hence not disjoint, and the claim is empty. `AreDisjoint ρ σ` and `hTi` have the same direction,
T ρ(a) = σ(a) T. The Lean type agrees with the text. `AreDisjoint` is not yet in the library (`lean_status = "todo"`); I read its `lean_form`.

**extend.** D is a unital *-subalgebra because both conditions are asked. Norm limits stay in one ball, where normality applies.
`kaplansky-density.selfadjoint` needs a norm-closed *-subalgebra and b = b* in its bicommutant with ‖b‖ ≤ 1; these are ⟨2⟩1 to ⟨2⟩3 and the
assumption of ⟨2⟩4. The approximant lies in D ⊆ A(J) and in the unit ball, so normality of π₁ at η and of π₂ at Tη can be used together.

**Slices.** With V_η ξ = ξ⊗η, (c⊗1)V_η = V_η c, and the adjoint for c* is V_η*(c⊗1) = cV_η*. ⟨1⟩4: c⊗1 for c ∈ A(I₁)' commutes with
WaW* = a⊗1 and with WbW* = 1⊗b, so W*(c⊗1)W ∈ (A(I₁) ∪ A(I₂))' commutes with T. ⟨1⟩5 uses ρ(a), σ(a) ∈ A(I₁), which is `endo` for
J = I₁, and gives Sρ(a) = σ(a)S, the direction of T.

**⟨1⟩6 to ⟨1⟩8.** An arc K that misses the two end points lies in I₁ or misses I₁. In the second case K is bounded as a subset of J, `localised`
gives ρ(a) = a = σ(a), and S ∈ A(I₁) commutes with a by locality. `arc-generation.generated` asks for strong additivity and a finite F and
holds for every proper arc J; its index set is exactly G. The case that J contains or touches an end point of I₁ is covered.

**Cited Lean theorems.** I read `generated_off_finite` and the interface of `kaplansky-density.selfadjoint` against their use. Hypotheses
and forms match. `HasSpatialSplit` asks only for disjoint closures.
