/- Draft statements for modules/cyclic-vector-code-exists/proposal.md. Elaboration test only:
every `sorry` here is an unproved claim. -/
import CftAnyons.Defs.PastedRepresentation
import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.TwoCopyTransition

namespace CftAnyons
open Set Function
open scoped HilbertTensor InnerProductSpace InnerProduct
open HilbertTensorPow ContinuousLinearMap

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `S` intertwines the vacuum representation with `π`. -/
def Intertwines (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (S : H →L[ℂ] K) : Prop :=
  ∀ I, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L a

/-- The gate `W' W*` on two copies. -/
noncomputable def cutGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) : H ⊗̂ H →L[ℂ] H ⊗̂ H :=
  (W.symm.trans W').toContinuousLinearEquiv

/-- Module `cut-change`. -/
theorem changeCut (A : CircleNet H) (hA : A.IsStronglyAdditive) {n : ℕ} [NeZero n] (hn : 3 ≤ n)
    {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H} (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (i : Fin n) (hi : i - 1 ≠ i) {x' r' : ℝ} (h₀ : 0 < r') (h₁ : r' < 1 / 8)
    {W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW' : A.IsTwoCopyTransition x' r' h₀ h₁ W')
    (hnest : |x' - x i| + r' ≤ r i)
    (hl : ∀ y ∈ ({x i, x'} : Set ℝ), nextCut (update x i y) (i - 1) - 1 / 8 ≤
      x (i - 1) - r (i - 1))
    (hr : ∀ y ∈ ({x i, x'} : Set ℝ), nextCut (update x i y) i + r (i + 1) ≤ y + 1 / 8)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) :
    A.IsPasted (update x i x') (update r i r') (update W i W') fun I a ↦
      placePair (i - 1) i hi (cutGate (W i) W') * π I a *
        star (placePair (i - 1) i hi (cutGate (W i) W')) := sorry

/-- Module `vacuum-intertwiner-norm`: strong estimates on the vacuum are norm estimates. -/
theorem norm_of_intertwines (A : CircleNet H) (hA : A.IsIrreducible)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hstar : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
    {S : H →L[ℂ] K} (hS : Intertwines A π S) : ‖S‖ = ‖S A.vacuum‖ := by
  have hc : S† ∘L S ∈ range fun z : ℂ ↦ z • (1 : H →L[ℂ] H) := by
    refine hA (Set.mem_centralizer_iff.mpr ?_)
    intro a ha
    obtain ⟨I, ha⟩ := mem_iUnion.mp ha
    have h1 := hS I a ha
    have h2 := congrArg adjoint (hS I (star a) (star_mem ha))
    rw [adjoint_comp, adjoint_comp, ← hstar I a ha, star_eq_adjoint, star_eq_adjoint,
      adjoint_adjoint, adjoint_adjoint] at h2
    change a ∘L (S† ∘L S) = (S† ∘L S) ∘L a
    calc a ∘L (S† ∘L S) = (a ∘L S†) ∘L S := rfl
      _ = S† ∘L (π I a ∘L S) := by rw [← h2]; rfl
      _ = (S† ∘L S) ∘L a := by rw [h1]; rfl
  obtain ⟨z, hz⟩ := hc
  have hz' (ξ : H) : ‖S ξ‖ ^ 2 = ‖z‖ * ‖ξ‖ ^ 2 := by
    have : ⟪ξ, (S† ∘L S) ξ⟫_ℂ = z * (‖ξ‖ : ℂ) ^ 2 := by
      rw [← hz]; simp [inner_smul_right, inner_self_eq_norm_sq_to_K]
    rw [ContinuousLinearMap.comp_apply, adjoint_inner_right, inner_self_eq_norm_sq_to_K] at this
    have := congrArg norm this
    simpa using this
  have hv : ‖S A.vacuum‖ ^ 2 = ‖z‖ := by simpa [A.vacuum_norm] using hz' A.vacuum
  refine le_antisymm (S.opNorm_le_bound (norm_nonneg _) fun ξ ↦ ?_) ?_
  · refine le_of_sq_le_sq ?_ (by positivity)
    rw [mul_pow, hv, hz']
  · simpa [A.vacuum_norm] using S.le_opNorm A.vacuum

/-- Module `grid-cut-law`: the hat is exactly normalised on every grid that divides its width. -/
theorem sum_hat (L q : ℕ) [NeZero L] (hq : 0 < q) (hqL : 2 * q ≤ L) (t : UnitAddCircle) :
    ∑ s : ZMod L, max 0 (1 - ‖ZMod.toAddCircle s + t‖ * L / q) = q := sorry

/-- One bin: for each label absent, or a grid position in the bin and a basis letter. -/
abbrev CutLetter (N g : ℕ) (I : Type) := Fin N → Option (Fin g × I)

example (N g : ℕ) (I : Type) [Countable I] : Countable (CutLetter N g I) := inferInstance

/-- The target; the interface of the code is unchanged. -/
theorem exists_code [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    (R : ℝ → unitary (H →L[ℂ] H)) (hR : A.IsRotationCovariant R) (hA : A.IsStronglyAdditive)
    (hirr : A.IsIrreducible)
    -- pasted representations exist for all cuts (exists_isPasted under its hypotheses)
    (hπ : ∀ (n : ℕ) [NeZero n] (x r : Fin n → ℝ) (W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H), 2 ≤ n →
      ∀ hx : IsCircleCuts x r,
      (∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i)) →
        ∃ π, A.IsPasted x r W π)
    -- transitions at the centre 0 for a sequence of radii (two-copy-family)
    (hW : ∀ r (h₀ : 0 < r) (h₁ : r ≤ 1 / 128), ∃ W,
      A.IsTwoCopyTransition 0 r h₀ (h₁.trans_lt (by norm_num)) W)
    -- the absorbing unitary of L38 §4
    (hT : ∃ T : H ⊗̂ H ≃ₗᵢ[ℂ] H, ∀ d ∈ A.algebras (.ofTurnIoo (-(1 / 8)) (1 / 8)
      (by norm_num) (by norm_num)), T.conjStarAlgEquiv (HilbertTensor.map d 1) = d)
    -- the reference vacuum copy
    {m : ℕ} [NeZero m] (hm : Even m) {x r : Fin m → ℝ} {W : Fin m → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hx : IsCircleCuts x r) (hgap : ∀ i, nextCut x i - x i < 1 / 16)
    (hWx : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m)}
    (hp : A.IsPasted x r W π) (S : H →ₗᵢ[ℂ] HilbertTensorPow H m)
    (hS : Intertwines A π S.toContinuousLinearMap) :
    Nonempty (CyclicVectorCode A R) := sorry

#print axioms norm_of_intertwines
end CftAnyons
