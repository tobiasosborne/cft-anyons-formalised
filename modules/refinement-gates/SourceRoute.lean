import CftAnyons.Defs.PastedRepresentation
import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.Defs.LocalImplementers
import CftAnyons.Defs.ShortArc

/-! Lemmas that only the route of L38 §4 would need: gates at neighbouring cuts that commute, and
renumbering of the cuts. Not proposed as modules. Not library code. Three `sorry`s, with paper
arguments in `proposal.md`, section 5. Insertion of a single cut (`IsPasted.insert`) is in this folder at
commit 1101601 only. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Set

namespace CftAnyons
open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ}

/-! ## Copies from `Draft.lean` -/

namespace HilbertTensorPow

/-- The algebra of all operators. -/
noncomputable def allOp (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] :
    VonNeumannAlgebra H where
  toStarSubalgebra := ⊤
  centralizer_centralizer' := univ_subset_iff.1 Set.subset_centralizer_centralizer

theorem mem_allOp (a : H →L[ℂ] H) : a ∈ allOp H := StarSubalgebra.mem_top

/-- What commutes with all operators in two slots commutes with every pair placement there. -/
theorem commute_placePair_of_place {i j : Fin n} (h : i ≠ j)
    {C : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} (hi : ∀ a, Commute C (place i a))
    (hj : ∀ a, Commute C (place j a)) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute C (placePair i j h T) :=
  commute_placePair i j h (allOp H) (allOp H) (fun a _ ↦ hi a) (fun a _ ↦ hj a) T
    (mem_vonNeumannTensor_of_forall_mem mem_allOp mem_allOp T)

/-- Localisation: a gate on the slots `i, j` commutes with everything in another slot. -/
theorem commute_place_placePair {i j k : Fin n} (h : i ≠ j) (hi : k ≠ i) (hj : k ≠ j)
    (a : H →L[ℂ] H) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : Commute (place k a) (placePair i j h T) :=
  commute_placePair_of_place h (fun b ↦ place_commute hi a b) (fun b ↦ place_commute hj a b) T

end HilbertTensorPow

/-- The gate `W' W*` that turns the transition `W` into the transition `W'`. -/
noncomputable def transitionGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  Unitary.linearIsometryEquiv.symm (W.symm.trans W')

theorem transitionGate_apply (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (z : H ⊗̂ H) :
    (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) z = W' (W.symm z) := rfl

namespace CircleNet
variable {A : CircleNet H} [NeZero n] {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}

/-! ## Gates at neighbouring cuts commute -/

section
open HilbertTensor InnerProductSpace
omit [NeZero n]

/-- What commutes with all `a ⊗ 1` is some `1 ⊗ c`. -/
theorem exists_eq_map_one_left {C : H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hC : ∀ a : H →L[ℂ] H, Commute C (HilbertTensor.map a 1)) :
    ∃ c : H →L[ℂ] H, C = HilbertTensor.map 1 c := by
  rcases subsingleton_or_nontrivial H with hs | hs
  · exact ⟨0, ext_tmul fun x y ↦ by rw [Subsingleton.elim x 0]; simp⟩
  obtain ⟨ξ, hξ⟩ := exists_norm_eq H zero_le_one
  refine ⟨(tmul ξ : H →L[ℂ] H ⊗̂ H).adjoint ∘L C ∘L tmul ξ, ext_tmul fun x y ↦
    HilbertTensor.ext_inner_left fun x' y' ↦ ?_⟩
  have h₁ : tmul x y = HilbertTensor.map (rankOne ℂ x ξ) 1 (tmul ξ y) := by
    simp [rankOne_apply, hξ]
  have h₂ : C (tmul x y) = HilbertTensor.map (rankOne ℂ x ξ) 1 (C (tmul ξ y)) := by
    rw [h₁]
    exact congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (tmul ξ y)) (hC (rankOne ℂ x ξ)).eq
  rw [h₂, ← ContinuousLinearMap.adjoint_inner_left, HilbertTensor.adjoint_map]
  simp only [map_tmul, adjoint_rankOne, rankOne_apply, inner_tmul, map_smul,
    smul_apply, inner_smul_left, inner_conj_symm, one_apply_eq_self]
  rw [ContinuousLinearMap.comp_apply, ContinuousLinearMap.adjoint_inner_right]
  simp [ContinuousLinearMap.one_def, ContinuousLinearMap.adjoint_id]

/-- `1 ⊗ c` and `1 ⊗ b` commute only if `c` and `b` do. -/
theorem commute_of_map_one_left {c b : H →L[ℂ] H}
    (h : Commute (HilbertTensor.map (1 : H →L[ℂ] H) c) (HilbertTensor.map 1 b)) :
    Commute c b := by
  ext y
  rcases eq_or_ne (c (b y) - b (c y)) 0 with h₀ | h₀
  · exact sub_eq_zero.1 h₀
  have := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (tmul (c (b y) - b (c y)) y)) h.eq
  simp only [mul_apply_eq_comp, map_tmul, one_apply_eq_self] at this
  rw [← sub_eq_zero, ← map_sub, ← norm_eq_zero, norm_tmul] at this
  simp [h₀] at this

end

omit [NeZero n] in
/-- Two gates that share a slot commute if their legs there are localised in complementary arcs. This
is where Haag duality enters. -/
theorem commute_gates_of_haag (hH : A.IsHaagDual) (L : ProperArc) {p q s : Fin n} (hpq : p ≠ q)
    (hqs : q ≠ s) (hps : p ≠ s) {V V' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
    (hV : ∀ a ∈ A.algebras L, Commute V (HilbertTensor.map 1 a))
    (hV' : ∀ a ∈ A.algebras L.compl, Commute V' (HilbertTensor.map a 1)) :
    Commute (placePair p q hpq V) (placePair q s hqs V') := by
  -- `V` lies in the tensor product of all operators and `A(L')`.
  have hmem : V ∈ vonNeumannTensor (allOp H) (A.algebras L.compl) := by
    refine mem_vonNeumannTensor_iff.2 fun C hC hC' ↦ ?_
    obtain ⟨c, rfl⟩ : ∃ c : H →L[ℂ] H, C = HilbertTensor.map 1 c := by
      exact exists_eq_map_one_left fun a ↦ (hC a (mem_allOp a)).symm
    refine (hV c ?_).symm
    rw [← (A.algebras L).commutant_commutant, ← hH L, VonNeumannAlgebra.mem_commutant_iff]
    exact fun b hb ↦ (commute_of_map_one_left (hC' b hb)).eq
  refine (commute_placePair p q hpq _ _ (C := placePair q s hqs V') (fun a _ ↦
    (commute_place_placePair hqs hpq hps a V').symm) (fun a ha ↦ ?_) V hmem).symm
  have := (hV' a ha).map (placePair q s hqs)
  rwa [placePair_map, _root_.map_one, mul_one] at this

/-- The gates of the family of `two-copy-family` are localised: the first leg in the arc from
`x - m` to `x + 1 / 8`, the second in the arc from `x - 1 / 8` to `x + m`, where `m` is the larger
radius. Strong additivity joins the shoulder and the far arc. -/
theorem transitionGate_local (hA : A.IsStronglyAdditive) (x : ℝ) {m r₁ r₂ : ℝ} (h₁ : 0 < r₁)
    (h₂ : 0 < r₂) (hm₁ : r₁ ≤ m) (hm₂ : r₂ ≤ m) (hm : m < 1 / 8) {W₁ W₂ : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW₁ : A.IsTwoCopyTransition x r₁ h₁ (hm₁.trans_lt hm) W₁)
    (hW₂ : A.IsTwoCopyTransition x r₂ h₂ (hm₂.trans_lt hm) W₂)
    (hfar : ∀ a ∈ A.algebras (.ofTurnIoo (x + 1 / 8) (x + 7 / 8) (by linarith) (by linarith)),
      Commute (transitionGate W₁ W₂).val (HilbertTensor.map a 1) ∧
      Commute (transitionGate W₁ W₂).val (HilbertTensor.map 1 a)) :
    (∀ a ∈ A.algebras (.ofTurnIoo (x + 1 / 8) (x + 1 - m) (by linarith) (by linarith)),
      Commute (transitionGate W₁ W₂).val (HilbertTensor.map a 1)) ∧
    ∀ a ∈ A.algebras (.ofTurnIoo (x + m) (x + 7 / 8) (by linarith) (by linarith)),
      Commute (transitionGate W₁ W₂).val (HilbertTensor.map 1 a) :=
  sorry

/-- The hypothesis `hfar` of `transitionGate_local` holds for the family: each member is, up to a phase,
one transition conjugated by implementers supported near the cut. -/
theorem transitionGate_far (hA : A.IsStronglyAdditive)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    {r₀ : ℝ} (h₀ : 0 < r₀) (h₁ : r₀ < 1 / 8) {W₀ W₁ W₂ : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW₀ : A.IsTwoCopyTransition 0 r₀ h₀ h₁ W₀) (g₁ g₂ : circleDiffeoGroup)
    (hg₁ : closure {p | g₁.val p ≠ p} ⊆ (ProperArc.ofTurnIoo (-(1 / 8)) (1 / 8) (by norm_num)
      (by norm_num) : Set (OnePoint ℝ)))
    (hg₂ : closure {p | g₂.val p ≠ p} ⊆ (ProperArc.ofTurnIoo (-(1 / 8)) (1 / 8) (by norm_num)
      (by norm_num) : Set (OnePoint ℝ)))
    (h₁ : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ξ, W₁ ((U g₁ : H →L[ℂ] H) ξ) =
      z • HilbertTensor.map (U g₁ : H →L[ℂ] H) (U g₁ : H →L[ℂ] H) (W₀ ξ))
    (h₂ : ∃ z : ℂ, ‖z‖ = 1 ∧ ∀ ξ, W₂ ((U g₂ : H →L[ℂ] H) ξ) =
      z • HilbertTensor.map (U g₂ : H →L[ℂ] H) (U g₂ : H →L[ℂ] H) (W₀ ξ)) :
    ∀ a ∈ A.algebras (.ofTurnIoo (1 / 8) (7 / 8) (by norm_num) (by norm_num)),
      Commute (transitionGate W₁ W₂).val (HilbertTensor.map a 1) ∧
      Commute (transitionGate W₁ W₂).val (HilbertTensor.map 1 a) :=
  sorry

/-! ## The cut `1` becomes the cut `0` -/

/-- Renumbering of the cuts permutes the slots cyclically. -/
theorem IsPasted.renumber (hn : 2 ≤ n)
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) :
    A.IsPasted (nextCut x) (fun i ↦ r (i + 1)) (fun i ↦ W (i + 1))
      (fun I a ↦ (permUnitary (E := H) (Equiv.addRight (1 : Fin n)).symm).conjStarAlgEquiv
        (π I a)) :=
  sorry

end CircleNet
end CftAnyons
