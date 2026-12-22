import CftAnyons.Results.Nets.PastedRepresentation
import CftAnyons.Results.Nets.PastedRepresentation.Cuts
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.CircleDilations
import CftAnyons.Results.Nets.TwoCopyFamily
import CftAnyons.ForMathlib.StrongConvergenceSpan

/-! Draft for `refinement-gates` (L38 §4). Not library code. Every `sorry` is an open proof. -/

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

open Set

namespace CftAnyons
open scoped HilbertTensor
open HilbertTensorPow

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {n : ℕ}

/-! ## 1. Slots -/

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

/-- Localisation: gates on disjoint pairs of slots commute. -/
theorem commute_placePair_placePair {i j k l : Fin n} (h : i ≠ j) (h' : k ≠ l) (hik : i ≠ k)
    (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) (S T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    Commute (placePair i j h S) (placePair k l h' T) :=
  commute_placePair_of_place h'
    (fun a ↦ (commute_place_placePair h hik.symm hjk.symm a S).symm)
    (fun a ↦ (commute_place_placePair h hil.symm hjl.symm a S).symm) T

/-- A permutation of the slots moves placements. -/
theorem permUnitary_conj_place (σ : Equiv.Perm (Fin n)) (k : Fin n) (a : H →L[ℂ] H) :
    (permUnitary (E := H) σ).conjStarAlgEquiv (place k a) = place (σ k) a := by
  ext z
  rw [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
  have := congrArg (fun S : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n ↦
    S ((permUnitary (E := H) σ).symm z)) (permUnitary_place σ k a)
  simpa using this

/-- A permutation of the slots moves pair placements. -/
theorem permUnitary_placePair (σ : Equiv.Perm (Fin n)) {i j : Fin n} (h : i ≠ j)
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    (permUnitary (E := H) σ).conjStarAlgEquiv (placePair i j h T) =
      placePair (σ i) (σ j) (σ.injective.ne h) T := by
  have hp := permUnitary_conj_place (H := H) σ
  have := eq_placePair (σ i) (σ j) (σ.injective.ne h)
    (φ := (StarAlgHom.ofClass ((permUnitary (E := H) σ).conjStarAlgEquiv)).comp (placePair i j h))
    fun a b ↦ by
      change (permUnitary (E := H) σ).conjStarAlgEquiv (placePair i j h (HilbertTensor.map a b)) = _
      rw [placePair_map, _root_.map_mul, hp, hp]
  exact DFunLike.congr_fun this T

/-- Operators on `m` copies act on `n` copies along an injection `f` of the slots, trivially in the
other slots, and filling the other slots with a unit vector intertwines the two actions. -/
theorem exists_extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    ∃ ι : (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
        (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n),
      IsNormalOn univ ι ∧ (∀ j a, ι (place j a) = place (f j) a) ∧
      ∀ (ω : H), ‖ω‖ = 1 → ∃ F : HilbertTensorPow H m →ₗᵢ[ℂ] HilbertTensorPow H n,
        (∀ v, F (ptmul v) = ptmul (Function.extend f v fun _ ↦ ω)) ∧
        ∀ T, ι T ∘L F.toContinuousLinearMap = F.toContinuousLinearMap ∘L T :=
  sorry

/-- The action along an injection of the slots. -/
noncomputable def extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    (HilbertTensorPow H m →L[ℂ] HilbertTensorPow H m) →⋆ₐ[ℂ]
      (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) := (exists_extendSlots f).choose

theorem isNormalOn_extendSlots {m : ℕ} (f : Fin m ↪ Fin n) :
    IsNormalOn univ (extendSlots (H := H) f) := (exists_extendSlots f).choose_spec.1

theorem extendSlots_place {m : ℕ} (f : Fin m ↪ Fin n) (j : Fin m) (a : H →L[ℂ] H) :
    extendSlots f (place j a) = place (f j) a := (exists_extendSlots f).choose_spec.2.1 j a

/-- An operator on `n` copies, acting on `n + 1` copies and trivially in the slot `k`. -/
noncomputable def insertSlot (k : Fin (n + 1)) :
    (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) →⋆ₐ[ℂ]
      (HilbertTensorPow H (n + 1) →L[ℂ] HilbertTensorPow H (n + 1)) := extendSlots k.succAboveEmb

theorem insertSlot_place (k : Fin (n + 1)) (j : Fin n) (a : H →L[ℂ] H) :
    insertSlot k (place j a) = place (k.succAbove j) a := extendSlots_place _ j a

theorem isNormalOn_insertSlot (k : Fin (n + 1)) : IsNormalOn univ (insertSlot (H := H) k) :=
  isNormalOn_extendSlots _

theorem insertSlot_pad (k : Fin (n + 1)) (ω : H) (hω : ‖ω‖ = 1)
    (T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :
    insertSlot k T ∘L (pad ω hω k).toContinuousLinearMap =
      (pad ω hω k).toContinuousLinearMap ∘L T := by
  obtain ⟨F, hF, h⟩ := (exists_extendSlots (H := H) k.succAboveEmb).choose_spec.2.2 ω hω
  have : F.toContinuousLinearMap = (pad ω hω k).toContinuousLinearMap := ext_ptmul fun v ↦ by
    change F (ptmul v) = pad ω hω k (ptmul v)
    rw [hF, pad_ptmul]
    congr 1
    ext m
    rcases Fin.eq_self_or_eq_succAbove k m with rfl | ⟨j, rfl⟩
    · rw [Fin.insertNth_apply_same, Function.extend_apply']
      rintro ⟨j, hj⟩
      exact Fin.succAbove_ne _ _ hj
    · rw [Fin.insertNth_apply_succAbove]
      exact k.succAboveEmb.injective.extend_apply v _ j
  rw [← this]
  exact h T

theorem extendSlots_placePair {m : ℕ} (f : Fin m ↪ Fin n) {i j : Fin m} (h : i ≠ j)
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    extendSlots f (placePair i j h T) = placePair (f i) (f j) (f.injective.ne h) T :=
  congrArg (fun φ ↦ φ T) (eq_placePair (f i) (f j) (f.injective.ne h)
    (φ := (extendSlots f).comp (placePair i j h)) fun a b ↦ by
      change extendSlots f (placePair i j h (HilbertTensor.map a b)) = _
      rw [placePair_map, _root_.map_mul, extendSlots_place, extendSlots_place])

theorem insertSlot_placePair (k : Fin (n + 1)) {i j : Fin n} (h : i ≠ j)
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
    insertSlot k (placePair i j h T) =
      placePair (k.succAbove i) (k.succAbove j) (k.succAbove_right_injective.ne h) T :=
  congrArg (fun φ ↦ φ T) (eq_placePair (k.succAbove i) (k.succAbove j)
    (k.succAbove_right_injective.ne h) (φ := (insertSlot k).comp (placePair i j h)) fun a b ↦ by
      change insertSlot k (placePair i j h (HilbertTensor.map a b)) = _
      rw [placePair_map, _root_.map_mul, insertSlot_place, insertSlot_place])

end HilbertTensorPow

/-! ## 2. The gate between two transitions -/

/-- The gate `W' W*` that turns the transition `W` into the transition `W'`. -/
noncomputable def transitionGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
  Unitary.linearIsometryEquiv.symm (W.symm.trans W')

theorem transitionGate_apply (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (z : H ⊗̂ H) :
    (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) z = W' (W.symm z) := rfl

theorem transitionGate_self (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) : transitionGate W W = 1 := by
  apply Subtype.ext
  ext z
  simp [transitionGate_apply]

/-- Gates compose: the result depends on the last transition only. -/
theorem transitionGate_mul (W W' W'' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    transitionGate W' W'' * transitionGate W W' = transitionGate W W'' := by
  apply Subtype.ext
  ext z
  simp [transitionGate_apply]

/-- The gate conjugates one transition into the other, on all operators. -/
theorem transitionGate_mul_conj (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) (a : H →L[ℂ] H) :
    (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) * W.conjStarAlgEquiv a =
      W'.conjStarAlgEquiv a * (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) := by
  ext z
  simp [transitionGate_apply, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]

/-- The gates of a covariant family of transitions are covariant, with no choice of phases. -/
theorem transitionGate_covariant (u : unitary (H →L[ℂ] H)) {W W' Wu Wu' : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (h : ∀ ξ, Wu ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W ξ))
    (h' : ∀ ξ, Wu' ((u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (u : H →L[ℂ] H) (u : H →L[ℂ] H) (W' ξ)) :
    (transitionGate Wu Wu' : H ⊗̂ H →L[ℂ] H ⊗̂ H) * HilbertTensor.map (u : H →L[ℂ] H) u =
      HilbertTensor.map (u : H →L[ℂ] H) u * (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) := by
  ext z
  obtain ⟨ξ, rfl⟩ := W.surjective z
  change Wu' (Wu.symm (HilbertTensor.map _ _ (W ξ))) = HilbertTensor.map _ _ (W' (W.symm (W ξ)))
  rw [← h, Wu.symm_apply_apply, h', W.symm_apply_apply]

/-- Absorption of a fresh copy: the spatial split gives it, no type III algebra is needed. -/
theorem CircleNet.HasSpatialSplit.exists_absorb {A : CircleNet H} (hS : A.HasSpatialSplit)
    (I₁ I₂ : ProperArc)
    (hd : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ)))) :
    ∃ S : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ a ∈ A.algebras I₁, S.conjStarAlgEquiv a = HilbertTensor.map a 1 := by
  obtain ⟨S, h⟩ := hS I₁ I₂ hd
  exact ⟨S, fun a ha ↦ by simpa using h a ha 1 (one_mem _)⟩

/-- The absorption can be chosen covariant under the rotations, with one choice at `0`. -/
theorem CircleNet.HasSpatialSplit.exists_absorb_family {A : CircleNet H} (hS : A.HasSpatialSplit)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) :
    ∃ S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H),
      (∀ x, ∀ a ∈ A.algebras (.ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith) (by linarith)),
        (S x).conjStarAlgEquiv a = HilbertTensor.map a 1) ∧
      ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
        HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ) := by
  obtain ⟨S₀, h₀⟩ := hS.exists_absorb
    (.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num))
    (.ofTurnIoo (1 / 4) (1 / 2) (by norm_num) (by norm_num)) (by
      rw [ProperArc.closure_ofTurnIoo, ProperArc.closure_ofTurnIoo]
      refine disjoint_left.2 ?_
      rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, he⟩
      have := circleTurnPoint_injOn_Ico (0 - 1 / 8) ⟨by linarith [ht.1], by linarith [ht.2]⟩
        ⟨hs.1, by linarith [hs.2]⟩ he
      linarith [hs.2, ht.1])
  let RR (x : ℝ) : unitary (H ⊗̂ H →L[ℂ] H ⊗̂ H) :=
    ⟨HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H),
      HilbertTensor.map_mem_unitary (R x).2 (R x).2⟩
  let S (x : ℝ) : H ≃ₗᵢ[ℂ] H ⊗̂ H :=
    ((Unitary.linearIsometryEquiv (R x)).symm.trans S₀).trans (Unitary.linearIsometryEquiv (RR x))
  have hSR (x : ℝ) (ξ : H) : S x ((R x : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) (S₀ ξ) := by
    change (RR x).val (S₀ ((Unitary.linearIsometryEquiv (R x)).symm
      (Unitary.linearIsometryEquiv (R x) ξ))) = _
    rw [LinearIsometryEquiv.symm_apply_apply]
  have hsurj (x : ℝ) (ξ : H) : ∃ η, (R x : H →L[ℂ] H) η = ξ :=
    (Unitary.linearIsometryEquiv (R x)).surjective ξ
  refine ⟨S, fun x a ha ↦ ?_, fun u x ξ ↦ ?_⟩
  · have hc := hR.covariant x (.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num))
    have hI : mobiusRot (2 * Real.pi * x) •
        ProperArc.ofTurnIoo (0 - 1 / 8) (0 + 1 / 8) (by norm_num) (by norm_num) =
        .ofTurnIoo (x - 1 / 8) (x + 1 / 8) (by linarith) (by linarith) := by
      rw [ProperArc.mobiusRot_smul_ofTurnIoo]
      apply ProperArc.ext
      simp only [ProperArc.coe_ofTurnIoo]
      congr 2 <;> ring
    rw [hI] at hc
    obtain ⟨b, hb, rfl⟩ := hc.symm.subset ha
    ext z
    obtain ⟨ξ, rfl⟩ := (S x).surjective z
    obtain ⟨η, rfl⟩ := hsurj x ξ
    have h₁ := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η)) (h₀ b hb)
    have h₂ : star (R x : H →L[ℂ] H) ((R x : H →L[ℂ] H) η) = η :=
      congrArg (fun T : H →L[ℂ] H ↦ T η) (Unitary.star_mul_self_of_mem (R x).2)
    simp only [LinearIsometryEquiv.conjStarAlgEquiv_apply_apply,
      LinearIsometryEquiv.symm_apply_apply] at h₁ ⊢
    change S x ((R x : H →L[ℂ] H) (b (star (R x : H →L[ℂ] H) ((R x : H →L[ℂ] H) η)))) = _
    rw [h₂, hSR, hSR, h₁]
    have hRs : (R x : H →L[ℂ] H) * b * star (R x : H →L[ℂ] H) * (R x : H →L[ℂ] H) =
        (R x : H →L[ℂ] H) * b := by
      rw [mul_assoc, Unitary.star_mul_self_of_mem (R x).2, mul_one]
    have := congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η))
      (show HilbertTensor.map ((R x : H →L[ℂ] H) * b * star (R x : H →L[ℂ] H)) 1 *
          HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) =
        HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) * HilbertTensor.map b 1 from
        HilbertTensor.ext_tmul fun y y' ↦ by
          have := congrArg (fun T : H →L[ℂ] H ↦ T y) hRs
          simp only [mul_apply_eq_comp] at this
          simp [mul_apply_eq_comp, this])
    exact this.symm
  · obtain ⟨η, rfl⟩ := hsurj x ξ
    have hadd : (R u : H →L[ℂ] H) ((R x : H →L[ℂ] H) η) = (R (x + u) : H →L[ℂ] H) η := by
      rw [add_comm, hR.map_add]; rfl
    rw [hadd, hSR, hSR]
    refine congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T (S₀ η)) (HilbertTensor.ext_tmul
      (f := HilbertTensor.map (R (x + u) : H →L[ℂ] H) (R (x + u) : H →L[ℂ] H))
      (g := HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) ∘L
        HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H)) fun y y' ↦ ?_)
    rw [add_comm, hR.map_add]
    simp [mul_apply_eq_comp]

/-! ### Strong continuity in the cut -/

theorem continuous_apply_of_norm_le_one {X E F : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℂ E] [NormedAddCommGroup F] [NormedSpace ℂ F] {T : X → E →L[ℂ] F}
    (hT : ∀ x, ‖T x‖ ≤ 1) (hc : ∀ z, Continuous fun x ↦ T x z) {v : X → E} (hv : Continuous v) :
    Continuous fun x ↦ T x (v x) := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦ tendsto_iff_norm_sub_tendsto_zero.2 ?_
  have h₁ : Filter.Tendsto (fun x ↦ ‖v x - v x₀‖ + ‖T x (v x₀) - T x₀ (v x₀)‖) (nhds x₀)
      (nhds 0) := by
    have a := tendsto_iff_norm_sub_tendsto_zero.1 (hv.tendsto x₀)
    have b := tendsto_iff_norm_sub_tendsto_zero.1 ((hc (v x₀)).tendsto x₀)
    simpa using a.add b
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun x ↦ ?_) h₁
  calc ‖T x (v x) - T x₀ (v x₀)‖ = ‖T x (v x - v x₀) + (T x (v x₀) - T x₀ (v x₀))‖ := by
        rw [map_sub]; abel_nf
    _ ≤ ‖T x (v x - v x₀)‖ + ‖T x (v x₀) - T x₀ (v x₀)‖ := norm_add_le _ _
    _ ≤ _ := by
      gcongr
      exact ((T x).le_opNorm _).trans (mul_le_of_le_one_left (norm_nonneg _) (hT x))

section covariant
variable {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
  {S : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
  (hS : ∀ u x ξ, S (x + u) ((R u : H →L[ℂ] H) ξ) =
    HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S x ξ))
include hR

theorem norm_R_le (x : ℝ) : ‖(R x : H →L[ℂ] H)‖ ≤ 1 :=
  ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun ξ ↦ by
    rw [one_mul]; exact ((Unitary.linearIsometryEquiv (R x)).norm_map ξ).le

theorem norm_RR_le (x : ℝ) : ‖HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H)‖ ≤ 1 :=
  (HilbertTensor.norm_map_le _ _).trans (by
    simpa using mul_le_mul (norm_R_le hR x) (norm_R_le hR x) (norm_nonneg _) zero_le_one)

theorem R_mul (x : ℝ) (ξ : H) : (R x : H →L[ℂ] H) ((R (-x) : H →L[ℂ] H) ξ) = ξ := by
  have h : R x * R (-x) = 1 := by rw [← hR.map_add, add_neg_cancel, hR.map_zero]
  exact congrArg (fun T : unitary (H →L[ℂ] H) ↦ (T : H →L[ℂ] H) ξ) h

theorem continuous_RR (z : H ⊗̂ H) :
    Continuous fun x ↦ HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) z := by
  refine continuous_iff_continuousAt.2 fun x₀ ↦
    ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span HilbertTensor.dense_span_tmul
      zero_le_two (Filter.Eventually.of_forall fun x ↦ ?_) ?_ z
  · linarith [norm_sub_le (HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H))
      (HilbertTensor.map (R x₀ : H →L[ℂ] H) (R x₀ : H →L[ℂ] H)), norm_RR_le hR x, norm_RR_le hR x₀]
  · rintro _ ⟨a, b, rfl⟩
    simp only [HilbertTensor.map_tmul]
    exact (((HilbertTensor.tmul (E := H) (F := H)).continuous.comp (hR.continuous a)).clm_apply
      (hR.continuous b)).tendsto x₀

include hS

/-- A covariant family is given by its member at `0`. -/
theorem covariant_apply (x : ℝ) (ξ : H) : S x ξ =
    HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) (S 0 ((R (-x) : H →L[ℂ] H) ξ)) := by
  rw [← hS, zero_add, R_mul hR]

/-- A covariant family has period one. -/
theorem covariant_periodic (x : ℝ) : S (x + 1) = S x := by
  ext ξ
  have := hS 1 x ξ
  rw [hR.map_one] at this
  simpa using this

/-- A covariant family is strongly continuous. No measurable choice is involved. -/
theorem continuous_covariant (ξ : H) : Continuous fun x ↦ S x ξ := by
  simp only [covariant_apply hR hS _ ξ]
  exact continuous_apply_of_norm_le_one (norm_RR_le hR) (continuous_RR hR)
    ((S 0).continuous.comp ((hR.continuous ξ).comp continuous_neg))

/-- The inverses of a covariant family are strongly continuous. -/
theorem continuous_covariant_symm (z : H ⊗̂ H) : Continuous fun x ↦ (S x).symm z := by
  have h (x : ℝ) : (S x).symm z = (R x : H →L[ℂ] H) ((S 0).symm
      (HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) z)) := by
    rw [LinearIsometryEquiv.symm_apply_eq]
    have h₁ := hS x 0 ((S 0).symm
      (HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) z))
    rw [zero_add, LinearIsometryEquiv.apply_symm_apply] at h₁
    rw [h₁]
    have h₂ : HilbertTensor.map (R x : H →L[ℂ] H) (R x : H →L[ℂ] H) ∘L
        HilbertTensor.map (R (-x) : H →L[ℂ] H) (R (-x) : H →L[ℂ] H) = 1 :=
      HilbertTensor.ext_tmul fun a b ↦ by simp [R_mul hR]
    exact (congrArg (fun T : H ⊗̂ H →L[ℂ] H ⊗̂ H ↦ T z) h₂).symm
  simp only [h]
  exact continuous_apply_of_norm_le_one (norm_R_le hR) (fun ξ ↦ hR.continuous ξ)
    ((S 0).symm.continuous.comp ((continuous_RR hR z).comp continuous_neg))

/-- The gate from one covariant family to another is strongly continuous in both cuts. -/
theorem continuous_transitionGate {S' : ℝ → (H ≃ₗᵢ[ℂ] H ⊗̂ H)}
    (hS' : ∀ u x ξ, S' (x + u) ((R u : H →L[ℂ] H) ξ) =
      HilbertTensor.map (R u : H →L[ℂ] H) (R u : H →L[ℂ] H) (S' x ξ)) (z : H ⊗̂ H) :
    Continuous fun p : ℝ × ℝ ↦ (transitionGate (S p.1) (S' p.2)).val z :=
  continuous_apply_of_norm_le_one (T := fun p : ℝ × ℝ ↦
      ((S' p.2).toContinuousLinearEquiv : H →L[ℂ] H ⊗̂ H))
    (fun p ↦ (S' p.2).toLinearIsometry.norm_toContinuousLinearMap_le)
    (fun ξ ↦ (continuous_covariant hR hS' ξ).comp continuous_snd)
    ((continuous_covariant_symm hR hS z).comp continuous_fst)

end covariant

/-! ## 3. Gates in a power -/

section gate
variable {W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} {i j : Fin n} (h : i ≠ j)

theorem placeGate_star_mul : star (placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H)) *
    placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) = 1 := by
  rw [← map_star, ← _root_.map_mul, Unitary.coe_star_mul_self, _root_.map_one]

theorem placeGate_mul_star : placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H) *
    star (placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H)) = 1 := by
  rw [← map_star, ← _root_.map_mul, Unitary.mul_star_self_of_mem (transitionGate W W').2, _root_.map_one]

/-- The placed gate as a unitary. -/
noncomputable def placeGate (W W' : H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n) :=
  ⟨placePair i j h (transitionGate W W' : H ⊗̂ H →L[ℂ] H ⊗̂ H),
    placeGate_star_mul h, placeGate_mul_star h⟩

theorem conj_of_commute {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (G : unitary (K →L[ℂ] K)) {T T' : K →L[ℂ] K}
    (hc : (G : K →L[ℂ] K) * T = T' * G) : (G : K →L[ℂ] K) * T * star (G : K →L[ℂ] K) = T' := by
  rw [hc, mul_assoc, Unitary.mul_star_self_of_mem G.2, mul_one]

/-- The gate takes the first transition to the second, in a power. -/
theorem placeGate_mul (a : H →L[ℂ] H) :
    (placeGate h W W').val * placePair i j h (W.conjStarAlgEquiv a) =
      placePair i j h (W'.conjStarAlgEquiv a) * (placeGate h W W').val := by
  change placePair i j h _ * _ = _ * placePair i j h _
  rw [← _root_.map_mul, transitionGate_mul_conj, _root_.map_mul]

/-- What both transitions take to the first copy commutes with the gate in the first slot. -/
theorem commute_placeGate_left {e : H →L[ℂ] H} (h₁ : W.conjStarAlgEquiv e = HilbertTensor.map e 1)
    (h₂ : W'.conjStarAlgEquiv e = HilbertTensor.map e 1) :
    Commute (placeGate h W W').val (place i e) := by
  have := placeGate_mul (W := W) (W' := W') h e
  rw [h₁, h₂, placePair_map, _root_.map_one, mul_one] at this
  exact this

/-- What both transitions take to the second copy commutes with the gate in the second slot. -/
theorem commute_placeGate_right {e : H →L[ℂ] H} (h₁ : W.conjStarAlgEquiv e = HilbertTensor.map 1 e)
    (h₂ : W'.conjStarAlgEquiv e = HilbertTensor.map 1 e) :
    Commute (placeGate h W W').val (place j e) := by
  have := placeGate_mul (W := W) (W' := W') h e
  rw [h₁, h₂, placePair_map, _root_.map_one, one_mul] at this
  exact this

theorem commute_placeGate_other {k : Fin n} (hi : k ≠ i) (hj : k ≠ j) (e : H →L[ℂ] H) :
    Commute (placeGate h W W').val (place k e) :=
  (commute_place_placePair h hi hj e _).symm

end gate

/-! ## 4. Fine cuts -/

/-- Every enlarged cell, from the beginning of the middle at its left end to the end of the middle
at its right end, is at most `1 / 8` turns long. -/
def IsFineCuts [NeZero n] (x r : Fin n → ℝ) : Prop :=
  ∀ i, nextCut x i + r (i + 1) ≤ x i - r i + 1 / 8

namespace CircleNet
variable {A : CircleNet H}

/-- Arcs one turn apart are equal. -/
theorem image_shift (a b : ℝ) :
    circleTurnPoint '' Ioo (a + 1) (b + 1) = circleTurnPoint '' Ioo a b := by
  ext p
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t - 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_periodic.sub_eq t⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t + 1, ⟨by linarith [ht.1], by linarith [ht.2]⟩, circleTurnPoint_periodic t⟩

theorem sub_one_ne' [NeZero n] (hn : 2 ≤ n) (i : Fin n) : i - 1 ≠ i := fun he ↦ by
  have h₁ : (1 : Fin n) = 0 := by simpa using sub_eq_self.1 he
  have := congrArg Fin.val h₁
  rw [Fin.val_zero, Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega)] at this
  omega

theorem IsTwoCopyTransition.left_of_subset {x r : ℝ} {h₀ : 0 < r} {h₁ : r < 1 / 8}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x - 1 / 8) (x - r)) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map a 1 :=
  hW.left a (A.algebras.monotone hI ha)

theorem IsTwoCopyTransition.right_of_subset {x r : ℝ} {h₀ : 0 < r} {h₁ : r < 1 / 8}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW : A.IsTwoCopyTransition x r h₀ h₁ W) {I : ProperArc}
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x + r) (x + 1 / 8)) {a : H →L[ℂ] H}
    (ha : a ∈ A.algebras I) : W.conjStarAlgEquiv a = HilbertTensor.map 1 a :=
  hW.right a (A.algebras.monotone hI ha)

/-! ## 5. Insertion of a cut -/

section fin
theorem val_add_one' {m : ℕ} [NeZero m] (a : Fin m) :
    (a + 1).val = if a.val + 1 < m then a.val + 1 else 0 := by
  rw [Fin.val_add, Fin.coe_ofNat_eq_mod, Nat.add_mod_mod]
  split_ifs with h
  · exact Nat.mod_eq_of_lt h
  · rw [show a.val + 1 = m by omega, Nat.mod_self]

theorem val_succAbove (i j : Fin n) :
    (i.succ.succAbove j).val = if j.val ≤ i.val then j.val else j.val + 1 := by
  by_cases h : j.val ≤ i.val
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by change j.val < i.val + 1; omega), ite_eq_left h]
    rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by change i.val + 1 ≤ j.val; omega), ite_eq_right h]
    rfl

variable [NeZero n] (i : Fin n)

theorem succAbove_self : i.succ.succAbove i = i.castSucc := by
  apply Fin.ext; rw [val_succAbove]; simp

theorem castSucc_add_one : i.castSucc + 1 = i.succ := by
  apply Fin.ext; rw [val_add_one']; simp

theorem succAbove_self_add_one : i.succ.succAbove i + 1 = i.succ := by
  rw [succAbove_self, castSucc_add_one]

theorem succ_add_one : i.succ + 1 = i.succ.succAbove (i + 1) := by
  apply Fin.ext; rw [val_add_one', val_succAbove, val_add_one']
  simp only [Fin.val_succ]
  split_ifs <;> omega

theorem succAbove_add_one {j : Fin n} (h : j ≠ i) :
    i.succ.succAbove j + 1 = i.succ.succAbove (j + 1) := by
  have h' : j.val ≠ i.val := fun e ↦ h (Fin.ext e)
  apply Fin.ext; rw [val_add_one', val_succAbove, val_succAbove, val_add_one']
  split_ifs <;> omega

theorem nextCut_insert_succ (x : Fin n → ℝ) (t : ℝ) :
    nextCut (Fin.insertNth (α := fun _ ↦ ℝ) i.succ t x) i.succ = nextCut x i := by
  unfold nextCut
  rw [succ_add_one, Fin.insertNth_apply_succAbove,
    show (0 : Fin (n + 1)) = i.succ.succAbove 0 from Fin.ext (by rw [val_succAbove]; simp),
    Fin.insertNth_apply_succAbove]
  simp only [Fin.val_succ, Nat.add_lt_add_iff_right]

theorem nextCut_insert_self (x : Fin n → ℝ) (t : ℝ) :
    nextCut (Fin.insertNth (α := fun _ ↦ ℝ) i.succ t x) (i.succ.succAbove i) = t := by
  unfold nextCut
  rw [succAbove_self, castSucc_add_one, Fin.insertNth_apply_same, ite_eq_left]
  simp

theorem nextCut_insert_of_ne (x : Fin n → ℝ) (t : ℝ) {j : Fin n} (h : j ≠ i) :
    nextCut (Fin.insertNth (α := fun _ ↦ ℝ) i.succ t x) (i.succ.succAbove j) = nextCut x j := by
  have h' : j.val ≠ i.val := fun e ↦ h (Fin.ext e)
  unfold nextCut
  rw [succAbove_add_one i h, Fin.insertNth_apply_succAbove,
    show (0 : Fin (n + 1)) = i.succ.succAbove 0 from Fin.ext (by rw [val_succAbove]; simp),
    Fin.insertNth_apply_succAbove, val_succAbove]
  have hi := i.isLt
  split_ifs <;> first | rfl | omega
end fin

variable [NeZero n] {x r : Fin n → ℝ} {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}

/-- The refined cuts are circle cuts. -/
theorem _root_.CftAnyons.IsCircleCuts.insert (hx : IsCircleCuts x r) (i : Fin n) {t ρ : ℝ}
    (hρ : 0 < ρ) (hρ' : ρ < 1 / 8) (hl : x i + r i < t - ρ)
    (hr : t + ρ < nextCut x i - r (i + 1)) :
    IsCircleCuts (Fin.insertNth (α := fun _ ↦ ℝ) i.succ t x)
      (Fin.insertNth (α := fun _ ↦ ℝ) i.succ ρ r) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove i.succ m with rfl | ⟨j, rfl⟩
  · simpa using hρ
  · simpa using hx.pos j
  · simpa using hρ'
  · simpa using hx.small j
  · rw [nextCut_insert_succ, succ_add_one]
    simpa using hr
  · by_cases h : j = i
    · subst h
      rw [nextCut_insert_self, succAbove_self_add_one]
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      exact hl
    · rw [nextCut_insert_of_ne i x t h, succAbove_add_one i h]
      simpa using hx.gap j

/-- The refined cuts are fine. -/
theorem _root_.CftAnyons.IsFineCuts.insert (hx : IsCircleCuts x r) (hf : IsFineCuts x r)
    (i : Fin n) {t ρ : ℝ} (hρ : 0 < ρ) (hl : x i + r i < t - ρ)
    (hr : t + ρ < nextCut x i - r (i + 1)) :
    IsFineCuts (Fin.insertNth (α := fun _ ↦ ℝ) i.succ t x)
      (Fin.insertNth (α := fun _ ↦ ℝ) i.succ ρ r) := by
  have h₁ := hx.pos i
  have h₂ := hx.pos (i + 1)
  have h₃ := hf i
  intro m
  rcases Fin.eq_self_or_eq_succAbove i.succ m with rfl | ⟨j, rfl⟩
  · rw [nextCut_insert_succ, succ_add_one]
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
    linarith
  · by_cases h : j = i
    · subst h
      rw [nextCut_insert_self, succAbove_self_add_one]
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same]
      linarith
    · rw [nextCut_insert_of_ne i x t h, succAbove_add_one i h]
      simpa using hf j

theorem castSucc_ne_succ (i : Fin n) : i.castSucc ≠ i.succ := (Fin.castSucc_lt_succ).ne

theorem placePair_congr {i i' j j' : Fin n} (hi : i = i') (hj : j = j') (h : i ≠ j) (h' : i' ≠ j')
    (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) : placePair i j h T = placePair i' j' h' T := by
  subst hi hj; rfl

/-- **Insertion.** Let `t` be a new cut in cell `i` with its final radius `ρ`, let `Wt` be a
transition there, and let `S` put the enlarged old cell in the first of two copies. The gate
`Wt S*` on the old slot of the cell and the fresh slot after it, applied to the old
representation with an identity slot inserted, gives the pasted representation of the new cuts. No strong
additivity, implementers or duality. -/
theorem IsPasted.insert (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) {t ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 8)
    (hl : x i + r i < t - ρ) (hr : t + ρ < nextCut x i - r (i + 1))
    (hl' : t - 1 / 8 ≤ x i - r i) (hr' : nextCut x i + r (i + 1) ≤ t + 1 / 8)
    {Wt S : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hWt : A.IsTwoCopyTransition t ρ hρ hρ' Wt)
    (hS : ∀ I : ProperArc, (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)) →
        ∀ a ∈ A.algebras I, S.conjStarAlgEquiv a = HilbertTensor.map a 1) :
    A.IsPasted (Fin.insertNth (α := fun _ ↦ ℝ) i.succ t x)
      (Fin.insertNth (α := fun _ ↦ ℝ) i.succ ρ r)
      (Fin.insertNth (α := fun _ ↦ H ≃ₗᵢ[ℂ] H ⊗̂ H) i.succ Wt W)
      (fun I a ↦ (placeGate (castSucc_ne_succ i) S Wt).val *
        insertSlot i.succ (π I a) *
          star (placeGate (castSucc_ne_succ i) S Wt).val) := by
  have hri := hx.pos i
  have hrj := hx.pos (i + 1)
  let G := placeGate (n := n + 1) (castSucc_ne_succ i) S Wt
  -- The values of the gate on operators placed in the old slot.
  have g₁ {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place i.castSucc a =
        placePair _ _ (castSucc_ne_succ i) (Wt.conjStarAlgEquiv a) * G.val := by
    rw [← placeGate_mul, hS I hI a ha, placePair_map, _root_.map_one, mul_one]
  have gl {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (t - ρ)) {a} (ha : a ∈ A.algebras I) :
      G.val * place i.castSucc a = place i.castSucc a * G.val := by
    rw [g₁ (hI.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) ha,
      hWt.left_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_left hl'))) ha, placePair_map,
      _root_.map_one, mul_one]
  have gr {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (t + ρ) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place i.castSucc a = place i.succ a * G.val := by
    rw [g₁ (hI.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) ha,
      hWt.right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_right hr'))) ha, placePair_map,
      _root_.map_one, one_mul]
  have gc {j : Fin n} (hj : j ≠ i) (a : H →L[ℂ] H) :
      Commute G.val (place (i.succ.succAbove j) a) :=
    commute_placeGate_other _
      (fun e ↦ hj (Fin.succAbove_right_injective (e.trans (succAbove_self i).symm)))
      (Fin.succAbove_ne _ _) a
  refine ⟨(h.family.starAlgHom_comp (insertSlot i.succ) (isNormalOn_insertSlot _)).conj G,
    fun m I hI a ha ↦ conj_of_commute G ?_, fun m hm I hI a ha ↦ conj_of_commute G ?_⟩ <;>
    rcases Fin.eq_self_or_eq_succAbove i.succ m with rfl | ⟨j, rfl⟩
  · -- the new core to the right of `t`
    rw [nextCut_insert_succ, succ_add_one] at hI
    simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) a ha,
      insertSlot_place, succAbove_self]
    exact gr (hI.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) ha
  · by_cases hj : j = i
    · subst hj
      rw [nextCut_insert_self, succAbove_self_add_one] at hI
      simp only [Fin.insertNth_apply_succAbove, Fin.insertNth_apply_same] at hI
      rw [h.core j I (hI.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) a ha,
        insertSlot_place, succAbove_self]
      exact gl (hI.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) ha
    · rw [nextCut_insert_of_ne i x t hj, succAbove_add_one i hj] at hI
      simp only [Fin.insertNth_apply_succAbove] at hI
      rw [h.core j I hI a ha, insertSlot_place]
      exact gc hj a
  · -- the new middle
    simp only [Fin.insertNth_apply_same] at hI ⊢
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) a ha,
      insertSlot_place, succAbove_self,
      placePair_congr (eq_sub_of_add_eq (castSucc_add_one i)).symm rfl hm (castSucc_ne_succ i)]
    exact g₁ (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) ha
  · simp only [Fin.insertNth_apply_succAbove] at hI ⊢
    have hj₁ := sub_one_ne' hn j
    let M : ProperArc := .ofTurnIoo (x j - r j) (x j + r j) (by linarith [hx.pos j])
      (by linarith [hx.small j])
    have hY := (hW j).middle a (A.algebras.monotone (show I ≤ M from hI) ha)
    rw [h.middle j hj₁ I hI a ha, insertSlot_placePair]
    by_cases hj : j = i + 1
    · -- the old right middle moves to the fresh slot
      have hji : j - 1 = i := by rw [hj, add_sub_cancel_right]
      have hne : j ≠ i := fun e ↦ hj₁ (hji.trans e.symm)
      have hM : (M : Set (OnePoint ℝ)) ⊆
          circleTurnPoint '' Ioo (t + ρ) (nextCut x i + r (i + 1)) := by
        change circleTurnPoint '' Ioo (x j - r j) (x j + r j) ⊆ _
        rcases nextCut_eq_or x i with e | e <;> rw [e, ← hj] at hr ⊢
        · exact image_mono (Ioo_subset_Ioo_left hr.le)
        · rw [← image_shift]
          exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
      let σ := Equiv.swap i.castSucc i.succ
      let F : unitary (HilbertTensorPow H (n + 1) →L[ℂ] HilbertTensorPow H (n + 1)) :=
        Unitary.linearIsometryEquiv.symm (permUnitary σ)
      have hF {T T'} (hT : (permUnitary (E := H) σ).conjStarAlgEquiv T = T') :
          F.val * T = T' * F.val := by
        subst hT
        ext z
        simp [F, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
      let C := star F.val * G.val
      have hFF : F.val * star F.val = 1 := Unitary.mul_star_self_of_mem F.2
      have hFF' : star F.val * F.val = 1 := Unitary.star_mul_self_of_mem F.2
      -- `F* G` commutes with both legs, so with the tensor product.
      have hback {T T' : HilbertTensorPow H (n + 1) →L[ℂ] HilbertTensorPow H (n + 1)}
          (h₁ : F.val * T = T' * F.val) (h₂ : G.val * T = T' * G.val) : Commute C T := by
        change star F.val * G.val * T = T * (star F.val * G.val)
        have h₃ : star F.val * T' = T * star F.val := by
          calc star F.val * T' = star F.val * (T' * F.val) * star F.val := by
                rw [mul_assoc, mul_assoc, hFF, mul_one]
            _ = T * star F.val := by rw [← h₁, ← mul_assoc, hFF', one_mul]
        rw [mul_assoc, h₂, ← mul_assoc, h₃, mul_assoc]
      have hp (k : Fin (n + 1)) (e : H →L[ℂ] H) :
          (permUnitary (E := H) σ).conjStarAlgEquiv (place k e) = place (σ k) e :=
        permUnitary_conj_place σ k e
      have hs : i.succ.succAbove j ≠ i.castSucc := fun e ↦
        hne (Fin.succAbove_right_injective (e.trans (succAbove_self i).symm))
      have hσs : σ (i.succ.succAbove j) = i.succ.succAbove j :=
        Equiv.swap_apply_of_ne_of_ne hs (Fin.succAbove_ne _ _)
      have hσp : σ (i.succ.succAbove (j - 1)) = i.succ := by
        rw [hji, succAbove_self]; exact Equiv.swap_apply_left _ _
      have hC := commute_placePair (i.succ.succAbove (j - 1)) (i.succ.succAbove j)
        (Fin.succAbove_right_injective.ne hj₁) _ _ (C := C)
        (fun e he ↦ hback (hF (hp _ e)) (by
          rw [hσp, hji, succAbove_self]; exact gr (I := M) hM he))
        (fun e he ↦ hback (hF (hp _ e)) (by rw [hσs]; exact gc hne e)) _ hY
      have hFY := hF (permUnitary_placePair σ
        (i := i.succ.succAbove (j - 1)) (j := i.succ.succAbove j)
        (Fin.succAbove_right_injective.ne hj₁) ((W j).conjStarAlgEquiv a))
      rw [placePair_congr (sub_eq_of_eq_add (by
        rw [succ_add_one, hj])) rfl hm (by exact (Fin.succAbove_ne _ _).symm)]
      rw [placePair_congr hσp hσs _ (Fin.succAbove_ne _ _).symm] at hFY
      have hGC : G.val = F.val * C := by
        change _ = F.val * (star F.val * G.val)
        rw [← mul_assoc, hFF, one_mul]
      change G.val * _ = _ * G.val
      rw [hGC, mul_assoc, hC.eq, ← mul_assoc, hFY, mul_assoc]
    · have hji : j - 1 ≠ i := fun e ↦ hj (by rw [← e, sub_add_cancel])
      have hc := commute_placePair (i.succ.succAbove (j - 1)) (i.succ.succAbove j)
        (Fin.succAbove_right_injective.ne hj₁) _ _
        (C := G.val) (fun e _ ↦ gc hji e) (fun e he ↦ by
          by_cases hij : j = i
          · subst hij
            rw [succAbove_self]
            exact gl (I := M) (image_mono (Ioo_subset_Ioo_right (by linarith))) he
          · exact gc hij e) _ hY
      rw [placePair_congr (eq_sub_of_add_eq (by rw [succAbove_add_one i hji, sub_add_cancel])).symm
        rfl hm (Fin.succAbove_right_injective.ne hj₁)]
      exact hc

/-! ## 6. Change of the transition at one cut -/

/-- An arc in a turn interval that misses an inner point lies on one side of it. -/
theorem split_at {I : ProperArc} {a b c : ℝ} (hac : a < c) (hcb : c < b) (hb : b < a + 1)
    (hI : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a b) (hc : circleTurnPoint c ∉ I) :
    (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo a c ∨
      (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo c b := by
  have hout {d : ℝ} (hd : d = a ∨ d = b) : circleTurnPoint d ∉ I := fun hd' ↦ by
    obtain ⟨s, ⟨hs₁, hs₂⟩, he⟩ := hI hd'
    have := circleTurnPoint_injOn_Ico a ⟨hs₁.le, by linarith⟩
      (x₂ := d) (by rcases hd with rfl | rfl <;> constructor <;> linarith) he
    rcases hd with rfl | rfl <;> linarith
  obtain ⟨p, hpI⟩ := I.isConnected.nonempty
  obtain ⟨t, ⟨ht₁, ht₂⟩, rfl⟩ := hI hpI
  rcases lt_trichotomy t c with h | rfl | h
  · exact Or.inl (ProperArc.le_ofTurnIoo_of_mem hac (by linarith) (hout (Or.inl rfl)) hc
      ⟨ht₁, h⟩ hpI)
  · exact absurd hpI hc
  · exact Or.inr (ProperArc.le_ofTurnIoo_of_mem hcb (by linarith) hc (hout (Or.inr rfl))
      ⟨h, ht₂⟩ hpI)

/-- Fine cuts are at least three (in fact more than eight). -/
theorem _root_.CftAnyons.IsFineCuts.three_le (hx : IsCircleCuts x r) (hf : IsFineCuts x r) :
    3 ≤ n := by
  by_contra hlt
  have hn := NeZero.pos n
  rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
  · have h := hf 0
    have h₁ := hx.pos 0
    simp [nextCut] at h
    linarith
  · have h := hf 0
    have h' := hf 1
    have h₀ := hx.pos 0
    have h₁ := hx.pos 1
    simp [nextCut] at h h'
    linarith

/-- Moving the cut `i` changes the next cut of `i - 1` only. -/
theorem nextCut_update (x : Fin n → ℝ) (i j : Fin n) (x' : ℝ) :
    nextCut (Function.update x i x') j =
      if j + 1 = i then nextCut x j + (x' - x i) else nextCut x j := by
  have h0 (h : ¬j.val + 1 < n) : j + 1 = 0 := by
    apply Fin.ext
    rw [val_add_one', ite_eq_right h, Fin.val_zero]
  unfold nextCut
  split_ifs with h₁ h₂ h₂
  · subst h₂; simp
  · rw [Function.update_of_ne h₂]
  · rw [h0 h₁] at h₂; subst h₂; simp; ring
  · rw [h0 h₁] at h₂; rw [Function.update_of_ne h₂]

/-- **Change of transition.** Let `W'` be any transition whose middle lies in the middle of the
cut `i`. If the two neighbouring middles lie in the shoulders of both transitions, the gate `W' W*` turns
the pasted representation for the old data at `i` into the one for the new data. No
diffeomorphism, implementer, phase, duality or inner continuity enters. The inequalities exclude
`n = 2`: the two enlarged cells would then cover the circle and have total length at most `1 / 4`. -/
theorem IsPasted.change (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (i : Fin n) (hi : i - 1 ≠ i) {x' r' : ℝ} (h₀ : 0 < r')
    (h₁ : r' < 1 / 8) (hnl : x i - r i ≤ x' - r') (hnr : x' + r' ≤ x i + r i)
    (hl : nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : nextCut x (i - 1) + (x' - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : nextCut x i + r (i + 1) ≤ x i + 1 / 8) (hr' : nextCut x i + r (i + 1) ≤ x' + 1 / 8)
    {W' : H ≃ₗᵢ[ℂ] H ⊗̂ H} (hW' : A.IsTwoCopyTransition x' r' h₀ h₁ W') :
    A.IsPasted (Function.update x i x') (Function.update r i r') (Function.update W i W')
      (fun I a ↦ (placeGate hi (W i) W').val * π I a * star (placeGate hi (W i) W').val) := by
  have hn : 3 ≤ n := by
    by_contra hlt
    have hn := NeZero.pos n
    rcases (show n = 1 ∨ n = 2 by omega) with rfl | rfl
    · exact hi (Subsingleton.elim _ _)
    · have p₀ := hx.pos 0
      have p₁ := hx.pos 1
      fin_cases i
      · have e : (0 : Fin 2) - 1 = 1 := rfl
        simp [nextCut, e] at hl hr
        linarith
      · have e' : (1 : Fin 2) + 1 = 0 := rfl
        simp [nextCut, e'] at hl hr
        linarith
  have hri := hx.pos i
  have hrp := hx.pos (i - 1)
  have hrn := hx.pos (i + 1)
  have hsi := hx.small i
  have hgi := hx.gap i
  have hgp := hx.gap (i - 1)
  rw [sub_add_cancel] at hgp
  have hi' : i + 1 ≠ i := fun e ↦ hi (by rw [sub_eq_iff_eq_add]; exact e.symm)
  have hii : i + 1 ≠ i - 1 := fun e ↦ by
    have h₂ : (1 : Fin n) + 1 = 0 := by
      have : i + (1 + 1) = i := by rw [← add_assoc, e, sub_add_cancel]
      simpa using this
    have := congrArg Fin.val h₂
    rw [val_add_one', Fin.coe_ofNat_eq_mod, Nat.mod_eq_of_lt (by omega), ite_eq_left (by omega)]
      at this
    simp at this
  let G := placeGate (n := n) hi (W i) W'
  -- Turn intervals before the cut `i` are written from the cut `i - 1`.
  have shift {a b : ℝ} : ∃ q : ℝ, nextCut x (i - 1) = x i + q ∧
      circleTurnPoint '' Ioo (a + q) (b + q) = circleTurnPoint '' Ioo a b := by
    rcases nextCut_sub_one x i with e | e
    · exact ⟨0, by rw [e, add_zero], by simp⟩
    · exact ⟨1, e, image_shift a b⟩
  -- What lies in the enlarged cell before the cut and off the larger middle.
  have gl {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x (i - 1) - r (i - 1)) (nextCut x (i - 1) - r i)) {a}
      (ha : a ∈ A.algebras I) : Commute G.val (place (i - 1) a) := by
    obtain ⟨q, hq, hs⟩ := shift (a := x i - 1 / 8) (b := x i - r i)
    have hI' : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x i - 1 / 8) (x i - r i) := by
      rw [← hs]
      exact hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    obtain ⟨q', hq', hs'⟩ := shift (a := x' - 1 / 8) (b := x' - r')
    have hI'' : (I : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x' - 1 / 8) (x' - r') := by
      rw [← hs']
      exact hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))
    exact commute_placeGate_left hi ((hW i).left_of_subset hI' ha)
      (hW'.left_of_subset hI'' ha)
  have gr {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i + r i) (nextCut x i + r (i + 1))) {a}
      (ha : a ∈ A.algebras I) : Commute G.val (place i a) := by
    have hI' := hI.trans (image_mono (Ioo_subset_Ioo_right
      (show nextCut x i + r (i + 1) ≤ x i + 1 / 8 by linarith)))
    exact commute_placeGate_right hi ((hW i).right_of_subset hI' ha)
      (hW'.right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) hr'))) ha)
  have gc {j : Fin n} (hj : j ≠ i - 1) (hj' : j ≠ i) (a : H →L[ℂ] H) :
      Commute G.val (place j a) := commute_placeGate_other hi hj hj' a
  -- On the old middle the gate changes the transition.
  have gm {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (x i + r i)) {a} (ha : a ∈ A.algebras I) :
      G.val * π I a = placePair (i - 1) i hi (W'.conjStarAlgEquiv a) * G.val := by
    rw [h.middle i hi I hI a ha]
    exact placeGate_mul hi a
  have hfam := h.family.conj G
  refine ⟨hfam, fun j I hI a ha ↦ ?_, fun j hj I hI a ha ↦ ?_⟩
  · by_cases hji : j = i
    · -- the core after the cut
      subst hji
      rw [nextCut_update, ite_eq_right hi', Function.update_self, Function.update_self,
        Function.update_of_ne hi'] at hI
      refine hA.eqOn_of_finite I (F := {circleTurnPoint (x j + r j)}) (finite_singleton _)
        (hfam.rep I (mem_univ _)) ((isLocallyNormalRep_id A {I}).starAlgHom_comp (place j)
          (isNormalOn_place j)) (fun I' hI' hF b hb ↦ ?_) ha
      have hc : circleTurnPoint (x j + r j) ∉ I' := fun h ↦ disjoint_left.1 hF h rfl
      change G.val * π I b * star G.val = place j b
      rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' b hb]
      apply conj_of_commute G
      have hI'' : (I' : Set (OnePoint ℝ)) ⊆ _ := Subset.trans hI' hI
      have hside : (I' : Set (OnePoint ℝ)) ⊆ circleTurnPoint '' Ioo (x' + r') (x j + r j) ∨
          (I' : Set (OnePoint ℝ)) ⊆
            circleTurnPoint '' Ioo (x j + r j) (nextCut x j - r (j + 1)) := by
        rcases hnr.lt_or_eq with hlt | heq
        · exact split_at hlt hgi (by linarith) hI'' hc
        · exact Or.inr (heq ▸ hI'')
      rcases hside with hs | hs
      · rw [gm (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb,
          hW'.right_of_subset (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb,
          placePair_map, _root_.map_one, one_mul]
      · rw [h.core j I' hs b hb]
        exact gr (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb
    · rw [Function.update_of_ne hji, Function.update_of_ne hji, nextCut_update] at hI
      by_cases hjp : j = i - 1
      · -- the core before the cut
        subst hjp
        rw [sub_add_cancel, ite_eq_left rfl, Function.update_self] at hI
        refine hA.eqOn_of_finite I (F := {circleTurnPoint (nextCut x (i - 1) - r i)})
          (finite_singleton _) (hfam.rep I (mem_univ _))
          ((isLocallyNormalRep_id A {I}).starAlgHom_comp (place (i - 1))
            (isNormalOn_place (i - 1))) (fun I' hI' hF b hb ↦ ?_) ha
        have hc : circleTurnPoint (nextCut x (i - 1) - r i) ∉ I' := fun h ↦
          disjoint_left.1 hF h rfl
        change G.val * π I b * star G.val = place (i - 1) b
        rw [← h.family.compatible I' (mem_univ _) I (mem_univ _) hI' b hb]
        apply conj_of_commute G
        have hI'' : (I' : Set (OnePoint ℝ)) ⊆ _ := Subset.trans hI' hI
        have hside : (I' : Set (OnePoint ℝ)) ⊆
              circleTurnPoint '' Ioo (nextCut x (i - 1) - r i)
                (nextCut x (i - 1) + (x' - x i) - r') ∨
            (I' : Set (OnePoint ℝ)) ⊆
              circleTurnPoint '' Ioo (x (i - 1) + r (i - 1)) (nextCut x (i - 1) - r i) := by
          rcases hnl.lt_or_eq with hlt | heq
          · exact (split_at hgp (by linarith) (by linarith) hI'' hc).symm
          · exact Or.inr (hI''.trans (image_mono (Ioo_subset_Ioo_right (by linarith))))
        rcases hside with hs | hs
        · obtain ⟨q, hq, hq'⟩ := shift (a := x i - r i) (b := x' - r')
          rw [hq, show x i + q - r i = x i - r i + q by ring,
            show x i + q + (x' - x i) - r' = x' - r' + q by ring, hq'] at hs
          rw [gm (hs.trans (image_mono (Ioo_subset_Ioo_right (by linarith)))) hb,
            hW'.left_of_subset (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb,
            placePair_map, _root_.map_one, mul_one]
        · rw [h.core (i - 1) I' (by rw [sub_add_cancel]; exact hs) b hb]
          exact gl (hs.trans (image_mono (Ioo_subset_Ioo_left (by linarith)))) hb
      · -- the other cores
        rw [ite_eq_right (fun e ↦ hjp (eq_sub_of_add_eq e)),
          Function.update_of_ne (fun e ↦ hjp (eq_sub_of_add_eq e))] at hI
        change G.val * π I a * star G.val = _
        rw [h.core j I hI a ha]
        exact conj_of_commute G (gc hjp hji a)
  · change G.val * π I a * star G.val = _
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hI ⊢
      exact conj_of_commute G
        (gm (hI.trans (image_mono (Ioo_subset_Ioo (by linarith) (by linarith)))) ha)
    · simp only [Function.update_of_ne hji] at hI ⊢
      let M : ProperArc := .ofTurnIoo (x j - r j) (x j + r j) (by linarith [hx.pos j])
        (by linarith [hx.small j])
      rw [h.middle j hj I hI a ha]
      refine conj_of_commute G (commute_placePair (j - 1) j hj _ _ (fun e he ↦ ?_)
        (fun e he ↦ ?_) _ ((hW j).middle a (A.algebras.monotone (show I ≤ M from hI) ha)))
      · by_cases h₂ : j - 1 = i
        · -- the middle after the next cell
          have hj₂ : j = i + 1 := by rw [← h₂, sub_add_cancel]
          rw [h₂]
          refine gr (I := M) ?_ he
          change circleTurnPoint '' Ioo (x j - r j) (x j + r j) ⊆ _
          rcases nextCut_eq_or x i with e | e <;> rw [e, ← hj₂] at hgi ⊢
          · exact image_mono (Ioo_subset_Ioo_left hgi.le)
          · rw [← image_shift]
            exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
        · exact gc (fun e' ↦ hji (sub_left_injective e')) h₂ e
      · by_cases h₂ : j = i - 1
        · subst h₂
          exact gl (I := M) (image_mono (Ioo_subset_Ioo_right (by linarith))) he
        · exact gc h₂ hji e

/-- The distance from `x (j + 1)` to the next cut of `j` is `0` or `1` and does not depend on the cuts. -/
theorem nextCut_sub_eq (x X : Fin n → ℝ) (j : Fin n) :
    nextCut X j = nextCut x j + (X (j + 1) - x (j + 1)) := by
  unfold nextCut
  split_ifs with h
  · ring
  · have h0 : j + 1 = 0 := Fin.ext (by rw [val_add_one', ite_eq_right h, Fin.val_zero])
    rw [h0]; ring

theorem update_ite_mem {α : Type*} (l : List (Fin n)) (i : Fin n) (u v : Fin n → α) :
    Function.update (fun j ↦ if j ∈ l then u j else v j) i (u i) =
      fun j ↦ if j ∈ i :: l then u j else v j := by
  funext j
  by_cases hj : j = i
  · subst hj; simp
  · rw [Function.update_of_ne hj]; simp [hj]

/-- **Change of all transitions**, one after the other in the order of a list `l` (its last member
first). With all even labels first and then all odd ones the gates of one round act on disjoint
pairs of slots. Nothing is said about the commutation of neighbouring gates. -/
theorem IsPasted.changeList (hA : A.IsStronglyAdditive) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) (hi : ∀ i : Fin n, i - 1 ≠ i) {x' r' : Fin n → ℝ}
    (h₀ : ∀ i, 0 < r' i) (h₁ : ∀ i, r' i < 1 / 8) (hnl : ∀ i, x i - r i ≤ x' i - r' i)
    (hnr : ∀ i, x' i + r' i ≤ x i + r i)
    (hl : ∀ i, nextCut x (i - 1) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hl' : ∀ i, nextCut x (i - 1) + (x' i - x i) - 1 / 8 ≤ x (i - 1) - r (i - 1))
    (hr : ∀ i, nextCut x i + r (i + 1) ≤ x i + 1 / 8)
    (hr' : ∀ i, nextCut x i + r (i + 1) ≤ x' i + 1 / 8)
    {W' : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hW' : ∀ i, A.IsTwoCopyTransition (x' i) (r' i) (h₀ i) (h₁ i) (W' i)) (l : List (Fin n))
    (hnd : l.Nodup) :
    A.IsPasted (fun i ↦ if i ∈ l then x' i else x i) (fun i ↦ if i ∈ l then r' i else r i)
      (fun i ↦ if i ∈ l then W' i else W i)
      (fun I a ↦ (l.map fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val * π I a *
        star (l.map fun i ↦ placeGate (hi i) (W i) (W' i)).prod.val) := by
  induction l with
  | nil => simpa using h
  | cons i l ih =>
    rw [List.nodup_cons] at hnd
    have ih := ih hnd.2
    set X : Fin n → ℝ := fun i ↦ if i ∈ l then x' i else x i with hX
    set Q : Fin n → ℝ := fun i ↦ if i ∈ l then r' i else r i with hQ
    set Y : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H := fun i ↦ if i ∈ l then W' i else W i with hY
    have hXi : X i = x i := ite_eq_right hnd.1
    have hQi : Q i = r i := ite_eq_right hnd.1
    have hYi : Y i = W i := ite_eq_right hnd.1
    have hlo (j : Fin n) : x j - r j ≤ X j - Q j := by
      by_cases hj : j ∈ l <;> simp [hX, hQ, hj, hnl j]
    have hup (j : Fin n) : X j + Q j ≤ x j + r j := by
      by_cases hj : j ∈ l <;> simp [hX, hQ, hj, hnr j]
    have hXQ : IsCircleCuts X Q := by
      refine ⟨fun j ↦ ?_, fun j ↦ ?_, fun j ↦ ?_⟩
      · by_cases hj : j ∈ l <;> simp [hQ, hj, h₀ j, hx.pos j]
      · by_cases hj : j ∈ l
        · simpa [hQ, hj] using h₁ j
        · simpa [hQ, hj] using hx.small j
      · rw [nextCut_sub_eq x X]
        linarith [hx.gap j, hup j, hlo (j + 1)]
    have hXW (j : Fin n) : A.IsTwoCopyTransition (X j) (Q j) (hXQ.pos j) (hXQ.small j) (Y j) := by
      by_cases hj : j ∈ l
      · have e₁ : X j = x' j := ite_eq_left hj
        have e₂ : Q j = r' j := ite_eq_left hj
        have e₃ : Y j = W' j := ite_eq_left hj
        simpa only [e₁, e₂, e₃] using hW' j
      · have e₁ : X j = x j := ite_eq_right hj
        have e₂ : Q j = r j := ite_eq_right hj
        have e₃ : Y j = W j := ite_eq_right hj
        simpa only [e₁, e₂, e₃] using hW j
    have hN₁ := nextCut_sub_eq x X (i - 1)
    have hN₂ := nextCut_sub_eq x X i
    rw [sub_add_cancel] at hN₁
    have key := ih.change hA hXQ hXW i (hi i) (h₀ i) (h₁ i) (by rw [hXi, hQi]; exact hnl i)
      (by rw [hXi, hQi]; exact hnr i) (by linarith [hl i, hlo (i - 1)])
      (by linarith [hl' i, hlo (i - 1)]) (by linarith [hr i, hup (i + 1)])
      (by linarith [hr' i, hup (i + 1)]) (hW' i)
    rw [hX, hQ, hY, update_ite_mem, update_ite_mem, update_ite_mem] at key
    convert key using 3 with I a
    rw [List.map_cons, List.prod_cons]
    have hg : placeGate (hi i) (if i ∈ l then W' i else W i) (W' i) =
        placeGate (hi i) (W i) (W' i) := by rw [ite_eq_right hnd.1]
    rw [hg]
    simp only [Submonoid.coe_mul, star_mul, mul_assoc]

/-- Smaller radii keep the cuts and their fineness. -/
theorem _root_.CftAnyons.IsCircleCuts.update (hx : IsCircleCuts x r) (i : Fin n) {r' : ℝ}
    (h₀ : 0 < r') (hr : r' ≤ r i) : IsCircleCuts x (Function.update r i r') := by
  have hle (j : Fin n) : Function.update r i r' j ≤ r j := by
    by_cases h : j = i
    · subst h; simpa using hr
    · rw [Function.update_of_ne h]
  refine ⟨fun j ↦ ?_, fun j ↦ (hle j).trans_lt (hx.small j), fun j ↦ ?_⟩
  · by_cases h : j = i
    · subst h; simpa using h₀
    · rw [Function.update_of_ne h]; exact hx.pos j
  · linarith [hx.gap j, hle j, hle (j + 1)]

/-! ## 6a. Insertion of one cut in every cell at once -/

section all

/-- The new label of the old slot or cut `i`. -/
def evS : Fin n ↪ Fin (2 * n) := ⟨fun i ↦ ⟨2 * i.val, by omega⟩, fun i j h ↦ by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)⟩

/-- The label of the fresh slot and of the new cut in cell `i`. -/
def odS : Fin n ↪ Fin (2 * n) := ⟨fun i ↦ ⟨2 * i.val + 1, by omega⟩, fun i j h ↦ by
  have := congrArg Fin.val h
  exact Fin.ext (by simpa using this)⟩

/-- Old data at the even labels, new data at the odd labels. -/
def interleave {α : Type*} (u v : Fin n → α) (m : Fin (2 * n)) : α :=
  if m.val % 2 = 0 then u ⟨m.val / 2, by omega⟩ else v ⟨m.val / 2, by omega⟩

omit [NeZero n] in
theorem val_evS (i : Fin n) : (evS i).val = 2 * i.val := rfl
omit [NeZero n] in
theorem val_odS (i : Fin n) : (odS i).val = 2 * i.val + 1 := rfl

omit [NeZero n] in
theorem interleave_ev {α : Type*} (u v : Fin n → α) (i : Fin n) : interleave u v (evS i) = u i := by
  unfold interleave
  rw [ite_eq_left (by rw [val_evS]; omega)]
  exact congrArg u (Fin.ext (by change (evS i).val / 2 = i.val; rw [val_evS]; omega))

omit [NeZero n] in
theorem interleave_od {α : Type*} (u v : Fin n → α) (i : Fin n) : interleave u v (odS i) = v i := by
  unfold interleave
  rw [ite_eq_right (by rw [val_odS]; omega)]
  exact congrArg v (Fin.ext (by change (odS i).val / 2 = i.val; rw [val_odS]; omega))

omit [NeZero n] in
theorem ev_or_od (m : Fin (2 * n)) : (∃ i, m = evS i) ∨ ∃ i, m = odS i := by
  rcases Nat.mod_two_eq_zero_or_one m.val with h | h
  · exact Or.inl ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [val_evS]; dsimp only; omega)⟩
  · exact Or.inr ⟨⟨m.val / 2, by omega⟩, Fin.ext (by rw [val_odS]; dsimp only; omega)⟩

omit [NeZero n] in
theorem ev_ne_od (i j : Fin n) : evS i ≠ odS j := fun h ↦ by
  have := congrArg Fin.val h
  rw [val_evS, val_odS] at this
  omega

theorem ev_add_one (i : Fin n) : evS i + 1 = odS i := by
  apply Fin.ext
  rw [val_add_one', val_evS, val_odS, ite_eq_left (by omega)]

theorem od_add_one (i : Fin n) : odS i + 1 = evS (i + 1) := by
  apply Fin.ext
  rw [val_add_one', val_odS, val_evS, val_add_one']
  split_ifs <;> omega

theorem nextCut_ev (x y : Fin n → ℝ) (i : Fin n) : nextCut (interleave x y) (evS i) = y i := by
  unfold nextCut
  rw [ite_eq_left (by rw [val_evS]; omega), ev_add_one, interleave_od]

theorem nextCut_od (x y : Fin n → ℝ) (i : Fin n) :
    nextCut (interleave x y) (odS i) = nextCut x i := by
  unfold nextCut
  rw [od_add_one, interleave_ev, show (0 : Fin (2 * n)) = evS 0 from Fin.ext (by
    rw [val_evS, Fin.val_zero, Fin.val_zero]), interleave_ev, val_odS]
  split_ifs <;> first | rfl | omega

theorem _root_.CftAnyons.IsCircleCuts.interleave {y ρ : Fin n → ℝ} (hx : IsCircleCuts x r)
    (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8) (hl : ∀ i, x i + r i < y i - ρ i)
    (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1)) :
    IsCircleCuts (interleave x y) (interleave r ρ) := by
  refine ⟨fun m ↦ ?_, fun m ↦ ?_, fun m ↦ ?_⟩ <;> rcases ev_or_od m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [interleave_ev]; exact hx.pos i
  · rw [interleave_od]; exact hρ i
  · rw [interleave_ev]; exact hx.small i
  · rw [interleave_od]; exact hρ' i
  · rw [nextCut_ev, ev_add_one, interleave_ev, interleave_ev, interleave_od]; exact hl i
  · rw [nextCut_od, od_add_one, interleave_ev, interleave_od, interleave_od]; exact hr i

omit [NeZero n] in
/-- A product of operators acts through its factor `i` where the others commute. -/
theorem prod_mul_of_factor {ι G : Type*} [Monoid G] {l : List ι} (hl : l.Nodup) (g : ι → G)
    {i : ι} (hi : i ∈ l) {T T' : G} (h : g i * T = T' * g i)
    (hc : ∀ j, j ≠ i → Commute (g j) T ∧ Commute (g j) T') :
    (l.map g).prod * T = T' * (l.map g).prod := by
  have hrest (l : List ι) (hl : i ∉ l) (T : G) (hT : ∀ j, j ≠ i → Commute (g j) T) :
      Commute (l.map g).prod T := by
    refine Commute.list_prod_left _ _ fun b hb ↦ ?_
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hb
    exact hT j fun e ↦ hl (e ▸ hj)
  induction l with
  | nil => simp at hi
  | cons k l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.prod_cons]
    by_cases hk : k = i
    · subst hk
      rw [mul_assoc, (hrest l hl.1 T fun j hj ↦ (hc j hj).1).eq, ← mul_assoc, h, mul_assoc]
    · rw [mul_assoc, ih hl.2 ((List.mem_cons.1 hi).resolve_left (Ne.symm hk)), ← mul_assoc,
        (hc k hk).2.eq, mul_assoc]

/-- The product of the insertion gates of all cells. They act on disjoint pairs of slots. -/
noncomputable def insertGates (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) :
    unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
  ((List.finRange n).map fun i ↦ placeGate (ev_ne_od i i) (S i) (V i)).prod

omit [NeZero n] in
theorem insertGates_val (S V : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H) : (insertGates S V).val =
    ((List.finRange n).map fun i ↦ (placeGate (ev_ne_od i i) (S i) (V i)).val).prod := by
  rw [insertGates, Submonoid.coe_list_prod, List.map_map]
  rfl

/-- **Insertion in every cell at once.** One new cut `y i` in each cell `i`. The old slot `i` becomes
`2 i`, the fresh slot after it is `2 i + 1`. -/
theorem IsPasted.insertAll (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    {π : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (h : A.IsPasted x r W π) {y ρ : Fin n → ℝ} (hρ : ∀ i, 0 < ρ i) (hρ' : ∀ i, ρ i < 1 / 8)
    (hl : ∀ i, x i + r i < y i - ρ i) (hr : ∀ i, y i + ρ i < nextCut x i - r (i + 1))
    (hl' : ∀ i, y i - 1 / 8 ≤ x i - r i) (hr' : ∀ i, nextCut x i + r (i + 1) ≤ y i + 1 / 8)
    {V S : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (hV : ∀ i, A.IsTwoCopyTransition (y i) (ρ i) (hρ i) (hρ' i) (V i))
    (hS : ∀ i, ∀ I : ProperArc, (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1)) →
        ∀ a ∈ A.algebras I, (S i).conjStarAlgEquiv a = HilbertTensor.map a 1) :
    A.IsPasted (interleave x y) (interleave r ρ) (interleave W V)
      (fun I a ↦ (insertGates S V).val * extendSlots evS (π I a) * star (insertGates S V).val) := by
  let G := insertGates S V
  -- The product acts on what is placed in the slots of cell `i` through the gate of cell `i`.
  have factor (i : Fin n) {T T' : H ⊗̂ H →L[ℂ] H ⊗̂ H}
      (hT : (transitionGate (S i) (V i)).val * T = T' * (transitionGate (S i) (V i)).val) :
      G.val * placePair _ _ (ev_ne_od i i) T = placePair _ _ (ev_ne_od i i) T' * G.val := by
    rw [show G.val = _ from insertGates_val S V]
    have hc (j : Fin n) (hj : j ≠ i) (T : H ⊗̂ H →L[ℂ] H ⊗̂ H) :
        Commute (placeGate (ev_ne_od j j) (S j) (V j)).val (placePair _ _ (ev_ne_od i i) T) :=
      commute_placePair_placePair _ _ (evS.injective.ne hj) (ev_ne_od j i) (ev_ne_od i j).symm
        (odS.injective.ne hj) _ _
    refine prod_mul_of_factor (List.nodup_finRange n)
      (fun i ↦ (placeGate (ev_ne_od i i) (S i) (V i)).val) (List.mem_finRange i) ?_
      fun j hj ↦ ⟨hc j hj T, hc j hj T'⟩
    change placePair _ _ _ _ * _ = _ * placePair _ _ _ _
    rw [← _root_.map_mul, hT, _root_.map_mul]
  have hev (i : Fin n) (a : H →L[ℂ] H) :
      placePair _ _ (ev_ne_od i i) (HilbertTensor.map a 1) = place (evS i) a := by
    rw [placePair_map, _root_.map_one, mul_one]
  have hod (i : Fin n) (a : H →L[ℂ] H) :
      placePair _ _ (ev_ne_od i i) (HilbertTensor.map 1 a) = place (odS i) a := by
    rw [placePair_map, _root_.map_one, one_mul]
  have g₁ (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evS i) a =
        placePair _ _ (ev_ne_od i i) ((V i).conjStarAlgEquiv a) * G.val := by
    rw [← hev, ← hS i I hI a ha]
    exact factor i (transitionGate_mul_conj _ _ a)
  have gl (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (x i - r i) (y i - ρ i)) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evS i) a = place (evS i) a * G.val := by
    rw [g₁ i (hI.trans (image_mono (Ioo_subset_Ioo_right
        (by linarith [hr i, hρ i, hx.pos (i + 1)])))) ha,
      (hV i).left_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_left (hl' i)))) ha, hev]
  have gr (i : Fin n) {I : ProperArc} (hI : (I : Set (OnePoint ℝ)) ⊆
      circleTurnPoint '' Ioo (y i + ρ i) (nextCut x i + r (i + 1))) {a} (ha : a ∈ A.algebras I) :
      G.val * place (evS i) a = place (odS i) a * G.val := by
    rw [g₁ i (hI.trans (image_mono (Ioo_subset_Ioo_left
        (by linarith [hl i, hρ i, hx.pos i])))) ha,
      (hV i).right_of_subset (hI.trans (image_mono (Ioo_subset_Ioo_right (hr' i)))) ha, hod]
  refine ⟨(h.family.starAlgHom_comp (extendSlots evS) (isNormalOn_extendSlots _)).conj G,
    fun m I hI a ha ↦ conj_of_commute G ?_, fun m hm I hI a ha ↦ conj_of_commute G ?_⟩ <;>
    rcases ev_or_od m with ⟨i, rfl⟩ | ⟨i, rfl⟩
  · rw [nextCut_ev, ev_add_one, interleave_ev, interleave_ev, interleave_od] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_right
      (by linarith [hr i, hρ i])))) a ha, extendSlots_place]
    exact gl i (hI.trans (image_mono (Ioo_subset_Ioo_left (by linarith [hx.pos i])))) ha
  · rw [nextCut_od, od_add_one, interleave_ev, interleave_od, interleave_od] at hI
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo_left
      (by linarith [hl i, hρ i])))) a ha, extendSlots_place]
    exact gr i (hI.trans (image_mono (Ioo_subset_Ioo_right (by linarith [hx.pos (i + 1)])))) ha
  · -- an old middle: its left leg moves to the fresh slot of the cell before it
    simp only [interleave_ev] at hI ⊢
    have hj₁ := sub_one_ne' hn i
    let M : ProperArc := .ofTurnIoo (x i - r i) (x i + r i) (by linarith [hx.pos i])
      (by linarith [hx.small i])
    have hY := (hW i).middle a (A.algebras.monotone (show I ≤ M from hI) ha)
    rw [h.middle i hj₁ I hI a ha, extendSlots_placePair]
    have hM : (M : Set (OnePoint ℝ)) ⊆ circleTurnPoint ''
        Ioo (y (i - 1) + ρ (i - 1)) (nextCut x (i - 1) + r (i - 1 + 1)) := by
      have hr₁ := hr (i - 1)
      change circleTurnPoint '' Ioo (x i - r i) (x i + r i) ⊆ _
      rw [sub_add_cancel] at hr₁ ⊢
      rcases nextCut_sub_one x i with e | e <;> rw [e] at hr₁ ⊢
      · exact image_mono (Ioo_subset_Ioo_left hr₁.le)
      · rw [← image_shift]
        exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
    let σ := Equiv.swap (evS (i - 1)) (odS (i - 1))
    let F : unitary (HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)) :=
      Unitary.linearIsometryEquiv.symm (permUnitary σ)
    have hF {T T'} (hT : (permUnitary (E := H) σ).conjStarAlgEquiv T = T') :
        F.val * T = T' * F.val := by
      subst hT
      ext z
      simp [F, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply]
    let C := star F.val * G.val
    have hFF : F.val * star F.val = 1 := Unitary.mul_star_self_of_mem F.2
    have hFF' : star F.val * F.val = 1 := Unitary.star_mul_self_of_mem F.2
    have hback {T T' : HilbertTensorPow H (2 * n) →L[ℂ] HilbertTensorPow H (2 * n)}
        (h₁ : F.val * T = T' * F.val) (h₂ : G.val * T = T' * G.val) : Commute C T := by
      change star F.val * G.val * T = T * (star F.val * G.val)
      have h₃ : star F.val * T' = T * star F.val := by
        calc star F.val * T' = star F.val * (T' * F.val) * star F.val := by
              rw [mul_assoc, mul_assoc, hFF, mul_one]
          _ = T * star F.val := by rw [← h₁, ← mul_assoc, hFF', one_mul]
      rw [mul_assoc, h₂, ← mul_assoc, h₃, mul_assoc]
    have hσs : σ (evS i) = evS i :=
      Equiv.swap_apply_of_ne_of_ne (evS.injective.ne hj₁.symm) (ev_ne_od _ _)
    have hσp : σ (evS (i - 1)) = odS (i - 1) := Equiv.swap_apply_left _ _
    have hC := commute_placePair (evS (i - 1)) (evS i) (evS.injective.ne hj₁) _ _ (C := C)
      (fun e he ↦ hback (hF (permUnitary_conj_place σ _ e)) (by
        rw [hσp]; exact gr (i - 1) (I := M) hM he))
      (fun e he ↦ hback (hF (permUnitary_conj_place σ _ e)) (by
        rw [hσs]
        exact gl i (I := M) (image_mono (Ioo_subset_Ioo_right (hl i).le)) he)) _ hY
    have hFY := hF (permUnitary_placePair σ (evS.injective.ne hj₁) ((W i).conjStarAlgEquiv a))
    rw [placePair_congr (sub_eq_of_eq_add (by rw [od_add_one, sub_add_cancel])) rfl hm
      (ev_ne_od _ _).symm]
    rw [placePair_congr hσp hσs _ (ev_ne_od _ _).symm] at hFY
    have hGC : G.val = F.val * C := by
      change _ = F.val * (star F.val * G.val)
      rw [← mul_assoc, hFF, one_mul]
    change G.val * _ = _ * G.val
    rw [hGC, mul_assoc, hC.eq, ← mul_assoc, hFY, mul_assoc]
  · simp only [interleave_od] at hI ⊢
    rw [h.core i I (hI.trans (image_mono (Ioo_subset_Ioo (by linarith [hl i])
      (by linarith [hr i])))) a ha, extendSlots_place,
      placePair_congr (sub_eq_of_eq_add (ev_add_one i).symm) rfl hm (ev_ne_od i i)]
    exact g₁ i (hI.trans (image_mono (Ioo_subset_Ioo (by linarith [hl i, hρ i, hx.pos i])
      (by linarith [hr i, hρ i, hx.pos (i + 1)])))) ha

end all

/-! ## 7. Vacuum intertwiners -/

/-- A gate carries intertwiners to intertwiners. -/
theorem intertwiner_conj {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
    [CompleteSpace K] (G : unitary (K →L[ℂ] K)) {T : K →L[ℂ] K} {a : H →L[ℂ] H} {J : H →L[ℂ] K}
    (h : T ∘L J = J ∘L a) : (G.val * T * star G.val) ∘L (G.val ∘L J) = (G.val ∘L J) ∘L a := by
  have hG : star G.val * G.val = 1 := Unitary.star_mul_self_of_mem G.2
  ext ξ
  have h₁ := congrArg (fun S : K →L[ℂ] K ↦ S (J ξ)) hG
  have h₂ := congrArg (fun S : H →L[ℂ] K ↦ S ξ) h
  simp only [ContinuousLinearMap.comp_apply, mul_apply_eq_comp, one_apply_eq_self] at h₁ h₂ ⊢
  rw [h₁, h₂]

/-- Adjoining a unit vector carries intertwiners to intertwiners. -/
theorem intertwiner_pad (k : Fin (n + 1)) (ω : H) (hω : ‖ω‖ = 1)
    {T : HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n} {a : H →L[ℂ] H}
    {J : H →L[ℂ] HilbertTensorPow H n} (h : T ∘L J = J ∘L a) :
    insertSlot k T ∘L ((pad ω hω k).toContinuousLinearMap ∘L J) =
      ((pad ω hω k).toContinuousLinearMap ∘L J) ∘L a := by
  rw [← ContinuousLinearMap.comp_assoc, insertSlot_pad, ContinuousLinearMap.comp_assoc, h,
    ContinuousLinearMap.comp_assoc]

/-! ## 8. Gates at neighbouring cuts commute -/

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

/-! ## 9. The cut `1` becomes the cut `0` -/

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
