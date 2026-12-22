import CftAnyons.Defs.CutCode
import CftAnyons.Results.Nets.CutCodeLifts
import CftAnyons.Results.Nets.CyclicVectorCodeExists
import CftAnyons.Results.Nets.MovingVacuum
import CftAnyons.Defs.LocalRigidity

/-! Statements of the modules of tranche N (briefs/l68.md), with `sorry`. Not library code. -/

open Set
open scoped InnerProduct InnerProductSpace
namespace CftAnyons
open scoped HilbertTensor
open HilbertTensorPow

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}

def CircleNet.IsNetIntertwiner {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (A : CircleNet H) (ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')) (S : K →L[ℂ] K') : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L ρ I a

/-! ### M1, M2 -/

theorem CircleNet.IsLocallyNormalFamily.exists_localised (hHD : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ))
    (I : ProperArc) (hI : I.IsBounded) :
    ∃ (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H), A.IsLocalisedIn ρ I ∧
      A.IsTransportable ρ ∧ ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, ∀ ξ,
        V (π J a ξ) = ρ a (V ξ) := sorry

theorem CircleNet.IsLocallyNormalFamily.netIntertwiner_of_line (hadd : A.IsStronglyAdditive)
    (hinner : A.IsInnerContinuous) {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    [CompleteSpace K'] {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')} (hρ : A.IsLocallyNormalFamily univ ρ)
    (hπ : A.IsLocallyNormalFamily univ π) (S : K →L[ℂ] K')
    (h : ∀ I : ProperArc, I.IsBounded → ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L ρ I a) :
    A.IsNetIntertwiner ρ π S := sorry

theorem CircleNet.IsPasted.exists_sector_isometry {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual)
    (hrigid : A.HasLocalRigidity) (hS : A.HasSpatialSplit)
    {U : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hU : LocalImplementers A circleDiffeoGroup U)
    (hn : 3 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π₀) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)) :
    ∃ J : K →ₗᵢ[ℂ] HilbertTensorPow H n, A.IsNetIntertwiner π π₀ J.toContinuousLinearMap := sorry

/-! ### Definitions -/

namespace MovingVacuumData
variable (D : MovingVacuumData A R)

/-- All gates up to stage `k`. -/
noncomputable def cutGates : ∀ k, (Fin (cutCount D.m k) → UnitAddCircle) →
    (HilbertTensorPow H D.m →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k))
  | 0, x =>
    (Unitary.linearIsometryEquiv
      ⟨HilbertTensorPow.map D.m (D.rotation.onCircle (x (0 : Fin D.m)) : H →L[ℂ] H),
        map_mem_unitary (D.rotation.onCircle (x (0 : Fin D.m))).2⟩).toLinearIsometry.comp
      (Unitary.linearIsometryEquiv
        (moveGates D.V fun i ↦ D.W 0 (x i - x (0 : Fin D.m)))).toLinearIsometry
  | k + 1, z =>
    (Unitary.linearIsometryEquiv (insertGates (fun i ↦ D.S (z (oddLabel i)))
        fun i ↦ D.W (k + 1) (z (oddLabel i)))).toLinearIsometry.comp
      ((fillSlots evenLabel A.vacuum A.vacuum_norm).comp
        ((Unitary.linearIsometryEquiv (moveGates (fun i ↦ D.W k (z (evenLabel i)))
          fun i ↦ D.W (k + 1) (z (evenLabel i)))).toLinearIsometry.comp
            (cutGates k (z ∘ evenLabel))))

end MovingVacuumData

/-- Data of a moving sector over the data of a moving vacuum. -/
structure MovingSectorData (D : MovingVacuumData A R)
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) where
  rot : UnitAddCircle → unitary (K →L[ℂ] K)
  rot_add : ∀ x y, rot (x + y) = rot x * rot y
  continuous_rot : ∀ ξ : K, Continuous fun x ↦ (rot x : K →L[ℂ] K) ξ
  covariant_rot : ∀ (u : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
    (rot u : K →L[ℂ] K) * π I a * star (rot u : K →L[ℂ] K) =
      π (mobiusRot (2 * Real.pi * u) • I) ((R u : H →L[ℂ] H) * a * star (R u : H →L[ℂ] H))
  J : K →ₗᵢ[ℂ] HilbertTensorPow H D.m
  isNetIntertwiner_J : ∃ π₀, A.IsPasted D.ξ D.r D.V π₀ ∧
    A.IsNetIntertwiner π π₀ J.toContinuousLinearMap

noncomputable def MovingVacuumData.vacuumSector (D : MovingVacuumData A R) :
    MovingSectorData D (fun _ a ↦ a) where
  rot := D.rotation.onCircle
  rot_add := D.rotation.onCircle_add
  continuous_rot := D.rotation.continuous_onCircle
  covariant_rot _ _ _ _ := rfl
  J := D.J
  isNetIntertwiner_J := D.isVacuumIntertwiner_J

namespace MovingSectorData
variable {D : MovingVacuumData A R} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
  (E : MovingSectorData D π) (k : ℕ)

noncomputable def movingSector (x : Fin (cutCount D.m k) → UnitAddCircle) :
    K →ₗᵢ[ℂ] HilbertTensorPow H (cutCount D.m k) :=
  (D.cutGates k x).comp (E.J.comp (Unitary.linearIsometryEquiv (E.rot (-x 0))).toLinearIsometry)

variable {𝒟 J : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
  {n g : ℕ} [NeZero n]

noncomputable def cutCode (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) : K →L[ℂ] 𝒟 :=
  ∑ x : Fin (cutCount D.m k) → ZMod n × Fin g,
    (((√(n * g) ^ cutCount D.m k)⁻¹ *
        cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) : ℝ) : ℂ) •
      (movingFibre D.rotation.onCircle b B x ∘L
        (E.movingSector k fun i ↦ gridPoint (x i)).toContinuousLinearMap)

/-! ### M3 -/

theorem movingSector_vacuumSector (x : Fin (cutCount D.m k) → UnitAddCircle) :
    D.vacuumSector.movingSector k x = D.movingVacuum k x := by
  induction k with
  | zero => rfl
  | succ k ih => 
    have := ih (x ∘ evenLabel)
    ext1 η
    have h := congrArg (fun T ↦ T η) this
    rw [D.movingVacuum_succ_apply, ← h]
    have e : x (evenLabel 0) = x 0 := congrArg x sorry
    show _ = (insertGates _ _).val (fillSlots evenLabel A.vacuum A.vacuum_norm ((moveGates _ _).val (D.cutGates k (x ∘ evenLabel) (D.J ((D.rotation.onCircle (-x (evenLabel 0))).val η)))))
    rw [e]
    rfl

theorem movingSector_covariant (u : ℝ) (η : K) (x : Fin (cutCount D.m k) → UnitAddCircle) :
    E.movingSector k (fun i ↦ x i + u) ((E.rot u : K →L[ℂ] K) η) =
      HilbertTensorPow.map _ (R u : H →L[ℂ] H) (E.movingSector k x η) := sorry

theorem continuous_movingSector (η : K) : Continuous fun x ↦ E.movingSector k x η := sorry

theorem isNetIntertwiner (hA : A.IsStronglyAdditive)
    {x : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) {y : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y i : UnitAddCircle) = x i) (hc : IsCircleCuts y fun _ ↦ cutRadius D.q k)
    {π₁} (h : A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (x i)) π₁) :
    A.IsNetIntertwiner π π₁ (E.movingSector k x).toContinuousLinearMap := sorry

theorem isNetIntertwiner_moveGates (hA : A.IsStronglyAdditive)
    {x x' : Fin (cutCount D.m k) → UnitAddCircle}
    (hx : cutLaw D.ξ (cutJitter D.q) k x ≠ 0) (hxx' : ∀ i, ‖x' i - x i‖ ≤ cutRadius D.q (k + 1))
    {y' : Fin (cutCount D.m k) → ℝ}
    (hy : ∀ i, (y' i : UnitAddCircle) = x' i) (hc : IsCircleCuts y' fun _ ↦ cutRadius D.q (k + 1))
    {π₁} (h : A.IsPasted y' (fun _ ↦ cutRadius D.q (k + 1)) (fun i ↦ D.W (k + 1) (x' i)) π₁) :
    A.IsNetIntertwiner π π₁ ((moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val ∘L
      (E.movingSector k x).toContinuousLinearMap) := sorry

/-! ### M4 -/

theorem _root_.CftAnyons.CircleNet.IsNetIntertwiner.norm_eq {K' : Type*} [NormedAddCommGroup K']
    [InnerProductSpace ℂ K'] [CompleteSpace K']
    {ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (ρ I a)) → ∃ c : ℂ, T = c • 1)
    (hρ : ∀ I, ∀ a ∈ A.algebras I, star (ρ I a) = ρ I (star a))
    (hπ : ∀ I, ∀ a ∈ A.algebras I, star (π I a) = π I (star a))
    {S : K →L[ℂ] K'} (hS : A.IsNetIntertwiner ρ π S) {η : K} (hη : ‖η‖ = 1) : ‖S‖ = ‖S η‖ := sorry

theorem exists_move_defect_le (hA : A.IsStronglyAdditive) (hπ : A.IsLocallyNormalFamily univ π)
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ h > 0, ∀ x x' : Fin (cutCount D.m k) → UnitAddCircle, (∀ i, ‖x' i - x i‖ ≤ h) → ∀ η,
      ‖(cutLaw D.ξ (cutJitter D.q) k x : ℂ) •
          (moveGates (fun i ↦ D.W k (x i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x η) -
        (cutLaw D.ξ (cutJitter D.q) k x' : ℂ) •
          (moveGates (fun i ↦ D.W k (x' i)) fun i ↦ D.W (k + 1) (x' i)).val
            (E.movingSector k x' η)‖ ≤ δ * ‖η‖ := sorry

/-! ### M5 -/

theorem adjoint_comp_cutCode (hg : 0 < g) (hL : 64 * D.q * 4 ^ k ∣ n * g) (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟) :
    (E.cutCode k b B)† ∘L E.cutCode k b B = 1 := sorry

theorem shift_comp_cutCode (b : HilbertBasis J ℂ H)
    (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
    {S : 𝒟 →L[ℂ] 𝒟} (hS : IsBinShift B S) :
    S ∘L E.cutCode k b B = E.cutCode k b B ∘L (E.rot ((1 / n : ℝ) : UnitAddCircle) : K →L[ℂ] K) :=
  sorry

theorem exists_refinement_error_le (hA : A.IsStronglyAdditive) (hπ : A.IsLocallyNormalFamily univ π)
    (hirr : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1)
    {δ : ℝ} (hδ : 0 < δ) : ∃ L₀ : ℕ, ∀ {n n' g g' M : ℕ} [NeZero n] [NeZero n'], n' = 2 * n →
      0 < g' → ∀ hg : 2 * g' = M * g, L₀ ≤ n * g → 64 * D.q * 4 ^ (k + 1) ∣ n' * g' →
      ∀ {J 𝒟 𝒟' : Type} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        [NormedAddCommGroup 𝒟'] [InnerProductSpace ℂ 𝒟'] [CompleteSpace 𝒟']
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟)
        (B' : HilbertBasis (ZMod n' → CutLetter (Fin (cutCount D.m (k + 1))) g' J) ℂ 𝒟')
        (V : 𝒟 →L[ℂ] 𝒟'), (∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
      cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 → IsCutRefinement (D.W k)
        (D.W (k + 1)) D.S A.vacuum A.vacuum_norm D.rotation.onCircle (cutJitter D.q (k + 1)) b hg
          B B' x V) →
          ‖V ∘L E.cutCode k b B - E.cutCode (k + 1) b B'‖ ≤ δ := sorry

end MovingSectorData

/-! ### M6 -/

theorem MovingVacuumData.exists_pasted_lifts (D : MovingVacuumData A R) (hA : A.IsStronglyAdditive)
    {I K : ProperArc} (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n), (cellArc n r j hr hrn).CompactlyInside K ∧
        ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
          (b : HilbertBasis J ℂ H)
          (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
        ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, ∀ a,
          IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a) ∧
          ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
          ∀ x : Fin (cutCount D.m k) → ZMod n × Fin g,
            cutLaw D.ξ (cutJitter D.q) k (fun i ↦ gridPoint (x i)) ≠ 0 →
            ∃ (y : Fin (cutCount D.m k) → ℝ) (π : ProperArc → (H →L[ℂ] H) →
                (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k))),
              (∀ i, (y i : UnitAddCircle) = gridPoint (x i)) ∧
              IsCircleCuts y (fun _ ↦ cutRadius D.q k) ∧
              A.IsPasted y (fun _ ↦ cutRadius D.q k) (fun i ↦ D.W k (gridPoint (x i))) π ∧
              Λ a ∘L movingFibre D.rotation.onCircle b B x =
                movingFibre D.rotation.onCircle b B x ∘L π I a := sorry

theorem MovingVacuumData.exists_common_lifts (D : MovingVacuumData A R) (hA : A.IsStronglyAdditive)
    {I K : ProperArc} (h : I.CompactlyInside K) :
    ∃ k₀ : ℕ, ∀ k ≥ k₀, ∀ {n : ℕ} [NeZero n], n = 8 * 2 ^ k →
      ∀ {g : ℕ} {J 𝒟 : Type*} [NormedAddCommGroup 𝒟] [InnerProductSpace ℂ 𝒟] [CompleteSpace 𝒟]
        (b : HilbertBasis J ℂ H)
        (B : HilbertBasis (ZMod n → CutLetter (Fin (cutCount D.m k)) g J) ℂ 𝒟),
      ∃ Λ : A.algebras I → 𝒟 →L[ℂ] 𝒟, (∀ a, 
        (∃ (j : ZMod n) (r : ℕ) (hr : 0 < r) (hrn : r < n),
          (cellArc n r j hr hrn).CompactlyInside K ∧
            IsBinSupportedOn B (cyclicArc n r j : Set (ZMod n)) (Λ a)) ∧
        ‖Λ a‖ ≤ ‖(a : H →L[ℂ] H)‖ ∧ (Λ a)† = Λ (star a) ∧
        Λ a ∘L D.cutCode k b B = D.cutCode k b B ∘L (a : H →L[ℂ] H)) ∧
        ∀ {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
          {π : ProperArc → (H →L[ℂ] H) → (L →L[ℂ] L)} (E : MovingSectorData D π) (a : A.algebras I),
          Λ a ∘L E.cutCode k b B = E.cutCode k b B ∘L π I (a : H →L[ℂ] H) := sorry

end CftAnyons
