import CftAnyons.Defs.CutCode
import CftAnyons.Results.Nets.CutCodeLifts
import CftAnyons.Results.Nets.CyclicVectorCodeExists
import CftAnyons.Results.Nets.MovingVacuum
import CftAnyons.Defs.LocalRigidity

import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Results.Nets.FiniteSpinTowerExists
import CftAnyons.Defs.CircleDiffeo
import CftAnyons.Results.Nets.MovingVacuumDataExists

import CftAnyons.Defs.ShortArc
import CftAnyons.Defs.BinWords
import CftAnyons.Defs.CellArcCompact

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


open scoped Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

noncomputable section
structure CircleNet.IsCovariantSector (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H))
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (U : ℝ → unitary (K →L[ℂ] K))
    (X : K →L[ℂ] K) (spin : ℝ) : Prop where
  nontrivial : Nontrivial K
  /-- A compatible family of normal representations, one for every proper arc. -/
  family : A.IsLocallyNormalFamily univ π
  /-- The DHR criterion: on every proper arc the representation is the vacuum up to a unitary. -/
  localisable : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)
  /-- Operators that commute with all represented observables are scalars. -/
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1
  map_add : ∀ x y, U (x + y) = U x * U y
  continuous : ∀ ξ : K, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ
  /-- The full turn is a scalar. -/
  turn : (U 1 : K →L[ℂ] K) = Complex.exp (2 * Real.pi * spin * Complex.I) • 1
  /-- `U` implements the rotations of the net. -/
  covariant : ∀ (x : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
    (U x : K →L[ℂ] K) * π I a * star (U x : K →L[ℂ] K) =
      π (mobiusRot (2 * Real.pi * x) • I) ((R x : H →L[ℂ] H) * a * star (R x : H →L[ℂ] H))
  nonneg : 0 ≤ X
  le_one : X ≤ 1
  injective : Function.Injective X
  extendedTraceNorm_rpow_ne_top : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤
  rotation_comp : ∀ x, (U x : K →L[ℂ] K) ∘L X = X ∘L (U x : K →L[ℂ] K)

structure SectorVectorCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (C : CyclicVectorCode A R) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (spin : ℝ) where
  /-- The encoding of the representation space into the stage word space. -/
  code : ∀ k, K →L[ℂ] C.𝒟 k
  adjoint_comp_code : ∀ k, (code k)† ∘L code k = 1
  shift_comp_code : ∀ k, C.shift k ∘L code k =
    Complex.exp (-(2 * Real.pi * (spin / C.n k)) * Complex.I) •
      (code k ∘L (U (1 / C.n k) : K →L[ℂ] K))
  summable : Summable fun k ↦ ‖(C.circuit k).op ∘L code k - code (k + 1)‖
  tendsto_lift : ∀ I J h (a : A.algebras I),
    Tendsto (fun k ↦ ‖C.lift I J h a k ∘L code k - code k ∘L π I (a : H →L[ℂ] H)‖) atTop (𝓝 0)

structure SectorSpins {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (F : FiniteSpinTower A R X₀) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K) (spin : ℝ) where
  /-- The energy bands of the representation. -/
  P : ℕ → K →L[ℂ] K
  isStarProjection : ∀ k, IsStarProjection (P k)
  P_succ_comp : ∀ k, P (k + 1) ∘L P k = P k
  tendsto_P : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ)
  /-- The encodings, with initial projection `P`. -/
  T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)
  adjoint_comp_T : ∀ k, (T k)† ∘L T k = P k
  shift_comp_T : ∀ k, F.shift k ∘L T k =
    Complex.exp (-(2 * Real.pi * (spin / F.n k)) * Complex.I) •
      (T k ∘L (U (1 / F.n k) : K →L[ℂ] K))
  /-- The energy on the spins. -/
  E : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] SpinWords (F.n k) (F.d k)
  E_nonneg : ∀ k, 0 ≤ E k
  E_le : ∀ k, E k ≤ (F.c k : ℂ) • 1
  shift_comp_E : ∀ k, F.shift k ∘L E k = E k ∘L F.shift k
  exp_neg_E : ∀ k (t : ℝ), 0 ≤ t → exp (-(t : ℂ) • E k) =
    T k ∘L (X ^ t) ∘L (T k)† + (Real.exp (-(t * F.c k)) : ℂ) • (1 - T k ∘L (T k)†)
  exp_E_comp_T : ∀ k (t : ℝ), exp (((t : ℂ) * Complex.I) • E k) ∘L T k = T k ∘L stripUnitary X t
  summable : Summable fun k ↦ ‖(F.circuit k).op ∘L T k - T (k + 1) ∘L P k‖
  tendsto_lift : ∀ I J h (a : A.algebras I) ξ,
    Tendsto (fun k ↦ ‖F.lift I J h a k (T k ξ) - T k (π I (a : H →L[ℂ] H) ξ)‖) atTop (𝓝 0)

/-- `W : H → K` is a limit of exterior operators between two codes: there are contractions `O k` on
the word spaces, for large `k` supported on the bins of an arc compactly inside the complement of
`I`, whose matrix elements between the two codes converge to those of `W`. -/
def IsExteriorLimit {n : ℕ → ℕ} [∀ k, NeZero (n k)] {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T₀ : ∀ k, H →L[ℂ] E k)
    (T : ∀ k, K →L[ℂ] E k) (I : ProperArc) (W : H →L[ℂ] K) : Prop :=
  ∃ O : ∀ k, E k →L[ℂ] E k, (∀ k, ‖O k‖ ≤ 1) ∧
    (∀ᶠ k in atTop, ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r) (hrn : r < n k),
      (cellArc (n k) r j hr hrn).CompactlyInside I.compl ∧
        IsBinSupportedOn (b k) (cyclicArc (n k) r j : Set (ZMod (n k))) (O k)) ∧
    ∀ ξ η, Tendsto (fun k ↦ ⟪T k η, O k (T₀ k ξ)⟫_ℂ) atTop (𝓝 ⟪η, W ξ⟫_ℂ)

/-- The code `T` of the representation `π` is compared with the code `T₀` of the vacuum
representation from the exterior of every arc shorter than `ℓ`: the ranges of the limits of exterior
operators that intertwine the algebra of the arc span a dense subspace. -/
def CircleNet.HasExteriorComparison (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    {n : ℕ → ℕ} [∀ k, NeZero (n k)] {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T₀ : ∀ k, H →L[ℂ] E k)
    (T : ∀ k, K →L[ℂ] E k) (ℓ : ℝ) : Prop :=
  ∀ I : ProperArc, I.IsShorterThan ℓ →
    Dense (Submodule.span ℂ {ζ : K | ∃ (W : H →L[ℂ] K) (ξ : H), IsExteriorLimit b T₀ T I W ∧
      (∀ a ∈ A.algebras I, π I a ∘L W = W ∘L a) ∧ W ξ = ζ} : Set K)

/-- The form in which the tranche of the net delivers it: one tower for the whole list, with the
comparison for that tower. -/
def FiniteSpinTower.HasExteriorComparison {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (F : FiniteSpinTower A R X) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)) (ℓ : ℝ) : Prop :=
  A.HasExteriorComparison π (fun k ↦ spinWordBasis (F.n k) (F.d k)) F.T T ℓ

/-! ### M7a: the sector in one cell -/

theorem CircleNet.IsPasted.exists_cell_sector_isometry {n : ℕ} [NeZero n] {x r : Fin n → ℝ}
    {W : Fin n → H ≃ₗᵢ[ℂ] H ⊗̂ H}
    {π₀ : ProperArc → (H →L[ℂ] H) → (HilbertTensorPow H n →L[ℂ] HilbertTensorPow H n)}
    (hadd : A.IsStronglyAdditive) (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual)
    (hn : 2 ≤ n) (hx : IsCircleCuts x r)
    (hW : ∀ i, A.IsTwoCopyTransition (x i) (r i) (hx.pos i) (hx.small i) (W i))
    (h : A.IsPasted x r W π₀) (i : Fin n)
    (hi : OnePoint.infty ∉ circleTurnPoint '' Icc (x i - r i) (nextCut x i + r (i + 1)))
    {S : H →L[ℂ] HilbertTensorPow H n} (hS : A.IsVacuumIntertwiner π₀ S)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalFamily univ π)
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)) :
    ∃ (u : unitary (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H),
      (∀ I : ProperArc, (∀ t, x i + r i < t → t < nextCut x i - r (i + 1) → circleTurnPoint t ∉ I) →
        ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ)) ∧
      A.IsNetIntertwiner π π₀ (HilbertTensorPow.place i (u : H →L[ℂ] H) ∘L S ∘L
        (V.toContinuousLinearEquiv : K →L[ℂ] H)) := sorry

/-! ### M7 -/

theorem CircleNet.IsCovariantSector.exists_movingSectorData (hadd : A.IsStronglyAdditive)
    (hinner : A.IsInnerContinuous) (hHD : A.IsHaagDual) (D : MovingVacuumData A R)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {spin : ℝ} (h : A.IsCovariantSector R π U X spin) :
    ∃ (E : MovingSectorData D π) (u : unitary (H →L[ℂ] H)) (V : K ≃ₗᵢ[ℂ] H),
      (∀ t : ℝ, (U t : K →L[ℂ] K) =
        Complex.exp (2 * Real.pi * (spin * t) * Complex.I) • (E.rot t : K →L[ℂ] K)) ∧
      (∀ ξ, E.J ξ = HilbertTensorPow.place 0 (u : H →L[ℂ] H) (D.J (V ξ))) ∧
      ∀ I : ProperArc, (∀ t, 0 < t → t < nextCut D.ξ 0 → circleTurnPoint t ∉ I) →
        ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ) := sorry

/-! ### M10: a charge in slot `0` after all gates -/

theorem MovingVacuumData.exists_charge_gates (D : MovingVacuumData A R)
    (u : unitary (H →L[ℂ] H)) (k : ℕ) :
    ∃ P : (Fin (cutCount D.m k) → UnitAddCircle) →
        unitary (HilbertTensorPow H (cutCount D.m k) →L[ℂ] HilbertTensorPow H (cutCount D.m k)),
      (∀ x ζ, (P x).val (D.cutGates k x ζ) =
        D.cutGates k x (HilbertTensorPow.place 0 (u : H →L[ℂ] H) ζ)) ∧
      (∀ x (l : Fin (cutCount D.m k)), 6 * 2 ^ k ≤ l.val → l.val + 6 * 2 ^ k < cutCount D.m k →
        ∀ v : H →L[ℂ] H, Commute (P x).val (HilbertTensorPow.place l v)) ∧
      ∀ x x', (∀ l : Fin (cutCount D.m k),
        l.val < 6 * 2 ^ k ∨ cutCount D.m k ≤ l.val + 6 * 2 ^ k → x l = x' l) → P x = P x' := sorry

/-! ### M11: the exterior comparison of the explicit codes -/

theorem MovingSectorData.hasExteriorComparison {D : MovingVacuumData A R}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (E : MovingSectorData D π)
    (hm : 18 ≤ D.m) (hq : D.q = D.m) (hξ : ∀ i, D.ξ i = (i.val : ℝ) / D.m)
    {u : unitary (H →L[ℂ] H)} {V : K ≃ₗᵢ[ℂ] H}
    (hJ : ∀ ξ, E.J ξ = HilbertTensorPow.place 0 (u : H →L[ℂ] H) (D.J (V ξ)))
    (hV : ∀ I : ProperArc, (∀ t, 0 < t → t < nextCut D.ξ 0 → circleTurnPoint t ∉ I) →
      ∀ a ∈ A.algebras I, ∀ ξ, V (π I a ξ) = a (V ξ))
    {n g : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : ∀ k, n k = 8 * 2 ^ k)
    (hg : ∀ k, 0 < g k ∧ 64 * D.q * 4 ^ k ∣ n k * g k) {J : Type*} (b : HilbertBasis J ℂ H)
    {𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒟 k)] [∀ k, InnerProductSpace ℂ (𝒟 k)]
    [∀ k, CompleteSpace (𝒟 k)]
    (B : ∀ k, HilbertBasis (ZMod (n k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (𝒟 k))
    {ℓ : ℝ} (hℓ : ℓ + 13 / D.m < 1) :
    A.HasExteriorComparison π B (fun k ↦ D.cutCode k b (B k)) (fun k ↦ E.cutCode k b (B k)) ℓ :=
  sorry

/-! ### M8 -/

theorem MovingVacuumData.exists_sectorVectorCodes [TopologicalSpace.SeparableSpace H]
    (D : MovingVacuumData A R) (hA : A.IsStronglyAdditive) (hirr : A.IsIrreducible)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} (E : ∀ s, MovingSectorData D (π s))
    (hπ : ∀ s, A.IsLocallyNormalFamily univ (π s))
    (hπirr : ∀ s, ∀ T : K s →L[ℂ] K s, (∀ I, ∀ a ∈ A.algebras I, Commute T (π s I a)) →
      ∃ c : ℂ, T = c • 1)
    {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)} {spin : ι → ℝ}
    (hU : ∀ s (t : ℝ), (U s t : K s →L[ℂ] K s) =
      Complex.exp (2 * Real.pi * (spin s * t) * Complex.I) • ((E s).rot t : K s →L[ℂ] K s)) :
    ∃ (C : CyclicVectorCode A R) (T : ∀ s, SectorVectorCode C (π s) (U s) (spin s))
      (J : Type) (b : HilbertBasis J ℂ H) (j₀ : J) (g : ℕ → ℕ)
      (B : ∀ k, HilbertBasis (ZMod (C.n k) → CutLetter (Fin (cutCount D.m k)) (g k) J) ℂ (C.𝒟 k))
      (e : ∀ k, C.β k ≃ CutLetter (Fin (cutCount D.m k)) (g k) J),
      C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧ b j₀ = A.vacuum ∧
      (∀ k, 0 < g k ∧ 64 * D.q * 4 ^ k ∣ C.n k * g k) ∧
      (∀ k w, B k (e k ∘ w) = C.basis k w) ∧
      (∀ k, C.code k = D.cutCode k b (B k)) ∧ ∀ s k, (T s).code k = (E s).cutCode k b (B k) :=
  sorry

theorem CircleNet.exists_sectorVectorCodes [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hadd : A.IsStronglyAdditive)
    (hHD : A.IsHaagDual) (hsplit : A.HasSpatialSplit)
    {V : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hV : LocalImplementers A circleDiffeoGroup V)
    (hVc : IsProjectivelyContinuous V) (hrigid : A.HasLocalRigidity)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (h : ∀ s, A.IsCovariantSector R (π s) (U s) (X s) (spin s)) :
    ∃ C : CyclicVectorCode A R, C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧
      ∀ s, Nonempty (SectorVectorCode C (π s) (U s) (spin s)) := sorry

/-! ### M9 -/

theorem exists_sectorSpins (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum R X₀) (C : CyclicVectorCode A R)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (h : ∀ s, A.IsCovariantSector R (π s) (U s) (X s) (spin s))
    (S : ∀ s, SectorVectorCode C (π s) (U s) (spin s)) :
    ∃ (F : FiniteSpinTower A R X₀) (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
      (σ : ∀ k, Fin (F.d k) ↪ C.β k) (e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k),
      F.n = C.n ∧ F.depth = C.depth ∧ F.width = C.width ∧ (∀ k, ((F.n k : ℝ)) ^ 2 ≤ F.c k) ∧
      (∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
      (∀ k, X₀ ∘L F.P k = F.P k ∘L X₀) ∧
      (∀ s k x, (U s x : K s →L[ℂ] K s) ∘L (T s).P k = (T s).P k ∘L (U s x : K s →L[ℂ] K s)) ∧
      (∀ s k, X s ∘L (T s).P k = (T s).P k ∘L X s) ∧
      (∀ k (v : ZMod (F.n k) → Fin (F.d k)) (w : ZMod (C.n k) → C.β k),
        (∀ i : ℕ, w i = σ k (v i)) → e k (spinWordBasis (F.n k) (F.d k) v) = C.basis k w) ∧
      (∀ I J h a k, F.lift I J h a k = (e k)† ∘L C.lift I J h a k ∘L e k) ∧
      Tendsto (fun k ↦ ‖e k ∘L F.T k - C.code k ∘L F.P k‖) atTop (𝓝 0) ∧
      (∀ s, Tendsto (fun k ↦ ‖e k ∘L (T s).T k - (S s).code k ∘L (T s).P k‖) atTop (𝓝 0)) ∧
      ∀ s ℓ, A.HasExteriorComparison (π s) C.basis C.code (S s).code ℓ →
        F.HasExteriorComparison (π s) (T s).T ℓ := sorry

/-! ### M12: one tower for a finite list of sectors -/

theorem CircleNet.exists_sector_tower [TopologicalSpace.SeparableSpace H] (A : CircleNet H)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hadd : A.IsStronglyAdditive)
    (hHD : A.IsHaagDual) (hsplit : A.HasSpatialSplit)
    {V : circleDiffeoGroup → unitary (H →L[ℂ] H)} (hV : LocalImplementers A circleDiffeoGroup V)
    (hVc : IsProjectivelyContinuous V) (hrigid : A.HasLocalRigidity)
    {X₀ : H →L[ℂ] H} (hX : NetDynamics A.vacuum R X₀)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (h : ∀ s, A.IsCovariantSector R (π s) (U s) (X s) (spin s)) {ℓ : ℝ} (hℓ : ℓ < 1) :
    ∃ (C : CyclicVectorCode A R) (S : ∀ s, SectorVectorCode C (π s) (U s) (spin s))
      (F : FiniteSpinTower A R X₀) (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
      (σ : ∀ k, Fin (F.d k) ↪ C.β k) (e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k),
      C.depth = 8 ∧ C.width = 4 ∧ (∀ k, C.n k = 8 * 2 ^ k) ∧ F.n = C.n ∧ F.depth = C.depth ∧ F.width = C.width ∧ (∀ k, ((F.n k : ℝ)) ^ 2 ≤ F.c k) ∧
      (∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
      (∀ k, X₀ ∘L F.P k = F.P k ∘L X₀) ∧
      (∀ s k x, (U s x : K s →L[ℂ] K s) ∘L (T s).P k = (T s).P k ∘L (U s x : K s →L[ℂ] K s)) ∧
      (∀ s k, X s ∘L (T s).P k = (T s).P k ∘L X s) ∧
      (∀ k (v : ZMod (F.n k) → Fin (F.d k)) (w : ZMod (C.n k) → C.β k),
        (∀ i : ℕ, w i = σ k (v i)) → e k (spinWordBasis (F.n k) (F.d k) v) = C.basis k w) ∧
      (∀ I J h a k, F.lift I J h a k = (e k)† ∘L C.lift I J h a k ∘L e k) ∧
      Tendsto (fun k ↦ ‖e k ∘L F.T k - C.code k ∘L F.P k‖) atTop (𝓝 0) ∧
      (∀ s, Tendsto (fun k ↦ ‖e k ∘L (T s).T k - (S s).code k ∘L (T s).P k‖) atTop (𝓝 0)) ∧
      (∀ s, A.HasExteriorComparison (π s) C.basis C.code (S s).code ℓ) ∧
      ∀ s, F.HasExteriorComparison (π s) (T s).T ℓ := sorry

end
end CftAnyons
