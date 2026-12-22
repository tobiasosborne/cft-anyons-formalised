/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.SplitProperty
import CftAnyons.Defs.ShortArc
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.ForMathlib.ScalarOfCommute
import CftAnyons.Results.Nets.ArcLifts
import Mathlib.Order.SuccPred.IntervalSucc

/-!
# The arc algebras of a split net contain countably many orthogonal isometries

A type I factor between two nested arc algebras contains infinitely many commuting type I factors
that are not scalar, one for each of infinitely many disjoint arcs. Hence it is infinite, and it
contains countably many isometries whose ranges are orthogonal and span the space. The file also
proves that a strongly additive, rotation covariant net with one scalar arc algebra is scalar.
-/

@[expose] public section

open Set

namespace CftAnyons

/-! ### An infinite type I factor -/

section factor

universe u

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {F : VonNeumannAlgebra H}

/-- A sequence of commuting non-scalar type I factors in `F` gives a sequence of nonzero mutually
orthogonal projections in `F`. -/
private theorem exists_orthogonal_projections {G : ℕ → VonNeumannAlgebra H}
    (hG : ∀ n, IsTypeIFactor (G n)) (hGF : ∀ n, G n ≤ F)
    (hcomm : ∀ m n, m < n → ∀ a ∈ G m, ∀ b ∈ G n, Commute a b)
    (hne : ∀ n, ∃ a ∈ G n, ∀ z : ℂ, a ≠ z • 1) :
    ∃ q : ℕ → H →L[ℂ] H, (∀ n, q n ∈ F) ∧ (∀ n, q n ≠ 0) ∧
      ∀ m n, m ≠ n → star (q m) * q n = 0 := by
  have hp (n : ℕ) : ∃ p ∈ G n, IsStarProjection p ∧ p ≠ 0 ∧ p ≠ 1 := by
    obtain ⟨a, ha, ha'⟩ := hne n
    exact (hG n).exists_isStarProjection ha ha'
  choose p hpG hp hp₀ hp₁ using hp
  -- `r n = (1 - p 0) ⋯ (1 - p (n - 1))`
  let r : ℕ → H →L[ℂ] H := Nat.rec 1 fun n s ↦ (1 - p n) * s
  have hr (n : ℕ) : r (n + 1) = (1 - p n) * r n := rfl
  have h1p (n : ℕ) : 1 - p n ∈ G n := sub_mem (one_mem _) (hpG n)
  have hrF (n : ℕ) : r n ∈ F := by
    induction n with
    | zero => exact one_mem F
    | succ n ih => exact mul_mem (hGF n (h1p n)) ih
  have hrc (n : ℕ) : ∀ m, n ≤ m → ∀ b ∈ G m, Commute b (r n) := by
    induction n with
    | zero => exact fun _ _ b _ ↦ Commute.one_right b
    | succ n ih => exact fun m hm b hb ↦
        (hcomm n m hm _ (h1p n) b hb).symm.mul_right (ih m (by omega) b hb)
  have hr₀ (n : ℕ) : r n ≠ 0 := by
    induction n with
    | zero =>
      intro h
      have h1 : (1 : H →L[ℂ] H) = 0 := h
      exact hp₀ 0 (by rw [← mul_one (p 0), h1, mul_zero])
    | succ n ih =>
      exact (hG n).mul_ne_zero (h1p n) (sub_ne_zero.mpr (hp₁ n).symm) (hrc n n le_rfl) ih
  have hrp (m n : ℕ) (h : m < n) : p m * r n = 0 := by
    induction n, h using Nat.le_induction with
    | base => rw [hr, ← mul_assoc, (hp m).mul_one_sub_self, zero_mul]
    | succ n hn ih =>
      rw [hr, ← mul_assoc, (hcomm m n hn _ (hpG m) _ (h1p n)).eq, mul_assoc, ih, mul_zero]
  have hlt (m n : ℕ) (h : m < n) : star (p m * r m) * (p n * r n) = 0 := by
    rw [star_mul, (hp m).isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc (p m),
      (hcomm m n h _ (hpG m) _ (hpG n)).eq, mul_assoc (p n), hrp m n h, mul_zero, mul_zero]
  refine ⟨fun n ↦ p n * r n, fun n ↦ mul_mem (hGF n (hpG n)) (hrF n),
    fun n ↦ (hG n).mul_ne_zero (hpG n) (hp₀ n) (hrc n n le_rfl) (hr₀ n), fun m n hmn ↦ ?_⟩
  rcases hmn.lt_or_gt with h | h
  · exact hlt m n h
  · simpa using congrArg star (hlt n m h)

/-- A type I factor on a separable space with infinitely many nonzero elements whose ranges are
mutually orthogonal contains countably many isometries with orthogonal ranges and sum one. -/
private theorem exists_isometries_of_orthogonal [TopologicalSpace.SeparableSpace H]
    (hF : IsTypeIFactor F) {q : ℕ → H →L[ℂ] H} (hqF : ∀ n, q n ∈ F) (hq₀ : ∀ n, q n ≠ 0)
    (hq : ∀ m n, m ≠ n → star (q m) * q n = 0) :
    ∃ s : ℕ → H →L[ℂ] H, (∀ n, s n ∈ F) ∧ (∀ m n, star (s m) * s n = if m = n then 1 else 0) ∧
      ∀ ξ, HasSum (fun n ↦ s n (star (s n) ξ)) ξ := by
  obtain ⟨K₁, K₂, _, _, _, _, _, _, W, hW⟩ := hF
  let φ := W.conjStarAlgEquiv
  choose c hc using fun n ↦ (hW (q n)).mp (hqF n)
  have hcne (n : ℕ) : HilbertTensor.map (c n) (1 : K₂ →L[ℂ] K₂) ≠ 0 := by
    rw [← hc]
    exact (map_ne_zero_iff φ (EquivLike.injective φ)).mpr (hq₀ n)
  have hK₂ : (1 : K₂ →L[ℂ] K₂) ≠ 0 := fun h ↦
    hcne 0 (HilbertTensor.map_eq_zero_iff.mpr (.inr h))
  have hc₀ (n : ℕ) : c n ≠ 0 := fun h ↦ hcne n (HilbertTensor.map_eq_zero_iff.mpr (.inl h))
  have hcc (m n : ℕ) (hmn : m ≠ n) : star (c m) * c n = 0 := by
    have h := congrArg φ (hq m n hmn)
    rw [map_mul, map_star, map_zero, show φ (q m) = _ from hc m, show φ (q n) = _ from hc n,
      HilbertTensor.star_map, HilbertTensor.map_mul_map, star_one, one_mul,
      HilbertTensor.map_eq_zero_iff] at h
    exact h.resolve_right hK₂
  -- `K₁` has infinite dimension
  have hinf : ¬FiniteDimensional ℂ K₁ := fun _ ↦ by
    choose x hx using fun n ↦ DFunLike.ne_iff.mp (hc₀ n)
    have hli : LinearIndependent ℂ fun n ↦ c n (x n) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero hx fun m n hmn ↦ by
        change inner ℂ (c m (x m)) (c n (x n)) = 0
        rw [← ContinuousLinearMap.adjoint_inner_right]
        exact (congrArg (inner ℂ (x m)) (DFunLike.congr_fun (hcc m n hmn) (x n))).trans
          (inner_zero_right _)
    exact not_finite_iff_infinite.mpr inferInstance hli.finite
  -- `K₁` is separable
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.mp hK₂
  have : Nontrivial K₂ := ⟨_, _, hy⟩
  obtain ⟨w, hw⟩ := exists_norm_eq K₂ zero_le_one
  let ι : K₁ →ₗᵢ[ℂ] H := W.symm.toLinearIsometry.comp
    ⟨(HilbertTensor.tmul.flip w).toLinearMap, fun x ↦ by simp [hw]⟩
  have := UniformSpace.secondCountable_of_separable H
  have := ι.isometry.isEmbedding.secondCountableTopology
  obtain ⟨σ, hσ, hsum⟩ := ContinuousLinearMap.exists_isometries_hasSum hinf
  have hσ' (m n : ℕ) : star (HilbertTensor.map (σ m) (1 : K₂ →L[ℂ] K₂)) *
      HilbertTensor.map (σ n) 1 = if m = n then 1 else 0 := by
    rw [HilbertTensor.star_map, HilbertTensor.map_mul_map, hσ, star_one, one_mul]
    split_ifs
    · exact HilbertTensor.map_one
    · exact HilbertTensor.map_eq_zero_iff.mpr (.inl rfl)
  have hsum' := ContinuousLinearMap.hasSum_mul_star_apply_of_dense_span hσ'
    HilbertTensor.dense_span_tmul (by
      rintro _ ⟨x, y, rfl⟩
      simpa using (hsum x).mapL (HilbertTensor.tmul.flip y))
  refine ⟨fun n ↦ φ.symm (HilbertTensor.map (σ n) 1),
    fun n ↦ (hW _).mpr ⟨σ n, φ.apply_symm_apply _⟩, fun m n ↦ ?_, fun ξ ↦ ?_⟩
  · rw [← map_star, ← map_mul, hσ']
    split_ifs
    · exact map_one _
    · exact map_zero _
  · have h := (hsum' (W ξ)).mapL W.symm.toContinuousLinearEquiv.toContinuousLinearMap
    simp only [← map_star]
    simpa [φ] using h

end factor

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H}

/-! ### The split property and disjoint arcs -/

/-- Every arc algebra of a split net contains a type I factor that contains the algebra of a smaller
arc. -/
private theorem CircleNet.HasSplitProperty.exists_factor (hs : A.HasSplitProperty)
    (J : ProperArc) : ∃ (J₀ : ProperArc) (F : VonNeumannAlgebra H),
      IsTypeIFactor F ∧ A.algebras J₀ ≤ F ∧ F ≤ A.algebras J := by
  obtain ⟨a, b, hab, hb, rfl⟩ := J.exists_eq_ofTurnIoo
  refine ⟨.ofTurnIoo (a + (b - a) / 4) (b - (b - a) / 4) (by linarith) (by linarith), hs _ _ ?_⟩
  rw [ProperArc.CompactlyInside, ProperArc.closure_ofTurnIoo]
  exact image_mono (Icc_subset_Ioo (by linarith) (by linarith))

/-- Every proper arc contains infinitely many disjoint proper arcs. -/
private theorem ProperArc.exists_disjoint_arcs (J : ProperArc) : ∃ I : ℕ → ProperArc,
    (∀ n, I n ≤ J) ∧ ∀ m n, m < n → Disjoint (I m : Set (OnePoint ℝ)) (I n) := by
  obtain ⟨a, b, hab, hb, rfl⟩ := J.exists_eq_ofTurnIoo
  let f (n : ℕ) : ℝ := a + (b - a) * (1 / 2) ^ n
  have hf : StrictAnti f := fun m n h ↦ by
    have := pow_lt_pow_right_of_lt_one₀ (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num) h
    simp only [f]
    nlinarith
  have hfa (n : ℕ) : a < f n := by
    have : 0 < (b - a) * (1 / 2) ^ n := mul_pos (by linarith) (by positivity)
    simp only [f]
    linarith
  have hfb (n : ℕ) : f n ≤ b := (hf.antitone n.zero_le).trans (by simp [f])
  refine ⟨fun n ↦ .ofTurnIoo (f (n + 1)) (f n) (hf n.lt_succ_self)
    (by linarith [hfa (n + 1), hfb n]), fun n ↦ image_mono (Ioo_subset_Ioo (hfa _).le (hfb _)),
    fun m n h ↦ ?_⟩
  exact (ProperArc.disjoint_ofTurnIoo _ _ _ _ (hf.antitone h)
    (by linarith [hfa (n + 1), hfb m])).symm

/-- The algebra of every arc of a split net without scalar arc algebras contains countably many
isometries with mutually orthogonal ranges whose sum is the whole space.
`module: split-arc-algebras.isometries` -/
theorem CircleNet.HasSplitProperty.exists_isometries [TopologicalSpace.SeparableSpace H]
    (A : CircleNet H) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) (J : ProperArc) :
    ∃ s : ℕ → H →L[ℂ] H, (∀ n, s n ∈ A.algebras J) ∧
      (∀ m n, star (s m) * s n = if m = n then 1 else 0) ∧
      ∀ ξ, HasSum (fun n ↦ s n (star (s n) ξ)) ξ := by
  obtain ⟨J₀, F, hF, hJF, hFJ⟩ := hs.exists_factor J
  obtain ⟨I, hI, hdisj⟩ := J₀.exists_disjoint_arcs
  choose I' G hG hIG hGI using fun n ↦ hs.exists_factor (I n)
  obtain ⟨q, hqF, hq₀, hq⟩ := exists_orthogonal_projections (F := F) hG
    (fun n ↦ (hGI n).trans ((A.algebras.monotone (hI n)).trans hJF))
    (fun m n h a ha b hb ↦ A.locality (hdisj m n h) a (hGI m ha) b (hGI n hb))
    fun n ↦ (hA (I' n)).imp fun a ha ↦ ⟨hIG n ha.1, ha.2⟩
  obtain ⟨s, hsF, h⟩ := exists_isometries_of_orthogonal hF hqF hq₀ hq
  exact ⟨s, fun n ↦ hFJ (hsF n), h⟩

/-! ### Scalar arc algebras -/

/-- If one arc algebra of a rotation covariant and strongly additive net consists of the scalars,
then every arc algebra does. `module: split-arc-algebras.scalars` -/
theorem CircleNet.IsStronglyAdditive.forall_scalar_of_scalar
    (A : CircleNet H) {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    (hadd : A.IsStronglyAdditive) (I : ProperArc) (hI : ∀ a ∈ A.algebras I, ∃ z : ℂ, a = z • 1)
    (J : ProperArc) : ∀ a ∈ A.algebras J, ∃ z : ℂ, a = z • 1 := by
  obtain ⟨a, b, hab, hb, rfl⟩ := I.exists_eq_ofTurnIoo
  have key (k : ℕ) : ∀ (c d : ℝ) (hcd : c < d) (hd : d < c + 1), d - c ≤ 2 ^ k * (b - a) →
      ∀ T ∈ A.algebras (.ofTurnIoo c d hcd hd), ∃ z : ℂ, T = z • 1 := by
    induction k with
    | zero =>
      intro c d hcd hd hl T hT
      have hle : ProperArc.ofTurnIoo c d hcd hd ≤
          mobiusRot (2 * Real.pi * (c - a)) • ProperArc.ofTurnIoo a b hab hb := by
        rw [ProperArc.mobiusRot_smul_ofTurnIoo]
        exact image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
      have hT' : T ∈ (A.algebras (mobiusRot (2 * Real.pi * (c - a)) •
        ProperArc.ofTurnIoo a b hab hb) : Set (H →L[ℂ] H)) := A.algebras.monotone hle hT
      rw [← hR.covariant] at hT'
      obtain ⟨S, hS, rfl⟩ := hT'
      obtain ⟨z, rfl⟩ := hI S hS
      exact ⟨z, by simp⟩
    | succ k ih =>
      intro c d hcd hd hl T hT
      rw [pow_succ] at hl
      have hc : c < (c + d) / 2 := by linarith
      have hd' : (c + d) / 2 < d := by linarith
      have h := hadd (.ofTurnIoo c d hcd hd) _ _ (circleTurnPoint ((c + d) / 2))
        (mem_image_of_mem circleTurnPoint (show (c + d) / 2 ∈ Ioo c d from ⟨hc, hd'⟩))
        (ProperArc.ofTurnIoo_sdiff_singleton hcd hd hc hd')
      rw [← SetLike.mem_coe, h] at hT
      rcases subsingleton_or_nontrivial H with hH | hH
      · exact ⟨0, Subsingleton.elim _ _⟩
      obtain ⟨e, he⟩ := exists_norm_eq H zero_le_one
      refine ⟨_, ContinuousLinearMap.eq_inner_smul_one_of_forall_commute (fun S ↦ hT S ?_) he⟩
      rintro B (hB | hB)
      · obtain ⟨z, rfl⟩ := ih _ _ _ _ (by linarith) B hB
        simp
      · obtain ⟨z, rfl⟩ := ih _ _ _ _ (by linarith) B hB
        simp
  obtain ⟨c, d, hcd, hd, rfl⟩ := J.exists_eq_ofTurnIoo
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (1 / (b - a)) (one_lt_two (α := ℝ))
  rw [div_lt_iff₀ (by linarith)] at hk
  exact key k c d hcd hd (by linarith)

end CftAnyons
