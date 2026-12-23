/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FixedPointNet
public import CftAnyons.Defs.SplitProperty
import CftAnyons.ForMathlib.CountableIsometries
import CftAnyons.Results.Nets.OrthogonalTranslates
import CftAnyons.Results.Nets.ReehSchlieder
import CftAnyons.Results.Nets.SplitArcAlgebras

/-!
# Isometries with orthogonal translates in every arc algebra

Let `G` be a finite symmetry group of a local Möbius-covariant net with the split property. Every
arc algebra contains an isometry `ψ` whose translates under `G` have mutually orthogonal ranges.
Hence the members of `G` are linearly independent, and the space of all vectors embeds into the
space of the invariant ones by an isometry that intertwines the invariant operators localised
elsewhere.

The proof uses no modular theory. The vacuum is cyclic for every arc algebra, so every `u ≠ 1` in
`G` moves some projection of an arc algebra, and Möbius covariance makes the size of the movement
independent of the arc. The product of such projections in many disjoint arcs is not zero, by the
split property, and is moved almost to an orthogonal one by every `u ≠ 1`. A correction makes the
translates orthogonal, and the projection has infinite rank in a type I factor.
-/

@[expose] public section

open Set ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### Intervals as arcs -/

private theorem ofIoo_le_ofIoo {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hca : c ≤ a)
    (hbd : b ≤ d) : ProperArc.ofIoo a b hab ≤ ProperArc.ofIoo c d hcd := by
  rw [← SetLike.coe_subset_coe, ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
  exact image_mono (Ioo_subset_Ioo hca hbd)

private theorem disjoint_ofIoo {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hbc : b ≤ c) :
    Disjoint (ProperArc.ofIoo a b hab : Set (OnePoint ℝ)) (ProperArc.ofIoo c d hcd) := by
  rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective]
  exact disjoint_left.2 fun x hx hx' ↦ (hx.2.trans_le hbc).not_gt hx'.1

private theorem ofIoo_compactlyInside {a b c d : ℝ} (hab : a < b) (hcd : c < d) (hca : c < a)
    (hbd : b < d) : (ProperArc.ofIoo a b hab).CompactlyInside (.ofIoo c d hcd) := by
  rw [ProperArc.CompactlyInside, ProperArc.coe_ofIoo, ProperArc.coe_ofIoo,
    ProperArc.closure_image_coe_Ioo hab]
  exact image_mono (Icc_subset_Ioo hca hbd)

/-- Every arc contains a bounded interval with its closure. -/
private theorem ProperArc.exists_ofIoo_compactlyInside (I : ProperArc) :
    ∃ (a b : ℝ) (hab : a < b), (ProperArc.ofIoo a b hab).CompactlyInside I := by
  obtain ⟨x, hx⟩ := OnePoint.denseRange_coe.exists_mem_open I.isOpen I.isConnected.nonempty
  obtain ⟨r, hr, hrI⟩ := Metric.isOpen_iff.1 (I.isOpen.preimage OnePoint.continuous_coe) x hx
  refine ⟨x - r / 2, x + r / 2, by linarith, ?_⟩
  rw [ProperArc.CompactlyInside, ProperArc.coe_ofIoo, ProperArc.closure_image_coe_Ioo (by linarith)]
  rintro _ ⟨y, hy, rfl⟩
  refine hrI ?_
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]

/-- Every bounded interval is a Möbius image of the unit interval. -/
private theorem exists_smul_ofIoo {a b : ℝ} (hab : a < b) :
    ∃ g : Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ,
      g • ProperArc.ofIoo 0 1 zero_lt_one = ProperArc.ofIoo a b hab := by
  have h : 0 < b - a := sub_pos.2 hab
  refine ⟨mobiusTranslate a * mobiusDilate (Real.log (b - a)), ProperArc.ext ?_⟩
  rw [coe_mobius_smul_arc, ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, image_image]
  simp only [mul_smul, mobiusDilate_smul_coe, mobiusTranslate_smul_coe, Real.exp_log h]
  rw [← image_image (fun x : ℝ ↦ (x : OnePoint ℝ)) (fun x ↦ (b - a) * x + a),
    ← image_image (fun x : ℝ ↦ x + a) (fun x ↦ (b - a) * x), image_mul_left_Ioo h,
    image_add_const_Ioo]
  simp

/-! ### Projections that every member of the group moves far away -/

section moved

variable {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}

/-- A member `u ≠ 1` of a symmetry group moves an element of every arc algebra, because the vacuum
is cyclic for it. -/
private theorem LocalMobiusNet.IsSymmetryGroup.exists_conj_ne (hG : A.IsSymmetryGroup G)
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (hu₁ : u ≠ 1) (I : ProperArc) :
    ∃ a ∈ A.algebras I, (u : H →L[ℂ] H) * a * star (u : H →L[ℂ] H) ≠ a := by
  by_contra! h
  refine hu₁ (Subtype.ext (DFunLike.coe_injective (Continuous.ext_on
    (A.hasCyclicSeparatingVacuum I).1 (u : H →L[ℂ] H).continuous continuous_id ?_)))
  rintro _ ⟨a, ha, rfl⟩
  have h₁ : (u : H →L[ℂ] H) * a = a * u := by
    conv_rhs => rw [← h a ha, mul_assoc, Unitary.star_mul_self_of_mem u.2, mul_one]
  change ((u : H →L[ℂ] H) * a) A.vacuum = a A.vacuum
  rw [h₁, mul_apply_eq_comp, hG.vacuum u hu]

/-- For `u ≠ 1` there is one bound below `1` for the movement of a projection in every interval. -/
private theorem LocalMobiusNet.IsSymmetryGroup.exists_bound (hG : A.IsSymmetryGroup G)
    {u : unitary (H →L[ℂ] H)} (hu : u ∈ G) (hu₁ : u ≠ 1) :
    ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ (a b : ℝ) (hab : a < b), ∃ h ∈ A.algebras (.ofIoo a b hab),
      IsStarProjection h ∧ h ≠ 0 ∧ ‖h * Unitary.conjStarAlgAut ℂ _ u h‖ ≤ c := by
  obtain ⟨h, hA, hp, h₀, hlt⟩ := VonNeumannAlgebra.exists_isStarProjection_norm_mul_conj_lt_one
    (A.algebras (.ofIoo 0 1 zero_lt_one)) u (hG.conj_mem u hu _) (hG.exists_conj_ne hu hu₁ _)
  rw [← Unitary.conjStarAlgAut_apply (S := ℂ)] at hlt
  refine ⟨_, norm_nonneg _, hlt, fun a b hab ↦ ?_⟩
  obtain ⟨g, hg⟩ := exists_smul_ofIoo hab
  have hgu : A.U g * u = u * A.U g := Subtype.ext (hG.commute u hu g).eq.symm
  refine ⟨Unitary.conjStarAlgAut ℂ _ (A.U g) h, ?_, hp.map _,
    (map_ne_zero_iff _ (EquivLike.injective _)).2 h₀, le_of_eq ?_⟩
  · rw [← hg, Unitary.conjStarAlgAut_apply]
    exact (A.mem_algebras_iff_conj_mem g _ h).1 hA
  · rw [← StarAlgEquiv.mul_apply, ← map_mul, ← hgu, map_mul, StarAlgEquiv.mul_apply, ← map_mul,
      StarAlgEquiv.norm_map]

private theorem norm_mul_conj_le_one {h : H →L[ℂ] H} (hh : IsStarProjection h)
    (u : unitary (H →L[ℂ] H)) : ‖h * Unitary.conjStarAlgAut ℂ _ u h‖ ≤ 1 := by
  refine (norm_mul_le _ _).trans ((mul_le_mul hh.norm_le ?_ (norm_nonneg _)
    zero_le_one).trans_eq (one_mul 1))
  rw [StarAlgEquiv.norm_map]
  exact hh.norm_le

/-- The product of nonzero projections in two separated intervals is a nonzero projection, and the
movements multiply. -/
private theorem LocalMobiusNet.IsSymmetryGroup.mul_projection (hG : A.IsSymmetryGroup G)
    (hs : A.toCircleNet.HasSplitProperty) {a m m' b' b : ℝ} (h₁ : a < m) (h₂ : m < m')
    (h₃ : m' < b') (h₄ : b' < b) {f h : H →L[ℂ] H} (hfA : f ∈ A.algebras (.ofIoo a m h₁))
    (hf : IsStarProjection f) (hf₀ : f ≠ 0) (hhA : h ∈ A.algebras (.ofIoo m' b' h₃))
    (hh : IsStarProjection h) (hh₀ : h ≠ 0) :
    h * f ∈ A.algebras (.ofIoo a b (by linarith)) ∧ IsStarProjection (h * f) ∧ h * f ≠ 0 ∧
      ∀ u ∈ G, ‖h * f * Unitary.conjStarAlgAut ℂ _ u (h * f)‖ ≤
        ‖h * Unitary.conjStarAlgAut ℂ _ u h‖ * ‖f * Unitary.conjStarAlgAut ℂ _ u f‖ := by
  have hmb : m < b := by linarith
  have hle : A.algebras (.ofIoo m' b' h₃) ≤ A.algebras (.ofIoo m b hmb) :=
    A.algebras.monotone (ofIoo_le_ofIoo h₃ hmb h₂.le h₄.le)
  have hc (x : H →L[ℂ] H) (hx : x ∈ A.algebras (.ofIoo m b hmb)) : Commute x f :=
    (A.locality (disjoint_ofIoo h₁ hmb le_rfl) f hfA x hx).symm
  obtain ⟨F, hF, hJF, hFI⟩ := hs _ _ (ofIoo_compactlyInside h₃ hmb h₂ h₄)
  refine ⟨mul_mem (A.algebras.monotone (ofIoo_le_ofIoo h₃ _ (by linarith) h₄.le) hhA)
    (A.algebras.monotone (ofIoo_le_ofIoo h₁ _ le_rfl (by linarith)) hfA),
    hh.mul hf (hc h (hle hhA)), hF.mul_ne_zero (hJF hhA) hh₀ (fun x hx ↦ hc x (hFI hx)) hf₀,
    fun u hu ↦ ?_⟩
  have hθ : Commute (Unitary.conjStarAlgAut ℂ _ u h) f := hc _ (hle (by
    rw [Unitary.conjStarAlgAut_apply]
    exact hG.conj_mem u hu _ h hhA))
  rw [map_mul, mul_assoc h f, ← mul_assoc f, ← hθ.eq, mul_assoc _ f, ← mul_assoc h]
  exact norm_mul_le _ _

/-- Every interval has a nonzero projection that finitely many members `u ≠ 1` of `G` move almost to
orthogonal ones. -/
private theorem LocalMobiusNet.IsSymmetryGroup.exists_isStarProjection_norm_lt
    (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) {ε : ℝ} (hε : 0 < ε)
    (E : Finset G) (hE : 1 ∉ E) : ∀ (a b : ℝ) (hab : a < b), ∃ f ∈ A.algebras (.ofIoo a b hab),
      IsStarProjection f ∧ f ≠ 0 ∧ ∀ u ∈ E, ‖f * Unitary.conjStarAlgAut ℂ _ u.1 f‖ < ε := by
  have h₁ : (1 : H →L[ℂ] H) ≠ 0 := fun h ↦ by
    have h₂ : A.vacuum = 0 := congr($h A.vacuum)
    simpa [h₂] using A.vacuum_norm
  -- points for the two intervals inside a given one
  have hpt (a b : ℝ) (hab : a < b) : ∃ m m' b', a < m ∧ m < m' ∧ m' < b' ∧ b' < b :=
    ⟨a + (b - a) / 5, a + 2 * (b - a) / 5, a + 3 * (b - a) / 5, by linarith, by linarith,
      by linarith, by linarith⟩
  -- one member of the group
  have hone (u : G) (hu : u ≠ 1) (a b : ℝ) (hab : a < b) :
      ∃ f ∈ A.algebras (.ofIoo a b hab), IsStarProjection f ∧ f ≠ 0 ∧
        ‖f * Unitary.conjStarAlgAut ℂ _ u.1 f‖ < ε := by
    obtain ⟨c, hc₀, hc₁, hc⟩ := hG.exists_bound u.2 fun h ↦ hu (Subtype.ext h)
    have hpow (n : ℕ) : ∀ (a b : ℝ) (hab : a < b), ∃ f ∈ A.algebras (.ofIoo a b hab),
        IsStarProjection f ∧ f ≠ 0 ∧ ‖f * Unitary.conjStarAlgAut ℂ _ u.1 f‖ ≤ c ^ n := by
      induction n with
      | zero =>
        refine fun a b hab ↦ ⟨1, one_mem _, .one _, h₁, ?_⟩
        rw [pow_zero]
        exact norm_mul_conj_le_one (.one _) _
      | succ n ih =>
        intro a b hab
        obtain ⟨m, m', b', h₁, h₂, h₃, h₄⟩ := hpt a b hab
        obtain ⟨f, hfA, hf, hf₀, hfu⟩ := ih a m h₁
        obtain ⟨h, hhA, hh, hh₀, hhu⟩ := hc m' b' h₃
        obtain ⟨hA, hp, h₀, hu'⟩ := hG.mul_projection hs h₁ h₂ h₃ h₄ hfA hf hf₀ hhA hh hh₀
        refine ⟨_, hA, hp, h₀, (hu' u u.2).trans ?_⟩
        rw [pow_succ']
        exact mul_le_mul hhu hfu (norm_nonneg _) hc₀
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hε hc₁
    obtain ⟨f, hfA, hf, hf₀, hfu⟩ := hpow n a b hab
    exact ⟨f, hfA, hf, hf₀, hfu.trans_lt hn⟩
  classical
  induction E using Finset.induction_on with
  | empty => exact fun a b hab ↦ ⟨1, one_mem _, .one _, h₁, by simp⟩
  | insert v E hv ih =>
    intro a b hab
    rw [Finset.mem_insert, not_or] at hE
    obtain ⟨m, m', b', h₁, h₂, h₃, h₄⟩ := hpt a b hab
    obtain ⟨f, hfA, hf, hf₀, hfu⟩ := ih hE.2 a m h₁
    obtain ⟨h, hhA, hh, hh₀, hhu⟩ := hone v (Ne.symm hE.1) m' b' h₃
    obtain ⟨hA, hp, h₀, hu'⟩ := hG.mul_projection hs h₁ h₂ h₃ h₄ hfA hf hf₀ hhA hh hh₀
    refine ⟨_, hA, hp, h₀, fun u hu ↦ (hu' u u.2).trans_lt ?_⟩
    rcases Finset.mem_insert.1 hu with rfl | hu
    · exact (mul_le_of_le_one_right (norm_nonneg _) (norm_mul_conj_le_one hf _)).trans_lt hhu
    · exact (mul_le_of_le_one_left (norm_nonneg _) (norm_mul_conj_le_one hh _)).trans_lt (hfu u hu)

end moved

/-! ### Projections of infinite rank -/

/-- A nonzero projection `f` in a type I factor on a separable space that commutes with infinitely
many isometries of the factor with orthogonal ranges contains the range of an isometry of the
factor. -/
private theorem exists_isometry_mul_eq [TopologicalSpace.SeparableSpace H] {F : VonNeumannAlgebra H}
    (hF : IsTypeIFactor F) {f : H →L[ℂ] H} (hfF : f ∈ F) (hf : IsStarProjection f) (hf₀ : f ≠ 0)
    {s : ℕ → H →L[ℂ] H} (hsF : ∀ n, s n ∈ F)
    (hs : ∀ m n, star (s m) * s n = if m = n then 1 else 0) (hfs : ∀ n, Commute f (s n)) :
    ∃ t ∈ F, star t * t = 1 ∧ f * t = t := by
  obtain ⟨K₁, K₂, _, _, _, _, _, _, W, hW⟩ := hF
  let φ := W.conjStarAlgEquiv
  obtain ⟨p, hp⟩ : ∃ p : K₁ →L[ℂ] K₁, φ f = HilbertTensor.map p 1 := (hW f).1 hfF
  choose σ hσ using fun n ↦ (hW (s n)).1 (hsF n)
  replace hσ (n : ℕ) : φ (s n) = HilbertTensor.map (σ n) 1 := hσ n
  have hp₀ : HilbertTensor.map p (1 : K₂ →L[ℂ] K₂) ≠ 0 := by
    rw [← hp]
    exact (map_ne_zero_iff φ (EquivLike.injective φ)).2 hf₀
  rw [Ne, HilbertTensor.map_eq_zero_iff, not_or] at hp₀
  -- a unit vector of `K₂` embeds `K₁` into `H`
  obtain ⟨y, hy⟩ := DFunLike.ne_iff.1 hp₀.2
  have : Nontrivial K₂ := ⟨_, _, hy⟩
  obtain ⟨w, hw⟩ := exists_norm_eq K₂ zero_le_one
  let ι : K₁ →ₗᵢ[ℂ] HilbertTensor K₁ K₂ :=
    ⟨(HilbertTensor.tmul.flip w).toLinearMap, fun x ↦ by simp [hw]⟩
  have hinj {c d : K₁ →L[ℂ] K₁}
      (h : HilbertTensor.map c (1 : K₂ →L[ℂ] K₂) = HilbertTensor.map d 1) : c = d := by
    refine ContinuousLinearMap.ext fun x ↦ ι.injective ?_
    simpa [ι] using congr($h (HilbertTensor.tmul x w))
  have hpp : p * p = p := hinj (by
    rw [← one_mul (1 : K₂ →L[ℂ] K₂), ← HilbertTensor.map_mul_map, one_mul, ← hp, ← map_mul,
      hf.isIdempotentElem.eq])
  have hpσ (n : ℕ) : p * σ n = σ n * p := hinj (by
    rw [← one_mul (1 : K₂ →L[ℂ] K₂), ← HilbertTensor.map_mul_map, ← HilbertTensor.map_mul_map,
      ← hp, ← hσ, ← map_mul, ← map_mul, (hfs n).eq])
  have hσσ (m n : ℕ) : star (σ m) * σ n = if m = n then 1 else 0 := hinj (by
    rw [← one_mul (1 : K₂ →L[ℂ] K₂), ← HilbertTensor.map_mul_map]
    nth_rw 1 [← star_one (K₂ →L[ℂ] K₂)]
    rw [← HilbertTensor.star_map, ← hσ, ← hσ, ← map_star, ← map_mul, hs, one_mul]
    split_ifs
    · rw [map_one, HilbertTensor.map_one]
    · rw [map_zero, HilbertTensor.map_eq_zero_iff.2 (.inl rfl)])
  -- the range of `p` has infinite dimension
  let E : Submodule ℂ K₁ := (1 - p).ker
  have hE {x : K₁} : x ∈ E ↔ p x = x := by
    change (1 - p) x = 0 ↔ _
    rw [sub_apply, one_apply_eq_self, sub_eq_zero, eq_comm]
  have : CompleteSpace E := (1 - p).isClosed_ker.completeSpace_coe
  obtain ⟨x, hx⟩ := DFunLike.ne_iff.1 hp₀.1
  have hpx : p (p x) = p x := congr($hpp x)
  have hσE (n : ℕ) : σ n (p x) ∈ E := hE.2 (by
    rw [← mul_apply_eq_comp, hpσ, mul_apply_eq_comp, hpx])
  have hσi (m n : ℕ) : inner ℂ (σ m (p x)) (σ n (p x)) =
      if m = n then inner ℂ (p x) (p x) else 0 := by
    rw [← adjoint_inner_right, ← star_eq_adjoint, ← mul_apply_eq_comp, hσσ]
    split_ifs <;> simp
  have hEinf : ¬FiniteDimensional ℂ E := fun _ ↦ by
    have hli : LinearIndependent ℂ fun n ↦ (⟨σ n (p x), hσE n⟩ : E) :=
      linearIndependent_of_ne_zero_of_inner_eq_zero (𝕜 := ℂ)
        (fun n h ↦ hx ((inner_self_eq_zero (𝕜 := ℂ)).1 (by
          have := hσi n n
          rw [show σ n (p x) = 0 from congrArg Subtype.val h, inner_zero_left, ite_eq_left rfl]
            at this
          exact this.symm)))
        fun m n hmn ↦ (hσi m n).trans (ite_eq_right hmn)
    exact not_finite_iff_infinite.2 inferInstance hli.finite
  -- so there is an isometry of `K₁` onto it
  have := UniformSpace.secondCountable_of_separable H
  have : SecondCountableTopology K₁ :=
    (W.symm.toLinearIsometry.comp ι).isometry.isEmbedding.secondCountableTopology
  obtain ⟨e⟩ := exists_hilbertBasis_nat ℂ E hEinf
  obtain ⟨e₁⟩ := exists_hilbertBasis_nat ℂ K₁ fun _ ↦ hEinf inferInstance
  let τ : K₁ →ₗᵢ[ℂ] K₁ := E.subtypeₗᵢ.comp (e₁.repr.trans e.repr.symm).toLinearIsometry
  have hτ : star τ.toContinuousLinearMap * τ.toContinuousLinearMap = 1 := τ.adjoint_comp_self
  have hpτ : p * τ.toContinuousLinearMap = τ.toContinuousLinearMap :=
    ContinuousLinearMap.ext fun x ↦ hE.1 (Subtype.prop _)
  refine ⟨φ.symm (HilbertTensor.map τ.toContinuousLinearMap 1),
    (hW _).2 ⟨_, φ.apply_symm_apply _⟩, ?_, EquivLike.injective φ ?_⟩
  · rw [← map_star, ← map_mul, HilbertTensor.star_map, HilbertTensor.map_mul_map, hτ, star_one,
      one_mul, HilbertTensor.map_one, map_one]
  · rw [map_mul, φ.apply_symm_apply, hp, HilbertTensor.map_mul_map, hpτ, one_mul]

/-! ### The charged isometry -/

/-- Let `G` be a finite symmetry group of a local Möbius-covariant net with the split property.
Every arc algebra contains an isometry `ψ` whose translates `u * ψ * star u` have mutually
orthogonal ranges: `star ψ * (u * ψ * star u) = 0` for `u ≠ 1` in `G`.
`module: charged-isometries.exists` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_charged_isometry {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) (I : ProperArc) :
    ∃ ψ ∈ A.algebras I, star ψ * ψ = 1 ∧ ∀ u ∈ G, u ≠ 1 →
      star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0 := by
  classical
  have := Fintype.ofFinite G
  by_cases hG₁ : ∀ u ∈ G, u = 1
  · exact ⟨1, one_mem _, by simp, fun u hu h ↦ absurd (hG₁ u hu) h⟩
  push Not at hG₁
  obtain ⟨w, hw, hw₁⟩ := hG₁
  obtain ⟨a, b, hab, hI⟩ := I.exists_ofIoo_compactlyInside
  have ham : a < (a + b) / 2 := by linarith
  have hmb : (a + b) / 2 < b := by linarith
  have hcard : 0 < (Nat.card G : ℝ) := Nat.cast_pos.2 Nat.card_pos
  -- a projection that is moved far away by all `u ≠ 1`, corrected to orthogonal translates
  obtain ⟨f, hfA, hf, hf₀, hfG⟩ := hG.exists_isStarProjection_norm_lt hs (inv_pos.2 hcard)
    (Finset.univ.erase (1 : G)) (by simp) a _ ham
  obtain ⟨ψ, hψA, hψf, hψG⟩ := VonNeumannAlgebra.exists_orthogonal_translates _ G
    (fun u hu ↦ hG.conj_mem u hu _) hfA hf fun u hu hu₁ ↦ by
      have := hfG ⟨u, hu⟩ (by simpa using hu₁)
      rw [Unitary.conjStarAlgAut_apply] at this
      rw [← mul_inv_cancel₀ hcard.ne']
      exact mul_lt_mul_of_pos_left this hcard
  -- infinite rank
  obtain ⟨s, hsA, hss, -⟩ := CircleNet.HasSplitProperty.exists_isometries A.toCircleNet hs
    (fun J ↦ (hG.exists_conj_ne hw hw₁ J).imp fun x hx ↦ ⟨hx.1, fun z hz ↦ hx.2 (by
      rw [hz, mul_smul_comm, mul_one, smul_mul_assoc, Unitary.mul_star_self_of_mem w.2])⟩)
    (.ofIoo _ b hmb)
  obtain ⟨F, hF, hJF, hFI⟩ := hs _ _ hI
  obtain ⟨t, htF, ht₁, hft⟩ := exists_isometry_mul_eq hF
    (hJF (A.algebras.monotone (ofIoo_le_ofIoo ham hab le_rfl hmb.le) hfA)) hf hf₀
    (fun n ↦ hJF (A.algebras.monotone (ofIoo_le_ofIoo hmb hab ham.le le_rfl) (hsA n))) hss
    fun n ↦ A.locality (disjoint_ofIoo ham hmb le_rfl) f hfA (s n) (hsA n)
  refine ⟨ψ * t, mul_mem (hFI (hJF (A.algebras.monotone (ofIoo_le_ofIoo ham hab le_rfl hmb.le)
    hψA))) (hFI htF), ?_, fun u hu hu₁ ↦ ?_⟩
  · rw [star_mul, mul_assoc, ← mul_assoc _ ψ, hψf, hft, ht₁]
  · have h := hψG u hu hu₁
    simp only [← Unitary.conjStarAlgAut_apply (S := ℂ)] at h ⊢
    rw [map_mul, star_mul, mul_assoc, ← mul_assoc _ _ (Unitary.conjStarAlgAut ℂ _ u t), h,
      zero_mul, mul_zero]

/-! ### Two consequences -/

/-- The isometries `u * ψ` have mutually orthogonal ranges. -/
private theorem star_mul_mul_mul_eq_ite {G : Subgroup (unitary (H →L[ℂ] H))} [DecidableEq G]
    {ψ : H →L[ℂ] H} (h₁ : star ψ * ψ = 1)
    (h₂ : ∀ u ∈ G, u ≠ 1 → star ψ * ((u : H →L[ℂ] H) * ψ * star (u : H →L[ℂ] H)) = 0) (v u : G) :
    star ((v : unitary (H →L[ℂ] H)) * ψ) * ((u : unitary (H →L[ℂ] H)) * ψ : H →L[ℂ] H) =
      if v = u then 1 else 0 := by
  split_ifs with h
  · rw [h, star_mul, mul_assoc, ← mul_assoc (star _) _ ψ, Unitary.star_mul_self_of_mem u.1.2,
      one_mul, h₁]
  · have h₃ := h₂ (v⁻¹ * u : G) (v⁻¹ * u).2 fun h' ↦
      h (inv_mul_eq_one.1 (Subtype.ext h' : v⁻¹ * u = 1))
    have h₄ : (((v⁻¹ * u : G) : unitary (H →L[ℂ] H)) : H →L[ℂ] H) =
        star ((v : unitary (H →L[ℂ] H)) : H →L[ℂ] H) * (u : unitary (H →L[ℂ] H)) := rfl
    have h₅ := congr($h₃ * (((v⁻¹ * u : G) : unitary (H →L[ℂ] H)) : H →L[ℂ] H))
    rw [mul_assoc, mul_assoc _ (star _) _, Unitary.star_mul_self_of_mem (v⁻¹ * u).1.2, mul_one,
      zero_mul, h₄] at h₅
    rw [star_mul, mul_assoc, ← h₅, mul_assoc]

/-- Let `j` be an isometry onto the vectors that are invariant under a finite symmetry group `G` of
a local Möbius-covariant net with the split property. For every arc there is an isometry `S` of the
whole space into the space of invariant vectors that intertwines every operator that commutes with
the algebra of the arc and with `G`. `module: charged-isometries.absorb` -/
theorem LocalMobiusNet.IsSymmetryGroup.exists_isometry_to_fixed {H K : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))} {j : K →ₗᵢ[ℂ] H}
    [TopologicalSpace.SeparableSpace H] [Finite G] (hG : A.IsSymmetryGroup G)
    (hs : A.toCircleNet.HasSplitProperty)
    (hj : range j = {ξ | ∀ u ∈ G, (u : H →L[ℂ] H) ξ = ξ}) (I : ProperArc) :
    ∃ S : H →ₗᵢ[ℂ] K, ∀ b ∈ (A.algebras I).commutant, (∀ u ∈ G, Commute b (u : H →L[ℂ] H)) →
      ∀ ξ, j (S (b ξ)) = b (j (S ξ)) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨ψ, hψ, h₁, h₂⟩ := hG.exists_charged_isometry hs I
  let Q : H →L[ℂ] H := ∑ u : G, (u : unitary (H →L[ℂ] H)) * ψ
  have hQ : star Q * Q = (Fintype.card G : ℂ) • 1 := by
    simp only [Q, star_sum, Finset.sum_mul_sum, star_mul_mul_mul_eq_ite h₁ h₂, Finset.sum_ite_eq,
      Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ, Nat.cast_smul_eq_nsmul]
  have hcard : 0 < (Fintype.card G : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let c : ℝ := (√(Fintype.card G))⁻¹
  have hc : c * c * Fintype.card G = 1 := by
    rw [← mul_inv, Real.mul_self_sqrt hcard.le, inv_mul_cancel₀ hcard.ne']
  let R : H →L[ℂ] H := (c : ℂ) • Q
  have hR : star R * R = 1 := by
    rw [star_smul, smul_mul_smul_comm, hQ, smul_smul, RCLike.star_def, Complex.conj_ofReal]
    rw [show (c : ℂ) * c * Fintype.card G = 1 by exact_mod_cast congrArg (Complex.ofReal) hc,
      one_smul]
  have hRn (ξ : H) : ‖R ξ‖ = ‖ξ‖ := by
    have : (‖R ξ‖ : ℝ) ^ 2 = ‖ξ‖ ^ 2 := by
      rw [← inner_self_eq_norm_sq (𝕜 := ℂ), ← adjoint_inner_right, ← star_eq_adjoint,
        ← mul_apply_eq_comp, hR, one_apply_eq_self, inner_self_eq_norm_sq]
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 this
  have hRj (ξ : H) : R ξ ∈ LinearMap.range j.toLinearMap := by
    change R ξ ∈ range j
    rw [hj]
    intro u hu
    have : (u : H →L[ℂ] H) * Q = Q := by
      rw [Finset.mul_sum]
      exact Fintype.sum_equiv (Equiv.mulLeft (⟨u, hu⟩ : G)) _ _ fun v ↦ (mul_assoc _ _ _).symm
    rw [← mul_apply_eq_comp, mul_smul_comm, this]
  let S : H →ₗᵢ[ℂ] K := j.equivRange.symm.toLinearIsometry.comp
    ⟨R.toLinearMap.codRestrict _ hRj, hRn⟩
  have hS (ξ : H) : j (S ξ) = R ξ :=
    congrArg Subtype.val (j.equivRange.apply_symm_apply ⟨R ξ, hRj ξ⟩)
  refine ⟨S, fun b hb hbG ξ ↦ ?_⟩
  have hbR : R * b = b * R := by
    simp only [R, Q, smul_mul_assoc, mul_smul_comm, Finset.sum_mul, Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun u _ ↦ ?_)
    rw [mul_assoc, VonNeumannAlgebra.mem_commutant_iff.1 hb ψ hψ, ← mul_assoc, ← mul_assoc,
      (hbG u u.2).eq]
  rw [hS, hS]
  exact congr($hbR ξ)

/-- The members of a finite symmetry group of a local Möbius-covariant net with the split property
are linearly independent operators. `module: charged-isometries.independent` -/
theorem LocalMobiusNet.IsSymmetryGroup.linearIndependent {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : LocalMobiusNet H} {G : Subgroup (unitary (H →L[ℂ] H))}
    [TopologicalSpace.SeparableSpace H]
    [Finite G] (hG : A.IsSymmetryGroup G) (hs : A.toCircleNet.HasSplitProperty) :
    LinearIndependent ℂ fun u : G ↦ ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H) := by
  classical
  have := Fintype.ofFinite G
  obtain ⟨ψ, -, h₁, h₂⟩ := hG.exists_charged_isometry hs (Classical.arbitrary _)
  refine Fintype.linearIndependent_iff.2 fun c hc v ↦ ?_
  have h : star ((v : unitary (H →L[ℂ] H)) * ψ) *
      ((∑ u : G, c u • ((u : unitary (H →L[ℂ] H)) : H →L[ℂ] H)) * ψ) = c v • 1 := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      star_mul_mul_mul_eq_ite h₁ h₂, smul_ite, smul_zero, Finset.sum_ite_eq, Finset.mem_univ,
      ite_true]
  rw [hc, zero_mul, mul_zero] at h
  have h₃ : c v • A.vacuum = 0 := congr($h.symm A.vacuum)
  refine (smul_eq_zero.1 h₃).resolve_right fun h₀ ↦ ?_
  have := A.vacuum_norm
  rw [h₀, norm_zero] at this
  exact zero_ne_one this

end CftAnyons
