/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.HilbertTensor
public import CftAnyons.Defs.LocalRigidity
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.ForMathlib.StrongConvergenceSpan
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.NormalRepresentation
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # A net with a type I factor on one bounded arc has local rigidity

Let one bounded arc `I₀` of a Haag dual, strongly additive and inner continuous net have the algebra
`U (B(E) ⊗ 1) U*`. A locally normal representation `σ` of the bounded arcs that is the identity on
the arcs disjoint from `I₀` maps the algebra of `I₀` into itself. So it gives a normal
representation of `B(E)` on `E`, which contains the identity representation. The isometry lies in
the algebra of `I₀` and intertwines `σ` with the identity on every bounded arc.

The localised endomorphism and the conjugates are the identity map. So local rigidity by itself
tests nothing about type III. For nets with the three properties it is equivalent to charge
cancellation (module `rigidity-from-charge-cancellation`, not used here), so for them charge
cancellation tests nothing about type III either. The result is no evidence for the north star,
the uniform inverse theorem. -/

public section

open Set Filter Topology ContinuousLinearMap
open scoped CftAnyons.HilbertTensor InnerProduct OnePoint

namespace CftAnyons

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-! ### The amplification of the operators on the first factor -/

section amplification

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]

/-- The star homomorphism `a ↦ U (a ⊗ 1) U*`. -/
private noncomputable def leftHom (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) : (E →L[ℂ] E) →⋆ₐ[ℂ] (H →L[ℂ] H) :=
  (StarAlgHom.ofClass U.conjStarAlgEquiv).comp
    { toFun := fun a ↦ HilbertTensor.map a 1
      map_zero' := HilbertTensor.ext_tmul fun x y ↦ by simp
      map_one' := HilbertTensor.map_one
      map_add' := fun a b ↦ HilbertTensor.ext_tmul fun x y ↦ by simp
      map_mul' := fun a b ↦ HilbertTensor.ext_tmul fun x y ↦ by simp
      commutes' := fun c ↦ HilbertTensor.ext_tmul fun x y ↦ by
        simp [Algebra.algebraMap_eq_smul_one]
      map_star' := fun a ↦ by simp }

private theorem leftHom_apply (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) (a : E →L[ℂ] E) :
    leftHom U a = U.conjStarAlgEquiv (HilbertTensor.map a 1) := rfl

private theorem leftHom_tmul (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) (a : E →L[ℂ] E) (x : E) (y : F) :
    leftHom U a (U (HilbertTensor.tmul x y)) = U (HilbertTensor.tmul (a x) y) := by
  simp [leftHom_apply]

private theorem isNormalOn_leftHom (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) : IsNormalOn univ (leftHom U) := by
  intro r X hX
  let B : Set (E →Lₚₜ[ℂ] E) := {Y | (show E →L[ℂ] E from Y) ∈ univ ∧
    ‖(show E →L[ℂ] E from Y)‖ ≤ r}
  let toOp : (E →Lₚₜ[ℂ] E) → (E →L[ℂ] E) := fun Y ↦ Y
  refine PointwiseConvergenceCLM.tendsto_iff_forall_tendsto.mpr fun z ↦ ?_
  change Tendsto (fun Y ↦ leftHom U (toOp Y) z) (𝓝[B] X) (𝓝 (leftHom U (toOp X) z))
  have hd : Dense (Submodule.span ℂ (U '' {z : E ⊗̂ F | ∃ x y, HilbertTensor.tmul x y = z}) :
      Set H) := by
    have := HilbertTensor.dense_span_tmul (E := E) (F := F)
    have h := U.surjective.denseRange.dense_image U.continuous this
    exact (congrArg (fun p : Submodule ℂ H ↦ (p : Set H))
      (Submodule.map_span U.toLinearEquiv.toLinearMap _)) ▸ h
  refine ContinuousLinearMap.tendsto_apply_of_bounded_of_dense_span hd
    (C := 2 * r) (by linarith [hX.2, norm_nonneg (toOp X)]) ?_ ?_ z
  · filter_upwards [show ∀ᶠ Y in 𝓝[B] X, Y ∈ B from self_mem_nhdsWithin] with Y hY
    rw [← map_sub]
    exact (NonUnitalStarAlgHom.norm_apply_le (leftHom U) (toOp Y - toOp X)).trans
      ((norm_sub_le (toOp Y) (toOp X)).trans (by linarith [hY.2, hX.2]))
  · rintro _ ⟨_, ⟨x, y, rfl⟩, rfl⟩
    simp only [leftHom_tmul]
    have hY : Tendsto (fun Y : E →Lₚₜ[ℂ] E ↦ toOp Y x) (𝓝[B] X) (𝓝 (toOp X x)) :=
      (continuous_eval_const x).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    exact ((U.continuous.comp (HilbertTensor.tmul.flip y).continuous).tendsto _).comp hY

/-- If `σ` acts on the factor `U (B(E) ⊗ 1) U*` as a normal unital star homomorphism of the factor
into itself, the factor contains an isometry that intertwines it with the identity. -/
private theorem exists_isometry_mem_leftFactor [Nontrivial H] (U : E ⊗̂ F ≃ₗᵢ[ℂ] H)
    {M : VonNeumannAlgebra H} (hM : (M : Set (H →L[ℂ] H)) = range (leftHom U))
    {σ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hone : σ 1 = 1)
    (hadd : ∀ a ∈ M, ∀ b ∈ M, σ (a + b) = σ a + σ b)
    (hsmul : ∀ z : ℂ, ∀ a ∈ M, σ (z • a) = z • σ a)
    (hmul : ∀ a ∈ M, ∀ b ∈ M, σ (a * b) = σ a * σ b)
    (hstar : ∀ a ∈ M, σ (star a) = star (σ a))
    (hσ : IsNormalOn (M : Set (H →L[ℂ] H)) σ) (hmaps : ∀ a ∈ M, σ a ∈ M) :
    ∃ s ∈ M, star s * s = 1 ∧ ∀ b ∈ M, σ b * s = s * b := by
  have hEF : Nontrivial (E ⊗̂ F) := U.toEquiv.nontrivial
  have hne : ∃ (x : E) (y : F), HilbertTensor.tmul x y ≠ 0 := by
    by_contra! h
    have h₀ : ContinuousLinearMap.id ℂ (E ⊗̂ F) = 0 :=
      HilbertTensor.ext_tmul fun x y ↦ by simp [h x y]
    obtain ⟨z, hz⟩ := exists_ne (0 : E ⊗̂ F)
    exact hz (congrArg (· z) h₀)
  obtain ⟨x₀, y₀, hxy⟩ := hne
  have hE : Nontrivial E := ⟨x₀, 0, fun h ↦ hxy (by simp [h])⟩
  have hF : Nontrivial F := ⟨y₀, 0, fun h ↦ hxy (by simp [h])⟩
  obtain ⟨y, hy⟩ := exists_norm_eq F zero_le_one
  let j : E →L[ℂ] H := (U : E ⊗̂ F →L[ℂ] H) ∘L HilbertTensor.tmul.flip y
  have hj (a : E →L[ℂ] E) : leftHom U a ∘L j = j ∘L a := by
    ext x
    exact leftHom_tmul U a x y
  have hjj : j† ∘L j = 1 := by
    refine j.isometry_iff_adjoint_comp_self.1 (AddMonoidHomClass.isometry_of_norm j fun x ↦ ?_)
    change ‖U (HilbertTensor.tmul x y)‖ = _
    simp [hy]
  have hmem (a : E →L[ℂ] E) : leftHom U a ∈ M := by
    rw [← SetLike.mem_coe, hM]
    exact mem_range_self a
  have hcut (a : E →L[ℂ] E) : j† ∘L leftHom U a ∘L j = a := by
    rw [hj, ← comp_assoc, hjj]
    exact one_mul a
  have hinj : Function.Injective (leftHom U) := fun a b h ↦ by rw [← hcut a, h, hcut]
  let φ₀ (a : E →L[ℂ] E) : E →L[ℂ] E := j† ∘L σ (leftHom U a) ∘L j
  have hφ (a : E →L[ℂ] E) : leftHom U (φ₀ a) = σ (leftHom U a) := by
    obtain ⟨b, hb⟩ : σ (leftHom U a) ∈ range (leftHom U) := hM ▸ hmaps _ (hmem a)
    rw [show φ₀ a = b by simp only [φ₀, ← hb, hcut], hb]
  let φ : (E →L[ℂ] E) →⋆ₐ[ℂ] (E →L[ℂ] E) :=
    { toFun := φ₀
      map_one' := hinj (by rw [hφ, map_one, hone])
      map_zero' := hinj (by
        rw [hφ, map_zero]
        simpa using hsmul 0 1 (one_mem M))
      map_add' := fun a b ↦ hinj (by
        rw [hφ, map_add, map_add, hadd _ (hmem a) _ (hmem b), hφ, hφ])
      map_mul' := fun a b ↦ hinj (by
        rw [hφ, map_mul, map_mul, hmul _ (hmem a) _ (hmem b), hφ, hφ])
      commutes' := fun z ↦ hinj (by
        rw [hφ, Algebra.algebraMap_eq_smul_one, map_smul, map_one, hsmul z 1 (one_mem M), hone])
      map_star' := fun a ↦ hinj (by rw [hφ, map_star, map_star, hstar _ (hmem a), hφ]) }
  have hφn : IsNormalOn univ φ :=
    (hσ.comp (isNormalOn_leftHom U) fun r ↦ ⟨r, fun X _ hX ↦
      ⟨hmem X, (NonUnitalStarAlgHom.norm_apply_le (leftHom U) X).trans hX⟩⟩).comp_clm (j†) j
  obtain ⟨t, ht, hti⟩ := hφn.exists_isometry
  refine ⟨leftHom U t, hmem t, ?_, fun b hb ↦ ?_⟩
  · rw [← map_star, ← map_mul]
    exact (congrArg (leftHom U) ht).trans (map_one _)
  · obtain ⟨a, rfl⟩ : b ∈ range (leftHom U) := hM ▸ hb
    rw [← hφ, ← map_mul, ← map_mul]
    exact congrArg (leftHom U) (hti a)

end amplification

namespace CircleNet

variable {A : CircleNet H}

/-- Line duality: an operator that commutes with the algebras of the bounded arcs disjoint from the
arc `I₀` lies in the algebra of `I₀`. -/
private theorem mem_algebras_of_commute (hH : A.IsHaagDual) (hs : A.IsStronglyAdditive)
    (hi : A.IsInnerContinuous) {I₀ : ProperArc} {T : H →L[ℂ] H}
    (hT : ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I₀ →
      ∀ b ∈ A.algebras J, b * T = T * b) : T ∈ A.algebras I₀ := by
  rw [← ProperArc.compl_compl I₀, hH, VonNeumannAlgebra.mem_commutant_iff]
  suffices h : (A.algebras I₀.compl : Set (H →L[ℂ] H)) ⊆ centralizer {T} from
    fun b hb ↦ (h hb T rfl).symm
  have hgen {S : Set (H →L[ℂ] H)} (hS : S ⊆ centralizer {T}) :
      centralizer (centralizer S) ⊆ centralizer {T} := by
    simpa only [centralizer_centralizer_centralizer] using
      centralizer_subset (centralizer_subset hS)
  rw [hs.generated_off_finite I₀.compl (finite_singleton ∞)]
  refine hgen (iUnion_subset fun I ↦ ?_)
  rw [hi I.1]
  refine hgen (iUnion₂_subset fun J hJ b hb t ht ↦ ?_)
  obtain rfl : t = T := ht
  refine (hT J (fun h ↦ disjoint_singleton_right.1 I.2.2 (hJ h)) ?_ b hb).symm
  exact I₀.disjoint_compl.symm.mono_left ((subset_closure.trans hJ).trans I.2.1)

/-- An isometry that intertwines a locally normal representation with the identity on the arcs off a
finite set of points does so on the whole arc. The relation is not symmetric under adjoints, so it
is written as two equalities of representations: of `σ` with its conjugate by the reflection
`1 - 2 s s*`, and of `s* σ(·) s` with the identity. -/
private theorem intertwine_of_finite (hs : A.IsStronglyAdditive) (J : ProperArc)
    {P : Set (OnePoint ℝ)} (hP : P.Finite) {σ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hσ : A.IsLocallyNormalRep {J} σ) {s : H →L[ℂ] H} (hss : star s * s = 1)
    (h : ∀ I : ProperArc, I ≤ J → Disjoint (I : Set (OnePoint ℝ)) P →
      ∀ b ∈ A.algebras I, σ b * s = s * b) : ∀ b ∈ A.algebras J, σ b * s = s * b := by
  set f := s * star s with hf
  have hfs : f * s = s := by rw [hf, mul_assoc, hss, mul_one]
  have hsf : star s * f = star s := by rw [hf, ← mul_assoc, hss, one_mul]
  have hff : f * f = f := by rw [hf, ← mul_assoc, mul_assoc s, hss, mul_one]
  have hfstar : star f = f := by rw [hf, star_mul, star_star]
  have hwstar : star (1 - (2 : ℂ) • f) = 1 - (2 : ℂ) • f := by simp [hfstar]
  have hww : (1 - (2 : ℂ) • f) * (1 - (2 : ℂ) • f) = 1 := by
    simp only [sub_mul, mul_sub, one_mul, mul_one, smul_mul_smul_comm, hff]
    module
  let w : unitary (H →L[ℂ] H) :=
    ⟨1 - (2 : ℂ) • f, Unitary.mem_iff.2 ⟨by rw [hwstar, hww], by rw [hwstar, hww]⟩⟩
  -- `f` commutes with the image of the algebra of `J`.
  have hcomm₀ (I : ProperArc) (hI : I ≤ J) (hd : Disjoint (I : Set (OnePoint ℝ)) P)
      (b : H →L[ℂ] H) (hb : b ∈ A.algebras I) : σ b * f = f * σ b := by
    have h₁ := congrArg star (h I hI hd _ (star_mem hb))
    rw [star_mul, star_mul, star_star, hσ.map_star J rfl b (A.algebras.monotone hI hb),
      star_star] at h₁
    rw [hf, ← mul_assoc, h I hI hd b hb, mul_assoc, mul_assoc, h₁]
  have hcomm (b : H →L[ℂ] H) (hb : b ∈ A.algebras J) : σ b * f = f * σ b := by
    have h₁ := hs.eqOn_of_finite J hP (hσ.conj w) hσ (fun I hI hd b hb ↦ by
      have h₂ := hcomm₀ I hI hd b hb
      change (1 - (2 : ℂ) • f) * σ b * star (1 - (2 : ℂ) • f) = σ b
      rw [hwstar, sub_mul, one_mul, smul_mul_assoc, ← h₂, ← mul_smul_comm, ← mul_one_sub,
        mul_assoc, hww, mul_one]) hb
    change (1 - (2 : ℂ) • f) * σ b * star (1 - (2 : ℂ) • f) = σ b at h₁
    have h₂ := congrArg (· * (1 - (2 : ℂ) • f)) h₁
    simp only [hwstar, mul_assoc, hww, mul_one] at h₂
    rw [sub_mul, one_mul, mul_sub, mul_one, smul_mul_assoc, mul_smul_comm, sub_right_inj] at h₂
    exact (smul_right_injective _ (two_ne_zero (α := ℂ)) h₂).symm
  -- The compression to the range of `s` is a representation, equal to the identity.
  have hψ : A.IsLocallyNormalRep {J} (fun b ↦ star s * σ b * s) :=
    { map_one := by rw [hσ.map_one, mul_one, hss]
      map_add := fun I hI a ha b hb ↦ by rw [hσ.map_add I hI a ha b hb, mul_add, add_mul]
      map_smul := fun I hI z a ha ↦ by
        rw [hσ.map_smul I hI z a ha, mul_smul_comm, smul_mul_assoc]
      map_mul := by
        rintro _ rfl a ha b hb
        calc star s * σ (a * b) * s = star s * f * (σ a * σ b) * s := by
              rw [hsf, hσ.map_mul _ rfl a ha b hb]
          _ = star s * (f * σ a) * σ b * s := by simp only [mul_assoc]
          _ = star s * (σ a * f) * σ b * s := by rw [hcomm a ha]
          _ = _ := by simp only [hf, mul_assoc]
      map_star := fun I hI a ha ↦ by
        rw [hσ.map_star I hI a ha, star_mul, star_mul, star_star, mul_assoc]
      normal := fun I hI ↦ (hσ.normal I hI).mul _ _ }
  intro b hb
  have h₁ : star s * σ b * s = b :=
    hs.eqOn_of_finite J hP hψ (A.isLocallyNormalRep_id {J}) (fun I hI hd b hb ↦ by
      change star s * σ b * s = b
      rw [mul_assoc, h I hI hd b hb, ← mul_assoc, hss, one_mul]) hb
  calc σ b * s = σ b * f * s := by rw [mul_assoc, hfs]
    _ = s * (star s * σ b * s) := by rw [hcomm b hb, hf]; simp only [mul_assoc]
    _ = s * b := by rw [h₁]

/-- An arc in a bounded arc that avoids the two end points of a bounded arc `I₀` lies in `I₀` or is
disjoint from it. -/
private theorem exists_finite_cut {I₀ : ProperArc} (h₀ : I₀.IsBounded) :
    ∃ P : Set (OnePoint ℝ), P.Finite ∧ ∀ I : ProperArc, I.IsBounded →
      Disjoint (I : Set (OnePoint ℝ)) P → I ≤ I₀ ∨ Disjoint (I : Set (OnePoint ℝ)) I₀ := by
  obtain ⟨p, q, hpq, rfl⟩ := h₀.eq_ofIoo
  refine ⟨{(p : OnePoint ℝ), (q : OnePoint ℝ)}, toFinite _, fun I hI hd ↦ ?_⟩
  obtain ⟨c, d, hcd, rfl⟩ := hI.eq_ofIoo
  rw [ProperArc.coe_ofIoo] at hd
  have hp : p ∉ Ioo c d := fun h ↦ disjoint_left.1 hd (mem_image_of_mem _ h) (by simp)
  have hq : q ∉ Ioo c d := fun h ↦ disjoint_left.1 hd (mem_image_of_mem _ h) (by simp)
  by_cases h : d ≤ p ∨ q ≤ c
  · right
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective,
      Set.disjoint_left]
    rintro x ⟨h₁, h₂⟩ ⟨h₃, h₄⟩
    rcases h with h | h <;> linarith
  · left
    push Not at h
    change (ProperArc.ofIoo c d hcd : Set (OnePoint ℝ)) ⊆ (ProperArc.ofIoo p q hpq :)
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
    exact image_mono (Ioo_subset_Ioo (not_lt.1 fun h' ↦ hp ⟨h', h.1⟩)
      (not_lt.1 fun h' ↦ hq ⟨h.2, h'⟩))

/-- **A net with a type I factor on one bounded arc has local rigidity.** Let `A` be Haag dual,
strongly additive and inner continuous, and let the algebra of one bounded arc be `U (B(E) ⊗ 1)
U*`. Then `A` has local rigidity. The localised endomorphism and all conjugates are the identity
map, so local rigidity by itself tests nothing about type III. For such nets it is equivalent to
charge cancellation (module `rigidity-from-charge-cancellation`), which then tests nothing about
type III either. The result is no evidence for the north star, the uniform inverse theorem.
`module: type-one-rigidity.main` -/
theorem IsHaagDual.hasLocalRigidity_of_leftFactor {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} (hH : A.IsHaagDual)
    (hs : A.IsStronglyAdditive) (hi : A.IsInnerContinuous) {E F : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [CompleteSpace E] [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] (I₀ : ProperArc) (h₀ : I₀.IsBounded) (U : E ⊗̂ F ≃ₗᵢ[ℂ] H)
    (hU : (A.algebras I₀ : Set (H →L[ℂ] H)) =
      range fun a ↦ U.conjStarAlgEquiv (HilbertTensor.map a 1)) : A.HasLocalRigidity := by
  intro π hπ hcrit
  obtain ⟨V, hV, hVπ⟩ := hcrit I₀ h₀
  have hVV : star V * V = 1 := Unitary.star_mul_self_of_mem hV
  let σ (a : H →L[ℂ] H) := star V * π a * V
  have hσ : A.IsLocallyNormalRep {J | J.IsBounded} σ := by
    simpa [σ] using hπ.conj ⟨star V, Unitary.star_mem hV⟩
  have hloc (J : ProperArc) (hJ : J.IsBounded) (hd : Disjoint (J : Set (OnePoint ℝ)) I₀)
      (a : H →L[ℂ] H) (ha : a ∈ A.algebras J) : σ a = a := by
    simp only [σ, hVπ J hJ hd a ha, mul_assoc, hVV, mul_one]
    rw [← mul_assoc, hVV, one_mul]
  have hmaps (a : H →L[ℂ] H) (ha : a ∈ A.algebras I₀) : σ a ∈ A.algebras I₀ := by
    refine mem_algebras_of_commute hH hs hi fun J hJ hd b hb ↦ ?_
    obtain ⟨K, hK, hIK, hJK⟩ := ProperArc.exists_bounded_superarc h₀ hJ
    have haK := A.algebras.monotone hIK ha
    have hbK := A.algebras.monotone hJK hb
    have h₁ := hσ.map_mul K hK b hbK a haK
    rw [(A.locality hd b hb a ha).eq, hσ.map_mul K hK a haK b hbK, hloc J hJ hd b hb] at h₁
    exact h₁.symm
  have : Nontrivial H := ⟨A.vacuum, 0, fun h ↦ by simpa [h] using A.vacuum_norm⟩
  obtain ⟨s, hsM, hss, hsσ⟩ := exists_isometry_mem_leftFactor U hU hσ.map_one
    (hσ.map_add I₀ h₀) (hσ.map_smul I₀ h₀) (hσ.map_mul I₀ h₀) (hσ.map_star I₀ h₀)
    (hσ.normal I₀ h₀) hmaps
  obtain ⟨P, hP, hcut⟩ := exists_finite_cut h₀
  have hall (J : ProperArc) (hJ : J.IsBounded) : ∀ b ∈ A.algebras J, σ b * s = s * b := by
    refine intertwine_of_finite hs J hP (hσ.mono (singleton_subset_iff.2 hJ)) hss
      fun I hI hd b hb ↦ ?_
    have hIb : I.IsBounded := fun h ↦ hJ (closure_mono hI h)
    rcases hcut I hIb hd with h | h
    · exact hsσ b (A.algebras.monotone h hb)
    · rw [hloc I hIb h b hb]
      exact (A.locality h b hb s hsM).eq
  refine ⟨id, I₀, V * s, A.isLocalisedIn_id I₀ h₀, A.isTransportable_id, ?_, fun J hJ a ha ↦ ?_,
    fun C hC ↦ ⟨id, 1, A.isLocalisedIn_id C hC, A.isTransportable_id, by simp, by simp⟩⟩
  · rw [star_mul, mul_assoc, ← mul_assoc (star V), hVV, one_mul, hss]
  · have h := congrArg (V * ·) (hall J hJ a ha)
    simp only [σ, ← mul_assoc, Unitary.mul_star_self_of_mem hV, one_mul] at h
    simpa only [mul_assoc, id_eq] using h

end CircleNet

end CftAnyons
