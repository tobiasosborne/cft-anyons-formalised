/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TwoCopyTransition
import CftAnyons.ForMathlib.InvariantClosureProjection
import CftAnyons.ForMathlib.PositiveRealSubspace
import CftAnyons.ForMathlib.SelfAdjointParts
import CftAnyons.Results.Nets.RealCommutantCriterion

/-!
# The commutant of a tensor product of von Neumann algebras

Tomita's commutation theorem: the commutant of the von Neumann tensor product of `M` and `N` is the
tensor product of the commutants. The algebras and the Hilbert spaces are arbitrary. The proof uses
real subspaces of self-adjoint parts at a vector, in the manner of Rieffel and Van Daele. No vector
has to be cyclic, because the projections onto the closed orbits lie in the commutants.
-/

@[expose] public section

open Complex ContinuousLinearMap

namespace CftAnyons

open scoped HilbertTensor
open HilbertTensor (tmul)

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### One factor -/

/-- The closure of the orbit `M ω`. -/
private noncomputable abbrev orbit (M : VonNeumannAlgebra H) (ω : H) : Submodule ℂ H :=
  (M.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H ω).toLinearMap).topologicalClosure

private theorem apply_mem_orbit {M : VonNeumannAlgebra H} {a : H →L[ℂ] H} (ha : a ∈ M) (ω : H) :
    a ω ∈ orbit M ω :=
  Submodule.le_topologicalClosure _ ⟨a, ha, rfl⟩

private theorem self_mem_orbit (M : VonNeumannAlgebra H) (ω : H) : ω ∈ orbit M ω :=
  apply_mem_orbit (one_mem M) ω

/-- The projection onto the closed orbit lies in the commutant. -/
private theorem starProjection_orbit_mem (M : VonNeumannAlgebra H) (ω : H) :
    (orbit M ω).starProjection ∈ M.commutant := by
  let U : Submodule ℂ H := M.toStarSubalgebra.toSubalgebra.toSubmodule.map
    (ContinuousLinearMap.apply ℂ H ω).toLinearMap
  have hinv : ∀ a ∈ M, ∀ v ∈ U, a v ∈ U := by
    rintro a ha _ ⟨b, hb, rfl⟩
    exact ⟨a * b, mul_mem (S := VonNeumannAlgebra H) ha hb, rfl⟩
  exact VonNeumannAlgebra.mem_commutant_iff.mpr fun a ha ↦ ContinuousLinearMap.ext fun v ↦
    (Submodule.starProjection_topologicalClosure_apply_comm (hinv a ha)
      (hinv (star a) (star_mem ha)) v).symm

/-- The vectors of the closed orbit `M ω` that are real orthogonal to `a ω` for all self-adjoint `a`
in `M`. -/
private def realCompl (M : VonNeumannAlgebra H) (ω : H) : Submodule ℝ H where
  carrier := {η | η ∈ orbit M ω ∧ ∀ a ∈ M, IsSelfAdjoint a → (inner ℂ η (a ω)).re = 0}
  add_mem' h h' := ⟨add_mem h.1 h'.1, fun a ha hs ↦ by
    rw [inner_add_left, add_re, h.2 a ha hs, h'.2 a ha hs, add_zero]⟩
  zero_mem' := ⟨zero_mem _, fun a _ _ ↦ by rw [inner_zero_left, zero_re]⟩
  smul_mem' r η h := ⟨(orbit M ω).smul_of_tower_mem r h.1, fun a ha hs ↦ by
    rw [← coe_smul, inner_smul_left, conj_ofReal, re_ofReal_mul, h.2 a ha hs, mul_zero]⟩

private theorem isClosed_realCompl (M : VonNeumannAlgebra H) (ω : H) :
    IsClosed (realCompl M ω : Set H) := by
  change IsClosed ((orbit M ω : Set H) ∩
    {η | ∀ a ∈ M, IsSelfAdjoint a → (inner ℂ η (a ω)).re = 0})
  refine (Submodule.isClosed_topologicalClosure _).inter ?_
  simp only [Set.ofPred_forall]
  exact isClosed_iInter fun a ↦ isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
    isClosed_eq (by fun_prop) continuous_const

/-- A vector `η` with `η` and `i η` in the real complement is zero. -/
private theorem eq_zero_of_mem_realCompl {M : VonNeumannAlgebra H} {ω η : H}
    (h : η ∈ realCompl M ω) (h' : I • η ∈ realCompl M ω) : η = 0 := by
  have hsa : ∀ a ∈ M, IsSelfAdjoint a → inner ℂ η (a ω) = 0 := fun a ha hs ↦
    Complex.ext (h.2 a ha hs) (by simpa [inner_smul_left] using h'.2 a ha hs)
  have hmem : η ∈ (orbit M ω)ᗮ := by
    rw [orbit, Submodule.orthogonal_closure, Submodule.mem_orthogonal']
    rintro _ ⟨a, ha, rfl⟩
    obtain ⟨b, hb, c, hc, hb', hc', rfl⟩ := VonNeumannAlgebra.exists_eq_add_I_smul ha
    change inner ℂ η (b ω + I • c ω) = 0
    rw [inner_add_right, inner_smul_right, hsa b hb hb', hsa c hc hc', mul_zero, add_zero]
  exact inner_self_eq_zero.mp (Submodule.inner_right_of_mem_orthogonal h.1 hmem)

/-- The pairing at one factor: `realCompl M ω` is real orthogonal to every vector of the closed
orbit whose inner products with `c ω`, for self-adjoint `c` in the commutant, are real. -/
private theorem re_inner_eq_zero_of_mem_realCompl {M : VonNeumannAlgebra H} {ω η θ : H}
    (hη : η ∈ realCompl M ω) (hθ : θ ∈ orbit M ω)
    (hθ' : ∀ c ∈ M.commutant, IsSelfAdjoint c → (inner ℂ θ (c ω)).im = 0) :
    (inner ℂ η θ).re = 0 := by
  refine re_inner_eq_zero_of_forall_eq_zero
    (isStarProjection_starProjection (U := orbit M ω))
    (X := {v | ∃ a ∈ M, IsSelfAdjoint a ∧ a ω = v})
    (Y := {w | ∃ c ∈ M.commutant, IsSelfAdjoint c ∧ c ω = w}) ?_ ?_ ?_
    (Submodule.starProjection_eq_self_iff.mpr hη.1) (Submodule.starProjection_eq_self_iff.mpr hθ)
    ?_ ?_
  · rintro _ ⟨a, ha, _, rfl⟩
    exact Submodule.starProjection_eq_self_iff.mpr (apply_mem_orbit ha ω)
  · rintro _ ⟨a, ha, ha', rfl⟩ _ ⟨c, hc, hc', rfl⟩
    exact hc'.im_inner_apply_apply_eq_zero ha'
      (VonNeumannAlgebra.mem_commutant_iff.mp hc a ha).symm ω
  · exact fun ζ hζ hX hY ↦ eq_zero_of_mem_closure_of_forall_inner_eq_zero M
      (Submodule.starProjection_eq_self_iff.mp hζ) (fun a ha ha' ↦ hX _ ⟨a, ha, ha', rfl⟩)
      fun c hc hc' ↦ hY _ ⟨c, hc, hc', rfl⟩
  · rintro _ ⟨a, ha, ha', rfl⟩
    exact hη.2 a ha ha'
  · rintro _ ⟨c, hc, hc', rfl⟩
    exact hθ' c hc hc'

/-! ### Two factors -/

/-- Let `F` be a bounded antilinear operator with adjoint `G`, between the closed orbits `N y` and
`M x`. If `⟪F (b y), a x⟫` is imaginary for self-adjoint `a` in `M` and `b` in `N`, and
`⟪F (d y), c x⟫` is real for self-adjoint `c` and `d` in the commutants, then `F` and `G` vanish. -/
private theorem antilinear_eq_zero {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K} {x : H}
    {y : K} {F : K →L⋆[ℂ] H} {G : H →L⋆[ℂ] K} (hFG : ∀ k h, inner ℂ (F k) h = inner ℂ (G h) k)
    (hF : ∀ k, F k ∈ orbit M x) (hG : ∀ h, G h ∈ orbit N y)
    (h₁ : ∀ a ∈ M, IsSelfAdjoint a → ∀ b ∈ N, IsSelfAdjoint b → (inner ℂ (F (b y)) (a x)).re = 0)
    (h₂ : ∀ c ∈ M.commutant, IsSelfAdjoint c → ∀ d ∈ N.commutant, IsSelfAdjoint d →
      (inner ℂ (F (d y)) (c x)).im = 0) (h : H) : G h = 0 := by
  -- `F` maps the vectors with real tests on the commutant into the real complement
  have hF₁ : ∀ θ ∈ orbit N y, (∀ d ∈ N.commutant, IsSelfAdjoint d → (inner ℂ θ (d y)).im = 0) →
      F θ ∈ realCompl M x := fun θ hθ hθ' ↦ ⟨hF θ, fun a ha ha' ↦ by
    rw [hFG]
    exact re_inner_eq_zero_of_mem_realCompl
      ⟨hG _, fun b hb hb' ↦ hFG (b y) (a x) ▸ h₁ a ha ha' b hb hb'⟩ hθ hθ'⟩
  let A : K →L[ℂ] K := G.comp F
  have hA (k : K) : inner ℂ (A k) k = inner ℂ (F k) (F k) := (hFG k (F k)).symm
  have hA₀ : 0 ≤ A := by
    rw [nonneg_iff_isPositive, isPositive_iff_complex]
    intro k
    rw [hA]
    exact ⟨by simp [inner_self_eq_norm_sq_to_K, ← ofReal_pow], inner_self_nonneg⟩
  -- `i A` maps the real complement into itself, hence so does `A`
  have hIA : ∀ η ∈ realCompl N y, I • A η ∈ realCompl N y := by
    intro η hη
    rw [← map_smul]
    refine ⟨hG _, fun b hb hb' ↦ ?_⟩
    change (inner ℂ (G (F (I • η))) (b y)).re = 0
    rw [← hFG]
    refine re_inner_eq_zero_of_mem_realCompl ⟨hF _, fun a ha ha' ↦ h₁ a ha ha' b hb hb'⟩ (hF _)
      fun c hc hc' ↦ ?_
    have h := re_inner_eq_zero_of_mem_realCompl hη (hG (c x))
      fun d hd hd' ↦ hFG (d y) (c x) ▸ h₂ c hc hc' d hd hd'
    rw [← inner_conj_symm, conj_re] at h
    rw [hFG, inner_smul_right]
    simpa using h
  have hF₀ : ∀ η ∈ realCompl N y, F η = 0 := by
    intro η hη
    have h := eq_zero_of_mem_realCompl
      (apply_mem_of_nonneg_of_I_smul hA₀ (isClosed_realCompl N y) hIA η hη) (hIA η hη)
    rw [← inner_self_eq_zero (𝕜 := ℂ), ← hA, h, inner_zero_left]
  -- `G h` is orthogonal to the orbit of the commutant
  have hG₀ : ∀ d ∈ N.commutant, IsSelfAdjoint d → inner ℂ (G h) (d y) = 0 := by
    intro d hd hd'
    let q := (orbit N y).starProjection
    have hq : I • q (d y) ∈ realCompl N y := by
      refine ⟨Submodule.smul_mem _ _ (Submodule.starProjection_apply_mem _ _), fun b hb hb' ↦ ?_⟩
      have h := hd'.im_inner_apply_apply_eq_zero hb'
        (VonNeumannAlgebra.mem_commutant_iff.mp hd b hb).symm y
      rw [← Submodule.starProjection_eq_self_iff.mpr (apply_mem_orbit hb y),
        ← Submodule.inner_starProjection_left_eq_right] at h
      simpa [inner_smul_left] using h
    have h' := hFG (I • q (d y)) h
    rw [hF₀ _ hq, inner_zero_left, inner_smul_right,
      ← Submodule.inner_starProjection_left_eq_right,
      Submodule.starProjection_eq_self_iff.mpr (hG h)] at h'
    simpa using h'
  have hFGh : F (G h) = 0 := by
    refine eq_zero_of_mem_realCompl (hF₁ _ (hG h) fun d hd hd' ↦ by rw [hG₀ d hd hd', zero_im]) ?_
    have h := hF₁ (-I • G h) (Submodule.smul_mem _ _ (hG h)) fun d hd hd' ↦ by
      rw [inner_smul_left, hG₀ d hd hd', mul_zero, zero_im]
    simpa using h
  rw [← inner_self_eq_zero (𝕜 := ℂ), ← hFG, hFGh, inner_zero_left]

omit [CompleteSpace K] in
/-- Every bounded bilinear form is `⟪F k, h⟫` for a bounded antilinear operator `F`. -/
private theorem exists_antilinear (B : K →L[ℂ] H →L[ℂ] ℂ) :
    ∃ F : K →L⋆[ℂ] H, ∀ k h, inner ℂ (F k) h = B k h :=
  ⟨((InnerProductSpace.toDual ℂ H).symm.toContinuousLinearEquiv.toContinuousLinearMap).comp B,
    fun _ _ ↦ InnerProductSpace.toDual_symm_apply⟩

/-- No nonzero vector of the range of `p ⊗ q`, for the projections `p` and `q` onto the closed
orbits `M x` and `N y`, is real orthogonal to `a x ⊗ b y` and to `i (c x ⊗ d y)` for all
self-adjoint `a` in `M` and `b` in `N`, and `c` and `d` in their commutants. -/
private theorem eq_zero_of_forall_inner_tmul {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {x : H} {y : K} {ζ : H ⊗̂ K}
    (hζ : HilbertTensor.map (orbit M x).starProjection (orbit N y).starProjection ζ = ζ)
    (h₁ : ∀ a ∈ M, IsSelfAdjoint a → ∀ b ∈ N, IsSelfAdjoint b →
      (inner ℂ ζ (tmul (a x) (b y))).re = 0)
    (h₂ : ∀ c ∈ M.commutant, IsSelfAdjoint c → ∀ d ∈ N.commutant, IsSelfAdjoint d →
      (inner ℂ ζ (tmul (c x) (d y))).im = 0) : ζ = 0 := by
  let p := (orbit M x).starProjection
  let q := (orbit N y).starProjection
  have hp (h : H) : p (p h) = p h :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ h)
  have hq (k : K) : q (q k) = q k :=
    Submodule.starProjection_eq_self_iff.mpr (Submodule.starProjection_apply_mem _ k)
  have hpq (h : H) (k : K) : inner ℂ ζ (tmul (p h) (q k)) = inner ℂ ζ (tmul h k) := by
    conv_rhs => rw [← hζ]
    rw [← adjoint_inner_right, HilbertTensor.adjoint_map, HilbertTensor.map_tmul,
      ← star_eq_adjoint, ← star_eq_adjoint, (isSelfAdjoint_starProjection _).star_eq,
      (isSelfAdjoint_starProjection _).star_eq]
  let B : H →L[ℂ] K →L[ℂ] ℂ := (compL ℂ K (H ⊗̂ K) ℂ (innerSL ℂ ζ)).comp tmul
  obtain ⟨F, hF⟩ := exists_antilinear B.flip
  obtain ⟨G, hG⟩ := exists_antilinear B
  replace hF (k : K) (h : H) : inner ℂ (F k) h = inner ℂ ζ (tmul h k) := hF k h
  replace hG (h : H) (k : K) : inner ℂ (G h) k = inner ℂ ζ (tmul h k) := hG h k
  have hG₀ := antilinear_eq_zero (M := M) (N := N) (x := x) (y := y) (F := F) (G := G)
    (fun k h ↦ (hF k h).trans (hG h k).symm)
    (fun k ↦ Submodule.starProjection_eq_self_iff.mp <| ext_inner_right ℂ fun h ↦ by
      rw [Submodule.inner_starProjection_left_eq_right, hF, hF, ← hpq, hp, hpq])
    (fun h ↦ Submodule.starProjection_eq_self_iff.mp <| ext_inner_right ℂ fun k ↦ by
      rw [Submodule.inner_starProjection_left_eq_right, hG, hG, ← hpq, hq, hpq])
    (fun a ha ha' b hb hb' ↦ hF (b y) (a x) ▸ h₁ a ha ha' b hb hb')
    fun c hc hc' d hd hd' ↦ hF (d y) (c x) ▸ h₂ c hc hc' d hd hd'
  refine HilbertTensor.ext_inner_left fun h k ↦ ?_
  rw [inner_zero_right, ← inner_conj_symm, ← hG, hG₀, inner_zero_left, map_zero]

/-! ### The commutation theorem -/

omit [CompleteSpace H] [CompleteSpace K] in
private theorem map_mul_map (a a' : H →L[ℂ] H) (b b' : K →L[ℂ] K) :
    HilbertTensor.map a b * HilbertTensor.map a' b' = HilbertTensor.map (a * a') (b * b') :=
  HilbertTensor.ext_tmul fun x y ↦ by simp

private theorem map_mem_vonNeumannTensor {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {a : H →L[ℂ] H} {b : K →L[ℂ] K} (ha : a ∈ M) (hb : b ∈ N) :
    HilbertTensor.map a b ∈ vonNeumannTensor M N := by
  have h := mul_mem (map_one_right_mem_vonNeumannTensor N ha)
    (map_one_left_mem_vonNeumannTensor M hb)
  rwa [map_mul_map, mul_one, one_mul] at h

private theorem isSelfAdjoint_map {a : H →L[ℂ] H} {b : K →L[ℂ] K} (ha : IsSelfAdjoint a)
    (hb : IsSelfAdjoint b) : IsSelfAdjoint (HilbertTensor.map a b) := by
  rw [IsSelfAdjoint, HilbertTensor.star_map, ha.star_eq, hb.star_eq]

/-- An operator on a tensor product vanishes if its quadratic form vanishes on elementary
tensors. -/
private theorem eq_zero_of_inner_tmul_self {D : H ⊗̂ K →L[ℂ] H ⊗̂ K}
    (h : ∀ x y, inner ℂ (D (tmul x y)) (tmul x y) = 0) : D = 0 := by
  -- polarise in the first factor, then in the second
  have h₁ (x x' : H) (y : K) : inner ℂ (D (tmul x' y)) (tmul x y) = 0 := by
    have hy : (tmul.flip y).adjoint ∘L D ∘L tmul.flip y = (0 : H →L[ℂ] H) :=
      coe_injective ((inner_map_self_eq_zero _).mp fun x ↦
        (adjoint_inner_left (tmul.flip y) x _).trans (h x y))
    rw [← flip_apply tmul x y, ← adjoint_inner_left]
    exact (congrArg (inner ℂ · x) congr($hy x')).trans (inner_zero_left _)
  have h₂ (x x' : H) (y y' : K) : inner ℂ (D (tmul x' y')) (tmul x y) = 0 := by
    have hx : (tmul x).adjoint ∘L D ∘L tmul x' = (0 : K →L[ℂ] K) :=
      coe_injective ((inner_map_self_eq_zero _).mp fun y ↦
        (adjoint_inner_left (tmul x) y _).trans (h₁ x x' y))
    rw [← adjoint_inner_left]
    exact (congrArg (inner ℂ · y) congr($hx y')).trans (inner_zero_left _)
  refine HilbertTensor.ext_tmul fun x' y' ↦ HilbertTensor.ext_inner_left fun x y ↦ ?_
  rw [← inner_conj_symm, h₂, zero_apply, inner_zero_right, map_zero]

/-- For self-adjoint `T` in the commutant of `M ⊗ N` and `S` in the commutant of the tensor product
of the commutants, `⟪T ω, S ω⟫` is real at every elementary tensor `ω`. -/
private theorem im_inner_apply_tmul {M : VonNeumannAlgebra H} {N : VonNeumannAlgebra K}
    {S T : H ⊗̂ K →L[ℂ] H ⊗̂ K}
    (hT : T ∈ (vonNeumannTensor M N).commutant) (hT' : IsSelfAdjoint T)
    (hS : S ∈ (vonNeumannTensor M.commutant N.commutant).commutant) (hS' : IsSelfAdjoint S)
    (x : H) (y : K) : (inner ℂ (T (tmul x y)) (S (tmul x y))).im = 0 := by
  let P := HilbertTensor.map (orbit M x).starProjection (orbit N y).starProjection
  have hP : IsStarProjection P :=
    ⟨by
      rw [IsIdempotentElem, map_mul_map, (Submodule.isIdempotentElem_starProjection _).eq,
        (Submodule.isIdempotentElem_starProjection _).eq],
      isSelfAdjoint_map (isSelfAdjoint_starProjection _) (isSelfAdjoint_starProjection _)⟩
  have hPsymm (u v : H ⊗̂ K) : inner ℂ (P u) v = inner ℂ u (P v) := hP.isSelfAdjoint.isSymmetric u v
  have hPtmul {h : H} {k : K} (hh : h ∈ orbit M x) (hk : k ∈ orbit N y) :
      P (tmul h k) = tmul h k := by
    rw [HilbertTensor.map_tmul, Submodule.starProjection_eq_self_iff.mpr hh,
      Submodule.starProjection_eq_self_iff.mpr hk]
  have hPS : P (S (tmul x y)) = S (tmul x y) := by
    have h := congr($(VonNeumannAlgebra.mem_commutant_iff.mp hS P (map_mem_vonNeumannTensor
      (starProjection_orbit_mem M x) (starProjection_orbit_mem N y))) (tmul x y))
    simpa only [mul_apply_eq_comp, hPtmul (self_mem_orbit M x) (self_mem_orbit N y)] using h
  -- the pairing on the range of `P`, for `i P T ω` and `S ω`
  have h := re_inner_eq_zero_of_forall_eq_zero hP
    (X := {v | ∃ a ∈ M, IsSelfAdjoint a ∧ ∃ b ∈ N, IsSelfAdjoint b ∧ tmul (a x) (b y) = v})
    (Y := {w | ∃ c ∈ M.commutant, IsSelfAdjoint c ∧ ∃ d ∈ N.commutant, IsSelfAdjoint d ∧
      tmul (c x) (d y) = w})
    (η := I • P (T (tmul x y))) (θ := S (tmul x y)) ?_ ?_ ?_ ?_ hPS ?_ ?_
  · rw [inner_smul_left, hPsymm, hPS] at h
    simpa using h
  · rintro _ ⟨a, ha, -, b, hb, -, rfl⟩
    exact hPtmul (apply_mem_orbit ha x) (apply_mem_orbit hb y)
  · rintro _ ⟨a, ha, ha', b, hb, hb', rfl⟩ _ ⟨c, hc, hc', d, hd, hd', rfl⟩
    rw [HilbertTensor.inner_tmul, mul_im, hc'.im_inner_apply_apply_eq_zero ha'
      (VonNeumannAlgebra.mem_commutant_iff.mp hc a ha).symm, hd'.im_inner_apply_apply_eq_zero hb'
      (VonNeumannAlgebra.mem_commutant_iff.mp hd b hb).symm, mul_zero, zero_mul, add_zero]
  · exact fun ζ hζ hX hY ↦ eq_zero_of_forall_inner_tmul hζ
      (fun a ha ha' b hb hb' ↦ hX _ ⟨a, ha, ha', b, hb, hb', rfl⟩)
      fun c hc hc' d hd hd' ↦ hY _ ⟨c, hc, hc', d, hd, hd', rfl⟩
  · rw [map_smul]
    exact congrArg (I • ·) congr($hP.isIdempotentElem.eq _)
  · rintro _ ⟨a, ha, ha', b, hb, hb', rfl⟩
    have h := hT'.im_inner_apply_apply_eq_zero (isSelfAdjoint_map ha' hb')
      (VonNeumannAlgebra.mem_commutant_iff.mp hT _ (map_mem_vonNeumannTensor ha hb)).symm (tmul x y)
    rw [inner_smul_left, hPsymm, hPtmul (apply_mem_orbit ha x) (apply_mem_orbit hb y)]
    simpa using h
  · rintro _ ⟨c, hc, hc', d, hd, hd', rfl⟩
    have h := hS'.im_inner_apply_apply_eq_zero (isSelfAdjoint_map hc' hd')
      (VonNeumannAlgebra.mem_commutant_iff.mp hS _ (map_mem_vonNeumannTensor hc hd)).symm (tmul x y)
    simpa using h

/-- **Tomita's commutation theorem**: the commutant of the von Neumann tensor product is the tensor
product of the commutants. `module: tensor-commutation.main` -/
theorem commutant_vonNeumannTensor (M : VonNeumannAlgebra H) (N : VonNeumannAlgebra K) :
    (vonNeumannTensor M N).commutant = vonNeumannTensor M.commutant N.commutant := by
  refine SetLike.ext fun T ↦ ⟨fun hT ↦ mem_vonNeumannTensor_iff.mpr fun S hS₁ hS₂ ↦ ?_,
    fun hT ↦ VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg ↦ ?_⟩
  · have hS : S ∈ (vonNeumannTensor M.commutant N.commutant).commutant :=
      VonNeumannAlgebra.mem_commutant_iff.mpr fun g hg ↦
        (mem_vonNeumannTensor_iff.mp hg S hS₁ hS₂).symm.eq
    refine sub_eq_zero.mp (eq_zero_of_inner_tmul_self fun x y ↦ ?_)
    rw [← inner_conj_symm, sub_apply, inner_sub_right, map_eq_zero, sub_eq_zero]
    exact (VonNeumannAlgebra.inner_apply_apply_comm (fun T hT hT' S hS hS' ↦
      im_inner_apply_tmul hT hT' hS hS' x y) hT hS).symm
  · refine mem_vonNeumannTensor_iff.mp hT g (fun c hc ↦ ?_) fun d hd ↦ ?_
    · refine mem_vonNeumannTensor_iff.mp hg _ (fun a ha ↦ ?_) fun b hb ↦ ?_
      · rw [commute_iff_eq, map_mul_map, map_mul_map,
          VonNeumannAlgebra.mem_commutant_iff.mp hc a ha]
      · rw [commute_iff_eq, map_mul_map, map_mul_map, one_mul, one_mul, mul_one, mul_one]
    · refine mem_vonNeumannTensor_iff.mp hg _ (fun a ha ↦ ?_) fun b hb ↦ ?_
      · rw [commute_iff_eq, map_mul_map, map_mul_map, one_mul, one_mul, mul_one, mul_one]
      · rw [commute_iff_eq, map_mul_map, map_mul_map,
          VonNeumannAlgebra.mem_commutant_iff.mp hd b hb]

/-- Every net on the circle has tensor commutation at every proper arc.
`module: tensor-commutation.net` -/
theorem CircleNet.hasTomitaAt (A : CircleNet H) (J : ProperArc) : A.HasTomitaAt J :=
  commutant_vonNeumannTensor _ _

end CftAnyons
