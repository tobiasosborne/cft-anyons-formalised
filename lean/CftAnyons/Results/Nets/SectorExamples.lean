/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.SectorVectorCode
public import CftAnyons.Defs.TwistMatching
import CftAnyons.Results.Fusion.InverseTwistScalar
import CftAnyons.Results.Limits.ExtendedTraceNorm

/-! # First examples of sectors, codes, finite spins and matchings

Module `sector-examples`. The vacuum representation is a sector of spin zero, and a sector stays one
if its energies are shifted by `c ≥ 0`. The spin then grows by `c`. A cyclic vector code and a
finite spin tower serve the vacuum representation, and the same encodings serve a shifted sector.

Every family of simple, pairwise different punctures is matched by the vacuum representation with
shifted energies. So a matching does not identify the fusion or the braiding of the sectors with
those of the centre. No sector inequivalent to the vacuum is constructed here. -/

@[expose] public section

open scoped ComplexOrder
open ContinuousLinearMap

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### Sectors -/

/-- The vacuum representation of an irreducible net is a sector of spin zero.

`module: sector-examples.sector_vacuum` -/
theorem CircleNet.isCovariantSector_vacuum {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : A.IsIrreducible) (hR : A.IsRotationCovariant R)
    (hX : NetDynamics A.vacuum R X) : A.IsCovariantSector R (fun _ a ↦ a) R X 0 where
  nontrivial := ⟨A.vacuum, 0, fun h ↦ by simpa [h] using hX.norm_vacuum⟩
  family := ⟨fun I _ ↦ A.isLocallyNormalRep_id _, fun _ _ _ _ _ _ _ ↦ rfl⟩
  localisable _ := ⟨.refl ℂ H, fun _ _ _ ↦ rfl⟩
  irreducible T hT := by
    obtain ⟨z, hz⟩ := hA (a := T) (Set.mem_centralizer_iff.2 fun a ha ↦ by
      obtain ⟨I, ha⟩ := Set.mem_iUnion.1 ha
      exact (hT I a ha).eq.symm)
    exact ⟨z, hz.symm⟩
  map_add := hR.map_add
  continuous := hR.continuous
  turn := by simp [hR.map_one]
  covariant _ _ _ _ := rfl
  nonneg := hX.nonneg
  le_one := hX.le_one
  injective := hX.injective
  extendedTraceNorm_rpow_ne_top := hX.extendedTraceNorm_rpow_ne_top
  rotation_comp := hX.rotation_comp

/-- Real powers of a positive multiple of a positive operator. -/
private theorem smul_rpow {X : K →L[ℂ] K} (hX : 0 ≤ X) {r t : ℝ} (hr : 0 < r) (ht : 0 < t) :
    ((r : ℂ) • X) ^ t = ((r ^ t : ℝ) : ℂ) • X ^ t := by
  lift r to NNReal using hr.le
  have e : ((r : ℝ) : ℂ) • X = r • X := rfl
  have e' : (((r : ℝ) ^ t : ℝ) : ℂ) • X ^ t = (r ^ t : NNReal) • X ^ t := by
    rw [NNReal.smul_def, NNReal.coe_rpow]; rfl
  have hc : Continuous fun x : NNReal ↦ x ^ t := NNReal.continuous_rpow_const ht.le
  rw [e, e', CFC.rpow_def, CFC.rpow_def, ← cfc_comp_smul r _ X hc.continuousOn,
    ← cfc_smul _ _ X hc.continuousOn]
  exact cfc_congr fun x _ ↦ by simp [NNReal.mul_rpow]

omit [CompleteSpace K] in
private theorem smul_heat_le {X : K →L[ℂ] K} (h : 0 ≤ X) (h1 : X ≤ 1) {r : ℝ} (hr : r ≤ 1) :
    (r : ℂ) • X ≤ 1 := by
  have h2 : (r : ℂ) • X ≤ (1 : ℂ) • X := smul_le_smul_of_nonneg_right (by exact_mod_cast hr) h
  rw [one_smul] at h2
  exact h2.trans h1

private theorem smul_heat_trace {X : K →L[ℂ] K} (h : 0 ≤ X) {r t : ℝ} (hr : 0 < r) (ht : 0 < t)
    (hX : extendedTraceNorm (X ^ t) ≠ ⊤) : extendedTraceNorm (((r : ℂ) • X) ^ t) ≠ ⊤ := by
  rw [smul_rpow h hr ht, (extendedTraceNorm_isNorm (0 : K →L[ℂ] K) _ _).2.2.1]
  exact ENNReal.mul_ne_top eNorm_ne_top hX

private theorem norm_character (c x : ℝ) :
    ‖Complex.exp (2 * Real.pi * (c * x) * Complex.I)‖ = 1 := by
  have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (c * x))
  push_cast at this
  exact this

private theorem character_mul_star (c x : ℝ) : Complex.exp (2 * Real.pi * (c * x) * Complex.I) *
    star (Complex.exp (2 * Real.pi * (c * x) * Complex.I)) = 1 := by
  rw [Complex.star_def, Complex.mul_conj', norm_character]
  simp

/-- A sector stays one if its energies are shifted by `c ≥ 0`. The spin grows by `c`.

`module: sector-examples.sector_shift` -/
theorem CircleNet.IsCovariantSector.shift {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U U' : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {spin : ℝ} (h : A.IsCovariantSector R π U X spin) {c : ℝ} (hc : 0 ≤ c)
    (hU : ∀ x, (U' x : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (U x : K →L[ℂ] K)) :
    A.IsCovariantSector R π U' (((Real.exp (-c) : ℝ) : ℂ) • X) (spin + c) where
  nontrivial := h.nontrivial
  family := h.family
  localisable := h.localisable
  irreducible := h.irreducible
  map_add x y := by
    ext1
    rw [hU, h.map_add, Submonoid.coe_mul, Submonoid.coe_mul, hU, hU, smul_mul_smul_comm,
      ← Complex.exp_add]
    congr 2
    push_cast
    ring
  continuous ξ := by
    simp only [hU, smul_apply]
    exact Continuous.smul (by fun_prop) (h.continuous ξ)
  turn := by
    rw [hU, h.turn, smul_smul, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  covariant x I a ha := by
    rw [hU, star_smul, smul_mul_assoc, smul_mul_smul_comm, character_mul_star, one_smul]
    exact h.covariant x I a ha
  nonneg := smul_nonneg (by exact_mod_cast (Real.exp_pos (-c)).le) h.nonneg
  le_one := smul_heat_le h.nonneg h.le_one (Real.exp_le_one_iff.2 (by linarith))
  injective := (smul_right_injective K (by exact_mod_cast (Real.exp_pos (-c)).ne')).comp h.injective
  extendedTraceNorm_rpow_ne_top t ht :=
    smul_heat_trace h.nonneg (Real.exp_pos _) ht (h.extendedTraceNorm_rpow_ne_top t ht)
  rotation_comp x := by
    have h' : Commute (U x : K →L[ℂ] K) X := h.rotation_comp x
    rw [hU]
    exact ((h'.smul_left _).smul_right _).eq

/-! ### Codes and finite spins -/

private theorem phase_zero (n : ℕ) :
    Complex.exp (-(2 * Real.pi * (((0 : ℝ) : ℂ) / n)) * Complex.I) = 1 := by simp

/-- A cyclic vector code is a vector code of the vacuum representation of spin zero on itself.

`module: sector-examples.code_vacuum` -/
theorem CyclicVectorCode.exists_sectorVectorCode_vacuum {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (C : CyclicVectorCode A R) :
    ∃ T : SectorVectorCode C (fun _ a ↦ a) R 0, T.code = C.code :=
  ⟨{ code := C.code
     adjoint_comp_code := C.adjoint_comp_code
     shift_comp_code := fun k ↦ by rw [phase_zero, one_smul]; exact C.shift_comp_code k
     summable := C.summable
     tendsto_lift := C.tendsto_lift }, rfl⟩

/-- The encodings of a sector also serve the sector with energies shifted by `c`.

`module: sector-examples.code_shift` -/
theorem SectorVectorCode.exists_shift {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {C : CyclicVectorCode A R} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {U U' : ℝ → unitary (K →L[ℂ] K)} {spin : ℝ} (T : SectorVectorCode C π U spin) (c : ℝ)
    (hU : ∀ x, (U' x : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (U x : K →L[ℂ] K)) :
    ∃ T' : SectorVectorCode C π U' (spin + c), T'.code = T.code :=
  ⟨{ code := T.code
     adjoint_comp_code := T.adjoint_comp_code
     shift_comp_code := fun k ↦ by
      rw [T.shift_comp_code, hU, comp_smul, smul_smul, ← Complex.exp_add]
      congr 2
      push_cast
      ring
     summable := T.summable
     tendsto_lift := T.tendsto_lift }, rfl⟩

/-- A finite spin tower gives finite spins of the vacuum representation of spin zero on itself.

`module: sector-examples.spins_vacuum` -/
theorem FiniteSpinTower.exists_sectorSpins_vacuum {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (F : FiniteSpinTower A R X) :
    ∃ T : SectorSpins F (fun _ a ↦ a) R X 0, T.P = F.P ∧ T.T = F.T ∧ T.E = F.K :=
  ⟨{ P := F.P
     isStarProjection := F.isStarProjection
     P_succ_comp := F.P_succ_comp
     tendsto_P := F.tendsto_P
     T := F.T
     adjoint_comp_T := F.adjoint_comp_T
     shift_comp_T := fun k ↦ by rw [phase_zero, one_smul]; exact F.shift_comp_T k
     E := F.K
     E_nonneg := F.K_nonneg
     E_le := F.K_le
     shift_comp_E := F.shift_comp_K
     exp_neg_E := F.exp_neg_K
     exp_E_comp_T := F.exp_K_comp_T
     summable := F.summable
     tendsto_lift := F.tendsto_lift }, rfl, rfl, rfl⟩

/-! ### Matchings -/

/-- A family of unitaries can be multiplied by the character `x ↦ e^{2πicx}`. -/
private theorem exists_character_smul (c : ℝ) (U : ℝ → unitary (K →L[ℂ] K)) :
    ∃ U' : ℝ → unitary (K →L[ℂ] K), ∀ x, (U' x : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (U x : K →L[ℂ] K) := by
  refine ⟨fun x ↦ ⟨Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (U x : K →L[ℂ] K), ?_⟩,
    fun _ ↦ rfl⟩
  have h := character_mul_star c x
  constructor <;> rw [star_smul, smul_mul_smul_comm]
  · rw [mul_comm, h, one_smul, Unitary.star_mul_self_of_mem (U x).2]
  · rw [h, one_smul, Unitary.mul_star_self_of_mem (U x).2]

/-- A phase is `e^{2πic}` with `c ≥ 0`. -/
private theorem exists_nonneg_exp {ω : ℂ} (h : ‖ω‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ Complex.exp (2 * Real.pi * c * Complex.I) = ω := by
  have hp := Real.pi_pos
  refine ⟨Complex.arg ω / (2 * Real.pi) + 1, ?_, ?_⟩
  · have := (Complex.neg_pi_lt_arg ω).le
    have h2 : -(1 : ℝ) ≤ Complex.arg ω / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    linarith
  · have e : (2 * Real.pi * ((Complex.arg ω / (2 * Real.pi) + 1 : ℝ) : ℂ) * Complex.I) =
        Complex.arg ω * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have := Complex.norm_mul_exp_arg_mul_I ω
    rwa [h, Complex.ofReal_one, one_mul] at this

end CftAnyons

namespace CategoryTheory.Center

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

/-- A puncture with scalar endomorphisms has a twist `e^{2πic}` with `c ≥ 0`, and `c = 0` if its
inverse twist is the identity. -/
private theorem exists_nonneg_twist {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (p : Puncture C)
    (hs : ∀ h : p.obj.obj ⟶ p.obj.obj, ∃ c : ℂ, h.f = c • 𝟙 p.obj.obj.1) :
    ∃ c : ℝ, 0 ≤ c ∧ (inverseTwist p.obj.obj p.dual = 𝟙 _ → c = 0) ∧
      Complex.exp (2 * Real.pi * c * Complex.I) • inverseTwist p.obj.obj p.dual =
        𝟙 p.obj.obj.1 := by
  by_cases h1 : inverseTwist p.obj.obj p.dual = 𝟙 _
  · exact ⟨0, le_rfl, fun _ ↦ rfl, by simp [h1]⟩
  · obtain ⟨ω, hω, ht⟩ := exists_smul_inverseTwist_eq p.obj.obj p.obj.property p.dual hs
    obtain ⟨c, hc, rfl⟩ := exists_nonneg_exp hω
    exact ⟨c, hc, fun h ↦ absurd h h1, ht⟩

/-- A matching does not see which sector sits where: for every irreducible net with its vacuum
dynamics and every family of simple, pairwise different punctures the vacuum representation with
shifted energies matches the whole family. A puncture with trivial twist gets spin zero.

`module: sector-examples.matching` -/
theorem exists_vacuum_matching {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} (hA : A.IsIrreducible)
    (hR : A.IsRotationCovariant R) (hX : NetDynamics A.vacuum R X) {ι : Type*} (ζ : ι → Puncture C)
    (hs : ∀ s, ∀ h : (ζ s).obj.obj ⟶ (ζ s).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (ζ s).obj.obj.1)
    (h0 : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0)
    (hd : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj ⟶ (ζ t).obj.obj, h.f = 0) :
    ∃ spin : ι → ℝ, IsTwistMatching ζ spin ∧ (∀ s, 0 ≤ spin s) ∧
      (∀ s, inverseTwist (ζ s).obj.obj (ζ s).dual = 𝟙 _ → spin s = 0) ∧
      ∀ s, ∃ U : ℝ → unitary (H →L[ℂ] H),
        (∀ x, (U x : H →L[ℂ] H) =
          Complex.exp (2 * Real.pi * (spin s * x) * Complex.I) • (R x : H →L[ℂ] H)) ∧
        A.IsCovariantSector R (fun _ a ↦ a) U (((Real.exp (-spin s) : ℝ) : ℂ) • X) (spin s) := by
  choose c hc hc0 ht using fun s ↦ exists_nonneg_twist (ζ s) (hs s)
  refine ⟨c, ⟨hs, h0, hd, ht⟩, hc, hc0, fun s ↦ ?_⟩
  obtain ⟨U, hU⟩ := exists_character_smul (c s) R
  have h := (CircleNet.isCovariantSector_vacuum hA hR hX).shift (hc s) hU
  rw [zero_add] at h
  exact ⟨U, hU, h⟩

end CategoryTheory.Center
