/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.LocalInteraction
public import CftAnyons.Defs.MajoranaRing
public import Mathlib.Analysis.Normed.Group.AddCircle
import CftAnyons.Results.Fermion.FockRepresentationRules
import CftAnyons.Results.Fermion.MajoranaRing
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The critical Majorana rings are uniformly local

The terms of the ring with `4 r` sites have norm at most `r / π`, neighbouring sites are
`1 / (4 r)` apart, and a bond meets only itself and its two neighbours.
-/

public section

open ContinuousLinearMap Filter Topology
open scoped InnerProductSpace

namespace CftAnyons

/-- The points of the sites `0, …, 4 r - 1` are different. -/
private theorem injective_sitePoint (r : ℕ) :
    Function.Injective fun x : Fin (4 * r) ↦ ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) := by
  intro x y h
  have hr : (0 : ℝ) < 4 * r := by exact_mod_cast x.pos
  have hmem (z : Fin (4 * r)) : (z / (4 * r) : ℝ) ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    refine ⟨by positivity, ?_⟩
    rw [zero_add, div_lt_one hr]
    exact_mod_cast z.2
  have h' := (AddCircle.coe_eq_coe_iff_of_mem_Ico (hmem x) (hmem y)).1 h
  exact Fin.ext (by exact_mod_cast (div_left_inj₀ hr.ne').1 h')

private theorem sitePoint_succ (r : ℕ) (x : ℝ) :
    (((x + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ)) =
      ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) + ((1 / (4 * r) : ℝ) : AddCircle (1 : ℝ)) := by
  rw [add_div, AddCircle.coe_add]

/-- A bond meets at most three bonds, itself included. -/
private theorem encard_bonds_le (r : ℕ) (p q : AddCircle (1 : ℝ)) (hpq : q = p +
      ((1 / (4 * r) : ℝ) : AddCircle (1 : ℝ))) :
    {y : Fin (4 * r) | (({((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)),
        (((y + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) ∩
          {p, q}).Nonempty}.encard ≤ 3 := by
  have hone (s : AddCircle (1 : ℝ)) :
      {y : Fin (4 * r) | ((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)) = s}.encard ≤ 1 :=
    Set.encard_le_one_iff.2 fun a b ha hb ↦ injective_sitePoint r (ha.trans hb.symm)
  have hsub : {y : Fin (4 * r) | (({((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)),
        (((y + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ))} : Set (AddCircle (1 : ℝ))) ∩
          {p, q}).Nonempty} ⊆
      ({y | ((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)) = p} ∪
        {y | ((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)) = q}) ∪
        {y | ((y / (4 * r) : ℝ) : AddCircle (1 : ℝ)) =
          p - ((1 / (4 * r) : ℝ) : AddCircle (1 : ℝ))} := by
    rintro y ⟨s, hs | hs, hs' | hs'⟩
    · exact .inl (.inl (hs.symm.trans hs'))
    · exact .inl (.inr (hs.symm.trans hs'))
    · exact .inr (eq_sub_of_add_eq ((sitePoint_succ r y).symm.trans (hs.symm.trans hs')))
    · exact .inl (.inl (add_right_cancel
        ((sitePoint_succ r y).symm.trans ((hs.symm.trans hs').trans hpq))))
  calc _ ≤ _ := Set.encard_le_encard hsub
    _ ≤ _ := Set.encard_union_le _ _
    _ ≤ (1 + 1) + 1 :=
        add_le_add ((Set.encard_union_le _ _).trans (add_le_add (hone _) (hone _))) (hone _)
    _ = 3 := by norm_num

/-- The vectors of the sites `0, …, 4 r` are unit vectors. -/
private theorem norm_majoranaSite {r x : ℕ} (hr : 0 < r) (hx : x ≤ 4 * r) :
    ‖majoranaSite r x‖ = 1 := by
  have h {y : ℕ} (hy : y < 4 * r) : ‖majoranaSite r y‖ = 1 := by
    have := re_inner_majoranaSite hy hy
    rw [ite_eq_left rfl, ← RCLike.re_eq_complex_re, inner_self_eq_norm_sq] at this
    exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).1 this
  obtain hx | rfl := hx.lt_or_eq
  · exact h hx
  · rw [← zero_add (4 * r), majoranaSite_add hr, norm_neg, h (by omega)]

variable {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {r : ℕ} {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}

private theorem norm_bond_le (hc : IsFockRep c Ω) (j : K →ₗᵢ[ℂ] F) {x : ℕ} (hx : x < 4 * r) :
    ‖adjoint j.toContinuousLinearMap ∘L ((-(r / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
      (c (majoranaSite r x) * c (majoranaSite r (x + 1))))) ∘L j.toContinuousLinearMap‖ ≤
        r / Real.pi := by
  have hr : 0 < r := by omega
  have hj : ‖j.toContinuousLinearMap‖ ≤ 1 := j.norm_toContinuousLinearMap_le
  have hj' : ‖adjoint j.toContinuousLinearMap‖ ≤ 1 := (LinearIsometryEquiv.norm_map _ _).trans_le hj
  have hγ : ‖c (majoranaSite r x) * c (majoranaSite r (x + 1))‖ ≤ 1 := by
    refine (norm_mul_le _ _).trans_eq ?_
    rw [hc.norm_apply, hc.norm_apply, norm_majoranaSite hr hx.le, norm_majoranaSite hr hx, one_mul]
  have hs : ‖(-(r / (2 * Real.pi)) : ℂ)‖ = r / (2 * Real.pi) := by
    rw [norm_neg, ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, ← Complex.ofReal_natCast,
      ← Complex.ofReal_div, Complex.norm_of_nonneg (by positivity)]
  have hA : ‖(1 + Complex.I • (c (majoranaSite r x) * c (majoranaSite r (x + 1))) : F →L[ℂ] F)‖ ≤
      1 + 1 := by
    refine (norm_add_le _ _).trans (add_le_add norm_id_le ?_)
    rwa [norm_smul, Complex.norm_I, one_mul]
  calc _ ≤ 1 * ((r / (2 * Real.pi) * (1 + 1)) * 1) := by
        refine (opNorm_comp_le _ _).trans (mul_le_mul hj' ?_ (norm_nonneg _) zero_le_one)
        refine (opNorm_comp_le _ _).trans (mul_le_mul ?_ hj (norm_nonneg _) (by positivity))
        rw [norm_smul, hs]
        gcongr
    _ = r / Real.pi := by field_simp; ring

/-- **The rings are uniformly local.** Interactions with the supports and terms of the rings with
`4 (k + 1)` sites have mesh `1 / (4 (k + 1))`, range constant `1`, strength `1 / 4π` and at most
three overlaps. `module: majorana-ring-limit-net.local` -/
theorem isUniformlyLocal_majoranaRing {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)]
    [∀ r, InnerProductSpace ℂ (F' r)]
    [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
    [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
    {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
    {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r))
    {Φ : ∀ k, LocalInteraction (AddCircle (1 : ℝ)) (K (k + 1)) (Fin (4 * (k + 1)))}
    (hsupp : ∀ k x, (Φ k).supp x = {((x / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ)),
        (((x + 1) / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ))})
    (hterm : ∀ k x, (Φ k).term x = adjoint (j' (k + 1)).toContinuousLinearMap ∘L
        ((-(((k + 1 : ℕ) : ℂ) / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
          (c' (k + 1) (majoranaSite (k + 1) x) * c' (k + 1) (majoranaSite (k + 1) (x + 1))))) ∘L
            (j' (k + 1)).toContinuousLinearMap) :
    LocalInteraction.IsUniformlyLocal Φ atTop (fun k ↦ 1 / (4 * (k + 1)))
      1 (1 / (4 * Real.pi)) 3 := by
  have hnorm k x : ‖(Φ k).term x‖ ≤ (k + 1) / Real.pi := by
    rw [hterm]
    exact_mod_cast norm_bond_le (hc' (k + 1)) (j' (k + 1)) x.2
  have hlog : Tendsto (fun k : ℕ ↦ 4 * (Real.log (8 * ((k : ℝ) + 1)) / (8 * ((k : ℝ) + 1)))) atTop
      (𝓝 0) := by
    rw [← mul_zero (4 : ℝ)]
    refine .const_mul _ (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp ?_)
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
  refine ⟨fun k ↦ by positivity, ?_, one_pos, by positivity, fun k ↦ ⟨fun x ↦ ?_, fun x ↦ ?_,
    fun x ↦ ?_⟩, ?_⟩
  · have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 4)
    rw [mul_zero] at h
    exact h.congr fun k ↦ by field_simp
  · have hd : dist (((x + 1) / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ))
        ((x / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ)) ≤ 1 * (1 / (4 * (k + 1))) := by
      rw [dist_eq_norm, ← AddCircle.coe_sub]
      refine (QuotientAddGroup.norm_mk_le_norm).trans_eq ?_
      rw [← sub_div, add_sub_cancel_left, one_mul, Real.norm_of_nonneg (by positivity)]
    rw [hsupp]
    rintro s (rfl | rfl) t (rfl | rfl)
    · rw [dist_self]; positivity
    · rwa [dist_comm]
    · exact hd
    · rw [dist_self]; positivity
  · refine (hnorm k x).trans_eq ?_
    field_simp
  · simp_rw [hsupp]
    have := encard_bonds_le (k + 1) ((x / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ)) _
      (by simpa using sitePoint_succ (k + 1) x)
    simpa using this
  · refine squeeze_zero (fun k ↦ mul_nonneg (by positivity) (Real.log_nonneg ?_)) (fun k ↦ ?_) hlog
    · exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hS : ∑ z, ‖(Φ k).term z‖ ≤ 4 * ((k : ℝ) + 1) ^ 2 := by
      calc ∑ z, ‖(Φ k).term z‖ ≤ ∑ _z : Fin (4 * (k + 1)), ((k : ℝ) + 1) :=
            Finset.sum_le_sum fun z _ ↦ (hnorm k z).trans
              (div_le_self (by positivity) (by linarith [Real.pi_gt_three]))
        _ = _ := by simp; ring
    have hlog' : Real.log (1 + ∑ z, ‖(Φ k).term z‖) ≤ 2 * Real.log (8 * ((k : ℝ) + 1)) := by
      rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← Real.log_pow]
      refine Real.log_le_log (by positivity) ?_
      nlinarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    calc _ ≤ 1 / (4 * ((k : ℝ) + 1)) * (2 * Real.log (8 * ((k : ℝ) + 1))) := by gcongr
      _ = _ := by field_simp; ring

end CftAnyons
