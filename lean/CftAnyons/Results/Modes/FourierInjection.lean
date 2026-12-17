/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.DGamma
public import CftAnyons.Defs.FourierInjection
public import CftAnyons.Defs.LatticeLaplacian
public import CftAnyons.ForMathlib.DiagonalBasis
public import CftAnyons.ForMathlib.FiniteMinimizers
public import CftAnyons.ForMathlib.FinsetCut
public import CftAnyons.ForMathlib.ExteriorPowerInner
public import CftAnyons.Results.Modes.PlaneWaves

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Fourier injections between twisted rings -/

@[expose] public noncomputable section

open exteriorPower Set.powersetCard
open scoped InnerProductSpace

namespace CftAnyons.Modes

private def window (α : ℝ) (n : ℕ) : Set ℝ :=
  {q | (∃ k : ℤ, q = α + k) ∧ q ∈ Set.Ioc (-(n : ℝ) / 2) (n / 2)}

private def label (α : ℝ) (n : ℕ) (i : Fin n) : ℝ :=
  α + (⌊(n : ℝ) / 2 - α⌋ : ℤ) - (i : ℕ)

private theorem label_injective (α : ℝ) (n : ℕ) : Function.Injective (label α n) := by
  intro i j h
  apply Fin.ext
  unfold label at h
  exact_mod_cast (show ((i : ℕ) : ℝ) = (j : ℕ) by linarith)

private theorem window_mono (α : ℝ) {N M : ℕ} (h : N ≤ M) :
    window α N ⊆ window α M := by
  intro q hq
  have h' : (N : ℝ) ≤ M := by exact_mod_cast h
  exact ⟨hq.1, by linarith [hq.2.1], by linarith [hq.2.2]⟩

private theorem mem_window_iff (α : ℝ) (n : ℕ) (q : ℝ) :
    q ∈ window α n ↔ ∃ i : Fin n, label α n i = q := by
  let k := ⌊(n : ℝ) / 2 - α⌋
  have h₁ := Int.floor_le ((n : ℝ) / 2 - α)
  have h₂ := Int.lt_floor_add_one ((n : ℝ) / 2 - α)
  change (k : ℝ) ≤ _ at h₁
  change _ < (k : ℝ) + 1 at h₂
  constructor
  · intro ⟨⟨j, hj⟩, hlo, hhi⟩
    subst q
    change -(n : ℝ) / 2 < α + j at hlo
    change α + (j : ℝ) ≤ n / 2 at hhi
    have hj₁ : j ≤ k := Int.le_floor.mpr (by linarith)
    have hj₂ : k - (n : ℤ) < j := by
      exact_mod_cast (show (k : ℝ) - n < j by linarith)
    have hcast : ((k - j).toNat : ℤ) = k - j := Int.toNat_of_nonneg (by omega)
    have hi : (k - j).toNat < n := by omega
    refine ⟨⟨(k - j).toNat, hi⟩, ?_⟩
    have hr : ((k - j).toNat : ℝ) = (k : ℝ) - j := by exact_mod_cast hcast
    change α + (k : ℝ) - ((k - j).toNat : ℝ) = α + j
    rw [hr]
    ring
  · rintro ⟨i, rfl⟩
    have hi : (i : ℕ) + 1 ≤ n := i.isLt
    have hir : (i : ℕ) + (1 : ℝ) ≤ n := by exact_mod_cast hi
    refine ⟨⟨k - (i : ℕ), by simp [label, k, sub_eq_add_neg, add_assoc]⟩, ?_⟩
    change -(n : ℝ) / 2 < α + (k : ℝ) - (i : ℕ) ∧
      α + (k : ℝ) - (i : ℕ) ≤ n / 2
    exact ⟨by linarith, by linarith [show (0 : ℝ) ≤ (i : ℕ) by positivity]⟩

private theorem label_mem_window (α : ℝ) (n : ℕ) (i : Fin n) :
    label α n i ∈ window α n := (mem_window_iff α n _).2 ⟨i, rfl⟩

private theorem exists_window_basis (α : ℝ) (n : ℕ) [NeZero n] :
    ∃ b : OrthonormalBasis (Fin n) ℂ (EuclideanSpace ℂ (Fin n)),
      ∀ i, b i = planeWaveVec n (-label α n i) := by
  obtain ⟨b, hb⟩ := (orthonormal_planeWave n (-α - (⌊(n : ℝ) / 2 - α⌋ : ℤ))).1
  refine ⟨b, fun i ↦ (hb i).trans ?_⟩
  congr 1
  unfold label
  ring

private theorem fourierInjection_label (α : ℝ) (N M : ℕ) [NeZero N] (i : Fin N) :
    fourierInjection α N M (planeWaveVec N (-label α N i)) =
      planeWaveVec M (-label α N i) := by
  classical
  obtain ⟨b, hb⟩ := exists_window_basis α N
  have hlabel (j : Fin N) : -α - (⌊(N : ℝ) / 2 - α⌋ : ℤ) + (j : ℕ) = -label α N j := by
    unfold label
    ring
  simp only [fourierInjection, hlabel, LinearMap.sum_apply, LinearMap.smulRight_apply,
    innerₛₗ_apply_apply, ← hb, orthonormal_iff_ite.mp b.orthonormal, ite_smul,
    one_smul, zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]

/-- The Fourier injection takes a wave in the source window to the wave at the same label.
`db: fourier-injection` -/
theorem fourierInjection_planeWaveVec (α : ℝ) (N M : ℕ) (hN : 1 ≤ N)
    (q : ℝ) (hq : ∃ k : ℤ, q = α + k) (hw : q ∈ Set.Ioc (-(N : ℝ) / 2) (N / 2)) :
    fourierInjection α N M (planeWaveVec N (-q)) = planeWaveVec M (-q) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨i, rfl⟩ := (mem_window_iff α N q).1 ⟨hq, hw⟩
  exact fourierInjection_label α N M i

/-- Fourier injections preserve norms and compose along increasing sizes. With the first part,
`⟨fourierInjection α N M, _⟩` is the `LinearIsometry` of the database entry `isometry`.
`module: fourier-injection.isometry_comp` -/
theorem fourierInjection_isometry_comp (α : ℝ) (N M L : ℕ)
    (hN : 1 ≤ N) (hNM : N ≤ M) (hML : M ≤ L) :
    (∀ x, ‖fourierInjection α N M x‖ = ‖x‖) ∧
      fourierInjection α M L ∘ₗ fourierInjection α N M = fourierInjection α N L := by
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_window_basis α N
  obtain ⟨c, hc⟩ := exists_window_basis α M
  have hmem (i : Fin N) : label α N i ∈ window α M :=
    window_mono α hNM (label_mem_window α N i)
  choose e he using fun i ↦ (mem_window_iff α M _).1 (hmem i)
  have he' : Function.Injective e := by
    intro i j hij
    apply label_injective α N
    rw [← he i, ← he j, hij]
  have hmap (i : Fin N) : fourierInjection α N M (b i) = c (e i) := by
    rw [hb, hc, he, fourierInjection_label]
  have ho : Orthonormal ℂ (fourierInjection α N M ∘ b.toBasis) := by
    have heq : fourierInjection α N M ∘ b.toBasis = c ∘ e := funext hmap
    rw [heq]
    exact c.orthonormal.comp e he'
  refine ⟨(LinearMap.isometryOfOrthonormal _ b.orthonormal ho).norm_map, b.toBasis.ext ?_⟩
  intro i
  simp only [b.coe_toBasis, LinearMap.comp_apply, hb, fourierInjection_label]
  exact fourierInjection_planeWaveVec α M L (hN.trans hNM) _ (hmem i).1 (hmem i).2

private def energy (n : ℕ) (q : ℝ) : ℝ :=
  4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * q / n) ^ 2

private def twist (α : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * α)

private theorem laplacian_wave (α : ℝ) (n : ℕ) [NeZero n] (q : ℝ)
    (hq : ∃ k : ℤ, q = α + k) :
    latticeLaplacian n (twist α) (planeWaveVec n (-q)) =
      (energy n q : ℂ) • planeWaveVec n (-q) := by
  have ht : Complex.exp (-2 * Real.pi * Complex.I * ((-q : ℝ) : ℂ)) = twist α := by
    obtain ⟨k, rfl⟩ := hq
    unfold twist
    push_cast
    rw [show -2 * (Real.pi : ℂ) * Complex.I * -(α + k) =
        2 * Real.pi * Complex.I * α + k * (2 * Real.pi * Complex.I) by ring,
      Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have h := laplacian_mulVec_planeWave n (-q)
  rw [ht, show Real.pi * -q / n = -(Real.pi * q / n) by ring,
    Real.sin_neg, neg_sq] at h
  ext i
  exact congrFun h i

private theorem energy_error (n : ℕ) [NeZero n] (q : ℝ) :
    0 ≤ 4 * Real.pi ^ 2 * q ^ 2 - energy n q ∧
      4 * Real.pi ^ 2 * q ^ 2 - energy n q ≤ 4 * Real.pi ^ 4 * q ^ 4 / (3 * (n : ℝ) ^ 2) := by
  let t := Real.pi * q / n
  have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne _))
  have hs : |Real.sin t| ≤ |t| := Real.abs_sin_le_abs
  have h₁ : |t| - |Real.sin t| ≤ |t| ^ 3 / 6 :=
    (abs_sub_abs_le_abs_sub _ _).trans (Real.abs_sub_sin_le t)
  have h₂ : (|t| - |Real.sin t|) * (|t| + |Real.sin t|) ≤
      (|t| ^ 3 / 6) * (2 * |t|) :=
    mul_le_mul h₁ (by linarith) (by positivity) (by positivity)
  have hsq : 0 ≤ t ^ 2 - Real.sin t ^ 2 := by
    nlinarith [sq_abs t, sq_abs (Real.sin t), abs_nonneg t, abs_nonneg (Real.sin t)]
  have hbound : t ^ 2 - Real.sin t ^ 2 ≤ t ^ 4 / 3 := by
    have habs : |t| ^ 4 = t ^ 4 := (Even.pow_abs (by decide : Even 4) t)
    rw [show t ^ 4 = |t| ^ 4 from habs.symm]
    rw [← sq_abs t, ← sq_abs (Real.sin t)]
    nlinarith only [h₂]
  have hscale : 4 * (n : ℝ) ^ 2 * (t ^ 2 - Real.sin t ^ 2) =
      4 * Real.pi ^ 2 * q ^ 2 - energy n q := by
    dsimp [t, energy]
    field_simp
  have hscale' : 4 * (n : ℝ) ^ 2 * (t ^ 4 / 3) =
      4 * Real.pi ^ 4 * q ^ 4 / (3 * (n : ℝ) ^ 2) := by
    dsimp [t]
    field_simp
  rw [← hscale, ← hscale']
  exact ⟨mul_nonneg (by positivity) hsq, mul_le_mul_of_nonneg_left hbound (by positivity)⟩

private theorem energy_diff_bound {N M : ℕ} [NeZero N] [NeZero M] (hNM : N ≤ M) (q : ℝ) :
    |energy M q - energy N q| ≤ 4 * Real.pi ^ 4 * q ^ 4 / (3 * (N : ℝ) ^ 2) := by
  obtain ⟨hN₀, hN₁⟩ := energy_error N q
  obtain ⟨hM₀, hM₁⟩ := energy_error M q
  have hNM' : (N : ℝ) ≤ M := by exact_mod_cast hNM
  have hle : 4 * Real.pi ^ 4 * q ^ 4 / (3 * (M : ℝ) ^ 2) ≤
      4 * Real.pi ^ 4 * q ^ 4 / (3 * (N : ℝ) ^ 2) := by
    gcongr
    exact mul_pos (by norm_num) (pow_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne N))) _)
  exact abs_le.mpr ⟨by linarith [hM₁.trans hle], by linarith⟩

private theorem map_wedge (α : ℝ) (p N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M)
    (q : Fin p → ℝ) (hq : ∀ i, q i ∈ window α N) :
    exteriorPower.map p (fourierInjection α N M) (ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))) =
      ιMulti ℂ p (fun i ↦ planeWaveVec M (-q i)) := by
  rw [map_apply_ιMulti]
  congr 1
  funext i
  exact fourierInjection_planeWaveVec α N M hN _ (hq i).1 (hq i).2

private theorem energy_on_wedge (α : ℝ) (p n : ℕ) [NeZero n]
    (q : Fin p → ℝ) (hq : ∀ i, ∃ k : ℤ, q i = α + k) :
    dGamma p (latticeLaplacian n (twist α)) (ιMulti ℂ p (fun i ↦ planeWaveVec n (-q i))) =
      (∑ i, (energy n (q i) : ℂ)) • ιMulti ℂ p (fun i ↦ planeWaveVec n (-q i)) :=
  dGamma_ιMulti_of_smul fun i ↦ laplacian_wave α n (q i) (hq i)

private theorem norm_energy_commutator (α : ℝ) (p N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M)
    (Q : ℝ) (_hQ : 0 ≤ Q) :
    let V := exteriorPower.map p (fourierInjection α N M)
    letI : NeZero N := ⟨by omega⟩
    letI : NeZero M := ⟨by omega⟩
    let HN := dGamma p (latticeLaplacian N (twist α))
    let HM := dGamma p (latticeLaplacian M (twist α))
    ∀ x ∈ Submodule.span ℂ {x | ∃ q : Fin p → ℝ,
      (∀ i, q i ∈ window α N ∧ |q i| ≤ Q) ∧ x = ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))},
      ‖(HM ∘ₗ V - V ∘ₗ HN) x‖ ≤ 4 * Real.pi ^ 4 / 3 * p * Q ^ 4 / (N : ℝ) ^ 2 * ‖x‖ := by
  intro V HN HM x hx
  let : NeZero N := ⟨by omega⟩
  let : NeZero M := ⟨by omega⟩
  let S : EuclideanSpace ℂ (Fin N) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin M) :=
    { toLinearMap := fourierInjection α N M
      norm_map' := (fourierInjection_isometry_comp α N M M hN hNM le_rfl).1 }
  have hV (y) : ‖V y‖ = ‖y‖ := by
    have hform : ((innerₛₗ ℂ).comp V).compl₂ V = innerₛₗ ℂ := by
      apply eq_innerₛₗ_of_ιMulti
      intro u v
      change ⟪V (ιMulti ℂ p u), V (ιMulti ℂ p v)⟫_ℂ = _
      change ⟪exteriorPower.map p S.toLinearMap (ιMulti ℂ p u),
        exteriorPower.map p S.toLinearMap (ιMulti ℂ p v)⟫_ℂ = _
      simp only [map_apply_ιMulti, inner_ιMulti_ιMulti_complex, Function.comp_apply,
        LinearIsometry.coe_toLinearMap, S.inner_map_map]
    exact (V.isometryOfInner fun u v ↦ congr($hform u v)).norm_map y
  let d (q : ℝ) : ℂ := (↑(energy M q - energy N q) : ℂ)
  let A := dGamma p (S.toLinearMap.adjoint ∘ₗ latticeLaplacian M (twist α) ∘ₗ S.toLinearMap -
    latticeLaplacian N (twist α))
  have ha (q : Fin p → ℝ) (hq : ∀ i, q i ∈ window α N) :
      A (ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))) =
        (∑ i, d (q i)) • ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i)) := by
    apply dGamma_ιMulti_of_smul
    intro i
    have hs : S (planeWaveVec N (-q i)) = planeWaveVec M (-q i) :=
      fourierInjection_planeWaveVec α N M hN _ (hq i).1 (hq i).2
    have hs' : S.toLinearMap.adjoint (planeWaveVec M (-q i)) = planeWaveVec N (-q i) := by
      rw [← hs]
      exact LinearMap.congr_fun S.adjoint_comp_self' _
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearIsometry.coe_toLinearMap,
      hs, laplacian_wave α M _ (hq i).1, map_smul, hs', laplacian_wave α N _ (hq i).1,
      d, Complex.ofReal_sub, sub_smul]
  obtain ⟨b, hb⟩ := exists_window_basis α N
  let w := b.exteriorPowerComplex p
  have hw (J : Set.powersetCard (Fin N) p) :
      w J = ιMulti ℂ p (fun i ↦ planeWaveVec N (-label α N (ofFinEmbEquiv.symm J i))) := by
    rw [b.coe_exteriorPowerComplex, ιMulti_family]
    congr 1
    funext i
    exact hb _
  have hd (J : Set.powersetCard (Fin N) p) : A (w J) =
      (∑ i, d (label α N (ofFinEmbEquiv.symm J i))) • w J := by
    rw [hw]
    exact ha _ fun _ ↦ label_mem_window α N _
  have he : HM ∘ₗ V - V ∘ₗ HN = V ∘ₗ A := by
    apply w.toBasis.ext
    intro J
    simp only [w.coe_toBasis, LinearMap.sub_apply, LinearMap.comp_apply, hd, map_smul]
    rw [hw]
    let q : Fin p → ℝ := fun i ↦ label α N (ofFinEmbEquiv.symm J i)
    have hq (i) : q i ∈ window α N := label_mem_window α N _
    change HM (V (ιMulti ℂ p _)) - V (HN (ιMulti ℂ p _)) =
      (∑ i, d (q i)) • V (ιMulti ℂ p _)
    change dGamma p (latticeLaplacian M (twist α)) (V (ιMulti ℂ p _)) -
      V (dGamma p (latticeLaplacian N (twist α)) (ιMulti ℂ p _)) = _
    rw [energy_on_wedge α p N q (fun i ↦ (hq i).1), map_smul,
      show V (ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))) =
        ιMulti ℂ p (fun i ↦ planeWaveVec M (-q i)) from map_wedge α p N M hN hNM q hq,
      energy_on_wedge α p M q (fun i ↦ (hq i).1), ← sub_smul]
    simp only [d, Complex.ofReal_sub, Finset.sum_sub_distrib]
  let C := 4 * Real.pi ^ 4 / 3 * p * Q ^ 4 / (N : ℝ) ^ 2
  rw [he, LinearMap.comp_apply, hV]
  apply w.norm_apply_le_of_mem_span_eigenvectors A _ hd (C := C) (by positivity)
  refine (Submodule.span_mono ?_) hx
  rintro _ ⟨q, hq, rfl⟩
  refine ⟨∑ i, d (q i), ?_, ha q fun i ↦ (hq i).1⟩
  have hbnd (i : Fin p) : ‖d (q i)‖ ≤ 4 * Real.pi ^ 4 / 3 * Q ^ 4 / (N : ℝ) ^ 2 := by
    rw [show ‖d (q i)‖ = |energy M (q i) - energy N (q i)| by exact Complex.norm_real _]
    refine (energy_diff_bound hNM _).trans ?_
    have hp : (q i) ^ 4 ≤ Q ^ 4 := by
      rw [← Even.pow_abs (by decide : Even 4)]
      gcongr
      exact (hq i).2
    calc
      _ = 4 * Real.pi ^ 4 / 3 * (q i) ^ 4 / (N : ℝ) ^ 2 := by ring
      _ ≤ _ := by gcongr
  calc
    ‖∑ i, d (q i)‖ ≤ ∑ i, ‖d (q i)‖ := norm_sum_le _ _
    _ ≤ ∑ _i : Fin p, 4 * Real.pi ^ 4 / 3 * Q ^ 4 / (N : ℝ) ^ 2 :=
      Finset.sum_le_sum fun i _ ↦ hbnd i
    _ = C := by simp [C]; ring

/-- The sine-squared dispersion, the action on all wedges in the window, and the bound
for the energy commutator on the span of wedges with bounded labels.
`module: fourier-injection.energy` -/
theorem fourierInjection_energy (α : ℝ) (p : ℕ) :
    (∀ (n : ℕ) [NeZero n] (q : ℝ), (∃ k : ℤ, q = α + k) →
      let ε : ℝ := 4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * q / n) ^ 2
      latticeLaplacian n (Complex.exp (2 * Real.pi * Complex.I * α)) (planeWaveVec n (-q)) =
        (ε : ℂ) • planeWaveVec n (-q) ∧
        0 ≤ 4 * Real.pi ^ 2 * q ^ 2 - ε ∧
        4 * Real.pi ^ 2 * q ^ 2 - ε ≤ 4 * Real.pi ^ 4 * q ^ 4 / (3 * (n : ℝ) ^ 2)) ∧
    ∀ (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M),
      letI : NeZero N := ⟨by omega⟩
      letI : NeZero M := ⟨by omega⟩
      let V := exteriorPower.map p (fourierInjection α N M)
      let HN := dGamma p (latticeLaplacian N (Complex.exp (2 * Real.pi * Complex.I * α)))
      let HM := dGamma p (latticeLaplacian M (Complex.exp (2 * Real.pi * Complex.I * α)))
      (∀ q : Fin p → ℝ, (∀ i, (∃ k : ℤ, q i = α + k) ∧
        q i ∈ Set.Ioc (-(N : ℝ) / 2) (N / 2)) →
        V (ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))) =
          ιMulti ℂ p (fun i ↦ planeWaveVec M (-q i))) ∧
      ∀ Q : ℝ, 0 ≤ Q → ∀ x ∈ Submodule.span ℂ {x | ∃ q : Fin p → ℝ,
        (∀ i, ((∃ k : ℤ, q i = α + k) ∧ q i ∈ Set.Ioc (-(N : ℝ) / 2) (N / 2)) ∧
          |q i| ≤ Q) ∧ x = ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))},
        ‖(HM ∘ₗ V - V ∘ₗ HN) x‖ ≤ 4 * Real.pi ^ 4 / 3 * p * Q ^ 4 / (N : ℝ) ^ 2 * ‖x‖ := by
  refine ⟨fun n _ q hq ↦ ⟨laplacian_wave α n q hq, energy_error n q⟩, ?_⟩
  intro N M hN hNM
  exact ⟨map_wedge α p N M hN hNM, norm_energy_commutator α p N M hN hNM⟩

private def labels (α : ℝ) (n : ℕ) : Fin n ↪o ℝ :=
  OrderEmbedding.ofStrictMono (fun i ↦ label α n i.rev) (by
    intro i j hij
    have hr : j.rev < i.rev := Fin.rev_lt_rev.mpr hij
    have hr' : ((j.rev : ℕ) : ℝ) < (i.rev : ℕ) := by exact_mod_cast hr
    exact sub_lt_sub_left hr' _)

private def windowFinset (α : ℝ) (n : ℕ) : Finset ℝ :=
  Finset.univ.map (labels α n).toEmbedding

private theorem mem_windowFinset {α : ℝ} {n : ℕ} {q : ℝ} :
    q ∈ windowFinset α n ↔ q ∈ window α n := by
  rw [mem_window_iff]
  simp only [windowFinset, Finset.mem_map, Finset.mem_univ, true_and]
  refine ⟨fun ⟨i, hi⟩ ↦ ⟨i.rev, hi⟩, fun ⟨i, hi⟩ ↦ ⟨i.rev, ?_⟩⟩
  change label α n i.rev.rev = q
  rwa [Fin.rev_rev]

private theorem windowFinset_card (α : ℝ) (n : ℕ) : (windowFinset α n).card = n := by
  simp [windowFinset]

private abbrev groundIndex (α : ℝ) (p n : ℕ) :=
  {J : Set.powersetCard ℝ p // J.1 ⊆ windowFinset α n}

private def windowIndexEquiv (α : ℝ) (p n : ℕ) :
    Set.powersetCard (Fin n) p ≃ groundIndex α p n := by
  classical
  let e := (labels α n).toEmbedding
  let f (J : Set.powersetCard (Fin n) p) : groundIndex α p n :=
    ⟨Set.powersetCard.map p e J, Finset.map_subset_map.mpr (Finset.subset_univ _)⟩
  refine Equiv.ofBijective f ⟨?_, ?_⟩
  · intro J K h
    exact Subtype.ext (Finset.map_injective e (congrArg (fun x : groundIndex α p n ↦ x.1.1) h))
  · intro J
    let A := J.1.1.preimage e e.injective.injOn
    have he : A.map e = J.1.1 := by
      rw [Finset.map_eq_image, Finset.image_preimage]
      apply Finset.filter_eq_self.mpr
      intro q hq
      obtain ⟨i, _, hi⟩ := Finset.mem_map.mp (J.2 hq)
      exact ⟨i, hi⟩
    refine ⟨ofCard (show A.card = p from ?_), Subtype.ext (Subtype.ext he)⟩
    rw [← Finset.card_map (f := e), he]
    exact J.1.2

private def windowWedge (p n : ℕ) (J : Set.powersetCard ℝ p) :
    ⋀[ℂ]^p (EuclideanSpace ℂ (Fin n)) :=
  ιMulti_family ℂ p (fun q ↦ planeWaveVec n (-q)) J

private theorem exists_window_wedge_basis (α : ℝ) (p n : ℕ) [NeZero n] :
    ∃ b : OrthonormalBasis (Set.powersetCard (Fin n) p) ℂ (⋀[ℂ]^p (EuclideanSpace ℂ (Fin n))),
      ∀ J, b J = windowWedge p n (windowIndexEquiv α p n J).1 := by
  obtain ⟨b, hb⟩ := exists_window_basis α n
  let c := b.reindex Fin.revPerm
  refine ⟨c.exteriorPowerComplex p, fun J ↦ ?_⟩
  rw [c.coe_exteriorPowerComplex, ιMulti_family, windowWedge, ιMulti_family]
  have he : (labels α n) ∘ (ofFinEmbEquiv.symm J) =
      ⇑(ofFinEmbEquiv.symm (windowIndexEquiv α p n J).1) := by
    refine Finset.orderEmbOfFin_unique _ (fun i ↦ ?_) ((labels α n).strictMono.comp
      (ofFinEmbEquiv.symm J).strictMono)
    change labels α n (ofFinEmbEquiv.symm J i) ∈ J.1.map (labels α n).toEmbedding
    exact Finset.mem_map.mpr ⟨_, (mem_range_ofFinEmbEquiv_symm_iff_mem J _).1 ⟨i, rfl⟩, rfl⟩
  congr 1
  funext i
  change (b.reindex Fin.revPerm) (ofFinEmbEquiv.symm J i) =
    planeWaveVec n (-ofFinEmbEquiv.symm (windowIndexEquiv α p n J).1 i)
  rw [OrthonormalBasis.reindex_apply, hb]
  exact congrArg (fun q : ℝ ↦ planeWaveVec n (-q)) (congrFun he i)

private theorem abs_le_of_mem_window {α : ℝ} {n : ℕ} {q : ℝ} (h : q ∈ window α n) :
    |q| ≤ (n : ℝ) / 2 := abs_le.mpr ⟨by simpa only [neg_div] using h.2.1.le, h.2.2⟩

private theorem energy_abs (n : ℕ) (q : ℝ) : energy n |q| = energy n q := by
  by_cases h : 0 ≤ q
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg (lt_of_not_ge h)]
    unfold energy
    rw [show Real.pi * -q / n = -(Real.pi * q / n) by ring, Real.sin_neg, neg_sq]

private theorem energy_strictMono (n : ℕ) (hn : 1 ≤ n) :
    StrictMonoOn (energy n) (Set.Icc 0 ((n : ℝ) / 2)) := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (show n ≠ 0 by omega)
  have hp := Real.pi_pos
  intro a ha b hb hab
  have h (x : ℝ) (hx : x ∈ Set.Icc 0 ((n : ℝ) / 2)) :
      Real.pi * x / n ∈ Set.Icc 0 (Real.pi / 2) := by
    refine ⟨div_nonneg (mul_nonneg hp.le hx.1) hn'.le, (div_le_iff₀ hn').2 ?_⟩
    have := hx.2
    nlinarith
  have hsa := h a ha
  have hsb := h b hb
  have hsin := Real.strictMonoOn_sin
    ⟨by linarith [hsa.1], hsa.2⟩ ⟨by linarith [hsb.1], hsb.2⟩
    (div_lt_div_of_pos_right (mul_lt_mul_of_pos_left hab hp) hn')
  have ha₀ := Real.sin_nonneg_of_nonneg_of_le_pi hsa.1 (by linarith [hsa.2])
  unfold energy
  exact mul_lt_mul_of_pos_left (pow_lt_pow_left₀ hsin ha₀ (by decide)) (by positivity)

private def cutMin (α : ℝ) (p : ℕ) (A : Finset ℝ) : Prop :=
  (∀ q ∈ windowFinset α p \ A, q = (p : ℝ) / 2) ∧
  (∀ q ∈ A \ windowFinset α p, q = -(p : ℝ) / 2)

private theorem compare_cut (α : ℝ) (p : ℕ) (A : Finset ℝ) (hc : A.card = p)
    (hcoset : ∀ q ∈ A, ∃ k : ℤ, q = α + k) (B : Set ℝ)
    (hB : ∀ q ∈ A ∪ windowFinset α p, |q| ∈ B) (hpB : (p : ℝ) / 2 ∈ B)
    (f : ℝ → ℝ) (hf : StrictMonoOn f B) :
    (∑ q ∈ windowFinset α p, f |q|) ≤ ∑ q ∈ A, f |q| ∧
      ((∑ q ∈ A, f |q|) = (∑ q ∈ windowFinset α p, f |q|) ↔ cutMin α p A) := by
  classical
  let S := windowFinset α p
  let r : ℝ := p / 2
  have hs (q) (hq : q ∈ S \ A) : q ∈ window α p :=
    mem_windowFinset.mp (Finset.mem_sdiff.mp hq).1
  have ha (q) (hq : q ∈ A \ S) : q ∉ Set.Ioc (-r) r := by
    intro h
    exact (Finset.mem_sdiff.mp hq).2 (mem_windowFinset.mpr
      ⟨hcoset q (Finset.mem_sdiff.mp hq).1, by simpa [r, neg_div] using h⟩)
  have hsa (q) (hq : q ∈ S \ A) : |q| ∈ B :=
    hB q (Finset.mem_union_right A (Finset.mem_sdiff.mp hq).1)
  have haa (q) (hq : q ∈ A \ S) : |q| ∈ B :=
    hB q (Finset.mem_union_left S (Finset.mem_sdiff.mp hq).1)
  have hl (q) (hq : q ∈ A \ S) : r ≤ |q| := by
    by_contra! h
    exact ha q hq ⟨(abs_lt.mp h).1, (abs_lt.mp h).2.le⟩
  obtain ⟨hle, he⟩ := Finset.sum_cut ((windowFinset_card α p).trans hc.symm)
    (fun q ↦ f |q|) (f r)
    (fun q hq ↦ hf.monotoneOn (hsa q hq) hpB (abs_le_of_mem_window (hs q hq)))
    (fun q hq ↦ hf.monotoneOn hpB (haa q hq) (hl q hq))
  refine ⟨hle, he.trans ?_⟩
  constructor
  · rintro ⟨hS, hA⟩
    refine ⟨fun q hq ↦ ?_, fun q hq ↦ ?_⟩
    · rcases abs_choice q with h | h <;> have heq := hf.injOn (hsa q hq) hpB (hS q hq)
      · linarith
      · have := (hs q hq).2.1
        linarith
    · rcases abs_choice q with h | h <;> have heq := hf.injOn (haa q hq) hpB (hA q hq)
      · exfalso
        apply ha q hq
        have hr : 0 ≤ r := by positivity
        have hpp : 0 < r := by
          by_contra! hh
          have hp : p = 0 := by
            have : (p : ℝ) = 0 := by dsimp [r] at *; linarith
            exact_mod_cast this
          have he : A = ∅ := Finset.card_eq_zero.mp (hc.trans hp)
          simp [he] at hq
        dsimp [r] at hpp ⊢
        exact ⟨by linarith, by linarith⟩
      · linarith
  · rintro ⟨hS, hA⟩
    have hr : 0 ≤ r := by positivity
    exact ⟨fun q hq ↦ by rw [hS q hq, abs_of_nonneg hr],
      fun q hq ↦ by rw [hA q hq, neg_div, abs_neg, abs_of_nonneg hr]⟩

private def minimumSets (α : ℝ) (p n : ℕ) : Set (Set.powersetCard ℝ p) :=
  {J | J.1 ⊆ windowFinset α n ∧ cutMin α p J.1}

private def groundEnergy (α : ℝ) (p n : ℕ) : ℝ :=
  ∑ q ∈ windowFinset α p, energy n q

private theorem windowFinset_mono (α : ℝ) {p n : ℕ} (h : p ≤ n) :
    windowFinset α p ⊆ windowFinset α n :=
  fun _ hq ↦ mem_windowFinset.mpr (window_mono α h (mem_windowFinset.mp hq))

private theorem compare_energy (α : ℝ) (p n : ℕ) (hn : 1 ≤ n) (hp : p ≤ n)
    (J : Set.powersetCard ℝ p) (hJ : J.1 ⊆ windowFinset α n) :
    groundEnergy α p n ≤ ∑ q ∈ J.1, energy n q ∧
      ((∑ q ∈ J.1, energy n q) = groundEnergy α p n ↔ cutMin α p J.1) := by
  classical
  simpa only [energy_abs, groundEnergy] using compare_cut α p J.1 J.2
    (fun q hq ↦ (mem_windowFinset.mp (hJ hq)).1) (Set.Icc 0 ((n : ℝ) / 2))
    (fun q hq ↦ ⟨abs_nonneg _, abs_le_of_mem_window (mem_windowFinset.mp
      ((Finset.union_subset hJ (windowFinset_mono α hp)) hq))⟩)
    ⟨by positivity, by gcongr⟩ (energy n) (energy_strictMono n hn)

private theorem compare_radii (α : ℝ) (p : ℕ) (J : Set.powersetCard ℝ p)
    (hJ : ∀ q ∈ J.1, ∃ k : ℤ, q = α + k) :
    (∑ q ∈ windowFinset α p, |q|) ≤ ∑ q ∈ J.1, |q| ∧
      ((∑ q ∈ J.1, |q|) = (∑ q ∈ windowFinset α p, |q|) ↔ cutMin α p J.1) := by
  classical
  exact compare_cut α p J.1 J.2 hJ Set.univ (fun _ _ ↦ trivial) trivial id
    (strictMono_id.strictMonoOn _)

private theorem sum_on_wedge (p n : ℕ) [NeZero n] (α : ℝ) (J : Set.powersetCard ℝ p)
    (hJ : J.1 ⊆ windowFinset α n) :
    dGamma p (latticeLaplacian n (twist α)) (windowWedge p n J) =
      (↑(∑ q ∈ J.1, energy n q) : ℂ) • windowWedge p n J := by
  have he : ∑ q ∈ J.1, energy n q = ∑ i, energy n (ofFinEmbEquiv.symm J i) := by
    conv_lhs => rw [← J.1.map_orderEmbOfFin_univ J.2, Finset.sum_map]
    rfl
  rw [he, Complex.ofReal_sum]
  exact energy_on_wedge α p n _ fun i ↦
    (mem_windowFinset.mp (hJ ((mem_range_ofFinEmbEquiv_symm_iff_mem J _).1 ⟨i, rfl⟩))).1

private theorem ground_spectral (α : ℝ) (p n : ℕ) (hn : 1 ≤ n) (hp : p ≤ n) :
    letI : NeZero n := ⟨by omega⟩
    let H := dGamma p (latticeLaplacian n (twist α))
    IsLeast {t : ℝ | Module.End.HasEigenvalue H (t : ℂ)} (groundEnergy α p n) ∧
      Module.End.eigenspace H (groundEnergy α p n : ℂ) =
        Submodule.span ℂ (windowWedge p n '' minimumSets α p n) ∧
      Module.finrank ℂ (Module.End.eigenspace H (groundEnergy α p n : ℂ)) =
        (minimumSets α p n).ncard := by
  classical
  intro H
  let : NeZero n := ⟨by omega⟩
  obtain ⟨b, hb⟩ := exists_window_wedge_basis α p n
  let e := windowIndexEquiv α p n
  let d (I : Set.powersetCard (Fin n) p) : ℂ := ↑(∑ q ∈ (e I).1.1, energy n q)
  have hd (I) : H (b I) = d I • b I := by
    rw [hb]
    exact sum_on_wedge p n α (e I).1 (e I).2
  have hE (I) : groundEnergy α p n ≤ ∑ q ∈ (e I).1.1, energy n q :=
    (compare_energy α p n hn hp _ (e I).2).1
  have hmin (I) : d I = (groundEnergy α p n : ℂ) ↔ (e I).1 ∈ minimumSets α p n :=
    Complex.ofReal_injective.eq_iff.trans
      ((compare_energy α p n hn hp _ (e I).2).2.trans (by simp [minimumSets, (e I).2]))
  let I₀ : groundIndex α p n := ⟨ofCard (windowFinset_card α p), windowFinset_mono α hp⟩
  have hI₀ : d (e.symm I₀) = (groundEnergy α p n : ℂ) := by simp [d, I₀, groundEnergy]
  have hs : b '' {I | d I = (groundEnergy α p n : ℂ)} =
      windowWedge p n '' minimumSets α p n := by
    ext x
    constructor
    · rintro ⟨I, hI, rfl⟩
      exact ⟨(e I).1, (hmin I).1 hI, (hb I).symm⟩
    · rintro ⟨J, hJ, rfl⟩
      let I := e.symm ⟨J, hJ.1⟩
      have hI : e I = ⟨J, hJ.1⟩ := e.apply_symm_apply _
      refine ⟨I, (hmin _).2 (by simpa only [hI] using hJ), ?_⟩
      rw [hb, show windowIndexEquiv α p n I = e I from rfl, hI]
  have hncard : ({I | d I = (groundEnergy α p n : ℂ)} :
      Set (Set.powersetCard (Fin n) p)).ncard = (minimumSets α p n).ncard := by
    refine Set.BijOn.ncard_eq (f := fun I ↦ (e I).1) ⟨fun I hI ↦ (hmin I).1 hI, ?_, ?_⟩
    · intro I _ J _ h
      exact e.injective (Subtype.ext h)
    · intro J hJ
      let I := e.symm ⟨J, hJ.1⟩
      have hI : e I = ⟨J, hJ.1⟩ := e.apply_symm_apply _
      exact ⟨I, (hmin _).2 (by simpa only [hI] using hJ), congrArg Subtype.val hI⟩
  have hei := b.toBasis.hasEigenvalue_iff_of_diagonal H d hd
  refine ⟨⟨(hei _).2 ⟨e.symm I₀, hI₀⟩, ?_⟩, ?_, ?_⟩
  · intro t ht
    obtain ⟨I, hI⟩ := (hei (t : ℂ)).1 ht
    exact (hE I).trans_eq (Complex.ofReal_injective hI)
  · rw [b.toBasis.eigenspace_eq_span_of_diagonal H d hd, b.coe_toBasis, hs]
  · rw [b.toBasis.eigenspace_eq_span_of_diagonal H d hd, b.coe_toBasis,
      finrank_span_set_eq_ncard (b.orthonormal.linearIndependent.linearIndepOn_id.mono
        (Set.image_subset_range _ _)),
      Set.ncard_image_of_injective _ b.orthonormal.linearIndependent.injective, hncard]

private theorem cutMin_other (α : ℝ) (p : ℕ) {A : Finset ℝ} (hc : A.card = p)
    (hcut : cutMin α p A) (hne : A ≠ windowFinset α p) :
    let r : ℝ := p / 2
    r ∈ windowFinset α p ∧ -r ∈ A ∧
      A = insert (-r) ((windowFinset α p).erase r) := by
  classical
  intro r
  let S := windowFinset α p
  have hc' : S.card = A.card := (windowFinset_card α p).trans hc.symm
  obtain ⟨a, ha⟩ := Finset.sdiff_nonempty.mpr
    (fun hs ↦ hne (Finset.eq_of_subset_of_card_le hs hc'.ge).symm)
  obtain ⟨b, hb⟩ := Finset.sdiff_nonempty.mpr
    (fun hs ↦ hne (Finset.eq_of_subset_of_card_le hs hc'.le))
  have hs := Finset.mem_sdiff.mp ha
  have ht := Finset.mem_sdiff.mp hb
  have hsa : a = r := hcut.1 a ha
  have htb : b = -r := by simpa only [neg_div] using hcut.2 b hb
  rw [hsa] at hs
  rw [htb] at ht
  refine ⟨hs.1, ht.1, ?_⟩
  ext q
  rw [Finset.mem_insert, Finset.mem_erase]
  constructor
  · intro hq
    by_cases h : q ∈ S
    · exact Or.inr ⟨fun he ↦ hs.2 (he ▸ hq), h⟩
    · exact Or.inl (by simpa only [neg_div] using hcut.2 q (Finset.mem_sdiff.mpr ⟨hq, h⟩))
  · rintro (rfl | ⟨hq, hqS⟩)
    · exact ht.1
    · by_contra hn
      exact hq (hcut.1 q (Finset.mem_sdiff.mpr ⟨hqS, hn⟩))

private theorem tie_iff (α : ℝ) (p : ℕ) :
    (∃ k : ℤ, (p : ℝ) / 2 = α + k) ↔
      ((∃ k : ℤ, α = k) ∧ Even p) ∨ ((∃ k : ℤ, α = (1 : ℝ) / 2 + k) ∧ Odd p) := by
  constructor
  · rintro ⟨k, hk⟩
    rcases Nat.even_or_odd p with ⟨a, ha⟩ | ⟨a, ha⟩
    · left
      refine ⟨⟨(a : ℤ) - k, ?_⟩, ⟨a, ha⟩⟩
      have har : (p : ℝ) = a + a := by exact_mod_cast ha
      push_cast
      linarith
    · right
      refine ⟨⟨(a : ℤ) - k, ?_⟩, ⟨a, ha⟩⟩
      have har : (p : ℝ) = 2 * a + 1 := by exact_mod_cast ha
      push_cast
      linarith
  · rintro (⟨⟨k, hk⟩, ⟨a, ha⟩⟩ | ⟨⟨k, hk⟩, ⟨a, ha⟩⟩)
    · refine ⟨(a : ℤ) - k, ?_⟩
      have har : (p : ℝ) = a + a := by exact_mod_cast ha
      push_cast
      linarith
    · refine ⟨(a : ℤ) - k, ?_⟩
      have har : (p : ℝ) = 2 * a + 1 := by exact_mod_cast ha
      push_cast
      linarith

open Classical in
private theorem minimumSets_card (α : ℝ) (p n : ℕ) (hp : p ≤ n) :
    (minimumSets α p n).ncard =
      if p < n ∧ 1 ≤ p ∧ (∃ k : ℤ, (p : ℝ) / 2 = α + k) then 2 else 1 := by
  classical
  let r : ℝ := p / 2
  let S := windowFinset α p
  let J₀ : Set.powersetCard ℝ p := ofCard (windowFinset_card α p)
  have hJ₀ : J₀ ∈ minimumSets α p n := ⟨windowFinset_mono α hp, by simp [cutMin, J₀]⟩
  have hother (J : Set.powersetCard ℝ p) (hJ : J ∈ minimumSets α p n) (hne : J ≠ J₀) :=
    cutMin_other α p J.2 hJ.2 (fun h ↦ hne (Subtype.ext h))
  have htie (J : Set.powersetCard ℝ p) (hJ : J ∈ minimumSets α p n) (hne : J ≠ J₀) :
      p < n ∧ 1 ≤ p ∧ (∃ k : ℤ, r = α + k) := by
    obtain ⟨hr, hneg, _⟩ := hother J hJ hne
    have hn' := (mem_windowFinset.mp (hJ.1 hneg)).2.1
    have hp' := (mem_windowFinset.mp hr).2.1
    have h₁ : (p : ℝ) < n := by linarith
    have h₂ : (0 : ℝ) < p := by linarith
    exact ⟨by exact_mod_cast h₁, by exact_mod_cast h₂, (mem_windowFinset.mp hr).1⟩
  split_ifs with h
  · obtain ⟨hpn, hp₀, k, hk⟩ := h
    have hpr : (0 : ℝ) < p := by exact_mod_cast hp₀
    have hnr : (p : ℝ) < n := by exact_mod_cast hpn
    have hr : r ∈ S := mem_windowFinset.mpr ⟨⟨k, hk⟩, by dsimp [r]; exact ⟨by linarith, le_rfl⟩⟩
    have hneg : -r ∉ S := fun hq ↦ (lt_irrefl _)
      (by simpa only [neg_div] using (mem_windowFinset.mp hq).2.1)
    have hnegN : -r ∈ windowFinset α n := by
      refine mem_windowFinset.mpr ⟨⟨k - (p : ℤ), ?_⟩, ?_⟩
      · push_cast
        dsimp [r] at hk ⊢
        linarith
      · dsimp [r]
        exact ⟨by linarith, by linarith⟩
    let T := insert (-r) (S.erase r)
    have hc : T.card = p := by
      dsimp [T]
      rw [Finset.card_insert_of_notMem (fun hh ↦ hneg (Finset.mem_of_mem_erase hh)),
        Finset.card_erase_of_mem hr, windowFinset_card]
      omega
    let J₁ : Set.powersetCard ℝ p := ofCard hc
    have hJ₁ : J₁ ∈ minimumSets α p n := by
      refine ⟨Finset.insert_subset_iff.mpr ⟨hnegN, (Finset.erase_subset _ _).trans
        (windowFinset_mono α hp)⟩, ?_⟩
      constructor
      · intro q hq
        have hmem := Finset.mem_sdiff.mp hq
        by_contra hq'
        exact hmem.2 (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hq', hmem.1⟩))
      · intro q hq
        obtain ⟨hq', hqS⟩ := Finset.mem_sdiff.mp hq
        rcases Finset.mem_insert.mp hq' with he | he
        · simpa only [neg_div] using he
        · exact (hqS (Finset.mem_of_mem_erase he)).elim
    have hne : J₁ ≠ J₀ := by
      intro he
      have hm : -r ∈ J₁.1 := Finset.mem_insert_self _ _
      rw [he] at hm
      exact hneg hm
    have he : minimumSets α p n = {J₁, J₀} := by
      ext J
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
      constructor
      · intro hJ
        by_cases hJ' : J = J₀
        · exact Or.inr hJ'
        · exact Or.inl (Subtype.ext (hother J hJ hJ').2.2)
      · rintro (rfl | rfl)
        exacts [hJ₁, hJ₀]
    rw [he, Set.ncard_pair hne]
  · have he : minimumSets α p n = {J₀} := by
      ext J
      exact ⟨fun hJ ↦ by
        by_contra hJ'
        exact h (htie J hJ hJ'), fun hJ ↦ (Set.mem_singleton_iff.mp hJ).symm ▸ hJ₀⟩
    rw [he, Set.ncard_singleton]

private theorem map_windowWedge (α : ℝ) (p N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M)
    (J : Set.powersetCard ℝ p) (hJ : J.1 ⊆ windowFinset α N) :
    exteriorPower.map p (fourierInjection α N M) (windowWedge p N J) = windowWedge p M J :=
  map_wedge α p N M hN hNM _ fun i ↦
    mem_windowFinset.mp (hJ ((mem_range_ofFinEmbEquiv_symm_iff_mem J _).1 ⟨i, rfl⟩))

private theorem minimumSets_mono (α : ℝ) (p : ℕ) {N M : ℕ} (hNM : N ≤ M) :
    minimumSets α p N ⊆ minimumSets α p M :=
  fun _ hJ ↦ ⟨hJ.1.trans (windowFinset_mono α hNM), hJ.2⟩

private theorem minimumSets_eq (α : ℝ) (p : ℕ) {N M : ℕ} (hp : p < N) (hNM : N ≤ M) :
    minimumSets α p N = minimumSets α p M := by
  classical
  refine Set.Subset.antisymm (minimumSets_mono α p hNM) ?_
  intro J hJ
  refine ⟨fun q hq ↦ ?_, hJ.2⟩
  by_cases hS : q ∈ windowFinset α p
  · exact windowFinset_mono α hp.le hS
  · have hq' := hJ.2.2 q (Finset.mem_sdiff.mpr ⟨hq, hS⟩)
    have hn' : (p : ℝ) < N := by exact_mod_cast hp
    have hcoset := (mem_windowFinset.mp (hJ.1 hq)).1
    exact mem_windowFinset.mpr ⟨hcoset, by exact ⟨by linarith, by linarith⟩⟩

private theorem ground_transfer (α : ℝ) (p N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (hp : p ≤ N) :
    letI : NeZero N := ⟨by omega⟩
    letI : NeZero M := ⟨by omega⟩
    let V := exteriorPower.map p (fourierInjection α N M)
    let GN := Module.End.eigenspace (dGamma p (latticeLaplacian N (twist α)))
      (groundEnergy α p N : ℂ)
    let GM := Module.End.eigenspace (dGamma p (latticeLaplacian M (twist α)))
      (groundEnergy α p M : ℂ)
    (p < N → GN.map V = GM) ∧ (p = N → GN.map V ≤ GM) := by
  intro V GN GM
  have hs : GN.map V = Submodule.span ℂ (windowWedge p M '' minimumSets α p N) := by
    change (Module.End.eigenspace _ _).map V = _
    rw [(ground_spectral α p N hN hp).2.1, Submodule.map_span, Set.image_image]
    congr 1
    exact Set.image_congr (fun J hJ ↦ map_windowWedge α p N M hN hNM J hJ.1)
  have ht : GM = Submodule.span ℂ (windowWedge p M '' minimumSets α p M) :=
    (ground_spectral α p M (hN.trans hNM) (hp.trans hNM)).2.1
  rw [hs, ht]
  exact ⟨fun h ↦ by rw [minimumSets_eq α p h hNM], fun _ ↦
    Submodule.span_mono (Set.image_mono (minimumSets_mono α p hNM))⟩

open Classical in
/-- The ground eigenspace is generated by the wedges of minimum total radius, equivalently
of minimum total dispersion. Its dimension is two exactly at the partially filled ties, and
its image under Fourier injection is the target ground space for `p < N` and is contained
in it for `p = N`. `module: fourier-injection.ground` -/
theorem fourierInjection_ground (α : ℝ) (p : ℕ) :
    ∃ E : ℕ → ℝ,
      (∀ (n : ℕ) (hn : 1 ≤ n) (hp : p ≤ n),
        letI : NeZero n := ⟨by omega⟩
        let H := dGamma p (latticeLaplacian n (Complex.exp (2 * Real.pi * Complex.I * α)))
        let G := Module.End.eigenspace H (E n : ℂ)
        let W : Set (Set.powersetCard ℝ p) := {J | ∀ q ∈ J.1,
          (∃ k : ℤ, q = α + k) ∧ q ∈ Set.Ioc (-(n : ℝ) / 2) (n / 2)}
        let R := fun J : Set.powersetCard ℝ p ↦ ∑ q ∈ J.1, |q|
        let D := fun J : Set.powersetCard ℝ p ↦
          ∑ q ∈ J.1, 4 * (n : ℝ) ^ 2 * Real.sin (Real.pi * q / n) ^ 2
        IsLeast {t : ℝ | Module.End.HasEigenvalue H (t : ℂ)} (E n) ∧
        (∀ J ∈ W, IsLeast (R '' W) (R J) ↔ IsLeast (D '' W) (D J)) ∧
        G = Submodule.span ℂ ((ιMulti_family ℂ p (fun q : ℝ ↦ planeWaveVec n (-q))) ''
          {J ∈ W | IsLeast (R '' W) (R J)}) ∧
        Module.finrank ℂ G = if p < n ∧ 1 ≤ p ∧
          (((∃ k : ℤ, α = k) ∧ Even p) ∨ ((∃ k : ℤ, α = (1 : ℝ) / 2 + k) ∧ Odd p))
          then 2 else 1) ∧
      ∀ (N M : ℕ) (hN : 1 ≤ N) (hNM : N ≤ M) (_hp : p ≤ N),
        letI : NeZero N := ⟨by omega⟩
        letI : NeZero M := ⟨by omega⟩
        let V := exteriorPower.map p (fourierInjection α N M)
        let γ := Complex.exp (2 * Real.pi * Complex.I * α)
        let GN := Module.End.eigenspace (dGamma p (latticeLaplacian N γ)) (E N : ℂ)
        let GM := Module.End.eigenspace (dGamma p (latticeLaplacian M γ)) (E M : ℂ)
        (p < N → GN.map V = GM) ∧ (p = N → GN.map V ≤ GM) := by
  classical
  refine ⟨groundEnergy α p, ?_, ground_transfer α p⟩
  intro n hn hp H G W R D
  let : NeZero n := ⟨by omega⟩
  obtain ⟨hE, hG, hdim⟩ := ground_spectral α p n hn hp
  have hw (J : Set.powersetCard ℝ p) : J ∈ W ↔ J.1 ⊆ windowFinset α n :=
    ⟨fun h q hq ↦ mem_windowFinset.mpr (h q hq), fun h q hq ↦ mem_windowFinset.mp (h hq)⟩
  let J₀ : Set.powersetCard ℝ p := ofCard (windowFinset_card α p)
  have hJ₀ : J₀ ∈ W := (hw _).2 (windowFinset_mono α hp)
  have hR (J : Set.powersetCard ℝ p) (hJ : J ∈ W) :
      IsLeast (R '' W) (R J) ↔ cutMin α p J.1 := by
    have hc (K : Set.powersetCard ℝ p) (hK : K ∈ W) :=
      compare_radii α p K (fun q hq ↦ (hK q hq).1)
    refine ⟨fun h ↦ (hc J hJ).2.1 (le_antisymm (h.2 ⟨J₀, hJ₀, rfl⟩) (hc J hJ).1),
      fun h ↦ ⟨⟨J, hJ, rfl⟩, ?_⟩⟩
    rintro _ ⟨K, hK, rfl⟩
    exact ((hc J hJ).2.2 h).le.trans (hc K hK).1
  have hD (J : Set.powersetCard ℝ p) (hJ : J ∈ W) :
      IsLeast (D '' W) (D J) ↔ cutMin α p J.1 := by
    have hc (K : Set.powersetCard ℝ p) (hK : K ∈ W) := compare_energy α p n hn hp K ((hw _).1 hK)
    refine ⟨fun h ↦ (hc J hJ).2.1 (le_antisymm (h.2 ⟨J₀, hJ₀, rfl⟩) (hc J hJ).1),
      fun h ↦ ⟨⟨J, hJ, rfl⟩, ?_⟩⟩
    rintro _ ⟨K, hK, rfl⟩
    exact ((hc J hJ).2.2 h).le.trans (hc K hK).1
  refine ⟨hE, fun J hJ ↦ (hR J hJ).trans (hD J hJ).symm, ?_, ?_⟩
  · have hs : {J ∈ W | IsLeast (R '' W) (R J)} = minimumSets α p n := by
      ext J
      exact ⟨fun h ↦ ⟨(hw J).1 h.1, (hR J h.1).1 h.2⟩,
        fun h ↦ ⟨(hw J).2 h.1, (hR J ((hw J).2 h.1)).2 h.2⟩⟩
    rw [hs]
    exact hG
  · change Module.finrank ℂ (Module.End.eigenspace
      (dGamma p (latticeLaplacian n (twist α))) (groundEnergy α p n : ℂ)) = _
    rw [hdim, minimumSets_card α p n hp]
    simp only [tie_iff]

private def limitingEnergy (α : ℝ) (p : ℕ) : ℝ :=
  4 * Real.pi ^ 2 * ∑ q ∈ windowFinset α p, q ^ 2

private theorem limitingEnergy_least (α : ℝ) (p : ℕ) :
    IsLeast ((fun J : Set.powersetCard ℝ p ↦ 4 * Real.pi ^ 2 * ∑ q ∈ J.1, q ^ 2) ''
      {J | ∀ q ∈ J.1, ∃ k : ℤ, q = α + k}) (limitingEnergy α p) := by
  classical
  let J₀ : Set.powersetCard ℝ p := ofCard (windowFinset_card α p)
  refine ⟨⟨J₀, fun _ hq ↦ (mem_windowFinset.mp hq).1, rfl⟩, ?_⟩
  rintro _ ⟨J, hJ, rfl⟩
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hc := (compare_cut α p J.1 J.2 hJ (Set.Ici 0) (fun _ _ ↦ abs_nonneg _)
    (by exact div_nonneg (Nat.cast_nonneg _) (by norm_num)) (fun x ↦ x ^ 2)
    (fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha (by decide))).1
  simpa only [sq_abs] using hc

private theorem groundEnergy_error (α : ℝ) (p n : ℕ) (hn : 1 ≤ n) :
    |groundEnergy α p n - limitingEnergy α p| ≤
      (Real.pi ^ 4 * (p : ℝ) ^ 5 / 12) / (n : ℝ) ^ 2 := by
  classical
  let : NeZero n := ⟨by omega⟩
  let S := windowFinset α p
  have he : limitingEnergy α p - groundEnergy α p n =
      ∑ q ∈ S, (4 * Real.pi ^ 2 * q ^ 2 - energy n q) := by
    rw [limitingEnergy, groundEnergy, Finset.mul_sum, Finset.sum_sub_distrib]
  rw [abs_sub_comm, he, abs_of_nonneg (Finset.sum_nonneg fun q _ ↦ (energy_error n q).1)]
  calc
    _ ≤ ∑ _q ∈ S, 4 * Real.pi ^ 4 * ((p : ℝ) / 2) ^ 4 / (3 * (n : ℝ) ^ 2) := by
      refine Finset.sum_le_sum fun q hq ↦ (energy_error n q).2.trans ?_
      have h := abs_le_of_mem_window (mem_windowFinset.mp hq)
      have hq4 : q ^ 4 ≤ ((p : ℝ) / 2) ^ 4 := by
        rw [← Even.pow_abs (by decide : Even 4)]
        gcongr
      gcongr
    _ = _ := by
      simp only [Finset.sum_const, nsmul_eq_mul, S, windowFinset_card]
      ring

/-- For fixed particle number the ground energy converges at a uniform inverse-square rate
in the real twist. Over every finite set of twists, finite-size minimizers eventually
minimize the limiting ground energy. `module: fourier-injection.ground_energy_limit` -/
theorem fourierInjection_groundEnergy_tendsto (p : ℕ) :
    ∃ (E₀ : ℕ → ℝ → ℝ) (Einf : ℝ → ℝ),
      (∀ (α : ℝ) (n : ℕ) (hn : max 1 p ≤ n),
        letI : NeZero n := ⟨by omega⟩
        let H := dGamma p (latticeLaplacian n (Complex.exp (2 * Real.pi * Complex.I * α)))
        IsLeast {t : ℝ | Module.End.HasEigenvalue H (t : ℂ)} (E₀ n α)) ∧
      (∀ α : ℝ, IsLeast
        ((fun J : Set.powersetCard ℝ p ↦ 4 * Real.pi ^ 2 * ∑ q ∈ J.1, q ^ 2) ''
          {J | ∀ q ∈ J.1, ∃ k : ℤ, q = α + k}) (Einf α)) ∧
      (∃ C : ℝ, ∀ (α : ℝ) (n : ℕ), max 1 p ≤ n →
        |E₀ n α - Einf α| ≤ C / (n : ℝ) ^ 2) ∧
      ∀ T : Finset ℝ, ∃ n₀ ≥ max 1 p, ∀ n ≥ n₀, ∀ α ∈ T,
        (∀ β ∈ T, E₀ n α ≤ E₀ n β) → ∀ β ∈ T, Einf α ≤ Einf β := by
  let F (n : ℕ) (α : ℝ) := groundEnergy α p n
  let G (α : ℝ) := limitingEnergy α p
  let C := Real.pi ^ 4 * (p : ℝ) ^ 5 / 12
  have h (α : ℝ) (n : ℕ) (hn : max 1 p ≤ n) : |F n α - G α| ≤ C / (n : ℝ) ^ 2 :=
    groundEnergy_error α p n ((le_max_left 1 p).trans hn)
  refine ⟨F, G, fun α n hn ↦ ?_, fun α ↦ limitingEnergy_least α p, ⟨C, h⟩, ?_⟩
  · exact (ground_spectral α p n ((le_max_left 1 p).trans hn)
      ((le_max_right 1 p).trans hn)).1
  · exact fun T ↦ T.exists_eventually_minimizes_of_uniform_error F G (max 1 p)
      (fun n hn α _ ↦ h α n hn)

end CftAnyons.Modes
