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
public import CftAnyons.ForMathlib.ExteriorPowerMap
public import CftAnyons.Results.Modes.PlaneWaves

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
theorem fourierInjection_planeWaveVec (α : ℝ) (N M : ℕ) (hN : 1 ≤ N) (_hNM : N ≤ M)
    (q : ℝ) (hq : ∃ k : ℤ, q = α + k) (hw : q ∈ Set.Ioc (-(N : ℝ) / 2) (N / 2)) :
    fourierInjection α N M (planeWaveVec N (-q)) = planeWaveVec M (-q) := by
  let : NeZero N := ⟨by omega⟩
  obtain ⟨i, rfl⟩ := (mem_window_iff α N q).1 ⟨hq, hw⟩
  exact fourierInjection_label α N M i

/-- Fourier injections preserve norms and compose along increasing sizes.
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
  exact fourierInjection_planeWaveVec α M L (hN.trans hNM) hML _ (hmem i).1 (hmem i).2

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
  exact fourierInjection_planeWaveVec α N M hN hNM _ (hq i).1 (hq i).2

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
  let K := exteriorPower.mapIsometry p S
  let d (q : ℝ) : ℂ := (↑(energy M q - energy N q) : ℂ)
  let A := dGamma p (S.toLinearMap.adjoint ∘ₗ latticeLaplacian M (twist α) ∘ₗ S.toLinearMap -
    latticeLaplacian N (twist α))
  have ha (q : Fin p → ℝ) (hq : ∀ i, q i ∈ window α N) :
      A (ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i))) =
        (∑ i, d (q i)) • ιMulti ℂ p (fun i ↦ planeWaveVec N (-q i)) := by
    apply dGamma_ιMulti_of_smul
    intro i
    have hs : S (planeWaveVec N (-q i)) = planeWaveVec M (-q i) :=
      fourierInjection_planeWaveVec α N M hN hNM _ (hq i).1 (hq i).2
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
  rw [he, LinearMap.comp_apply, show ‖V (A x)‖ = ‖A x‖ from K.norm_map _]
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

end CftAnyons.Modes
