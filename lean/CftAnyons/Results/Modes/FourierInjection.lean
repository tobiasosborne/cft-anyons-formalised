/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.FourierInjection
public import CftAnyons.Results.Modes.PlaneWaves

/-! # Fourier injections between twisted rings -/

@[expose] public noncomputable section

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

end CftAnyons.Modes
