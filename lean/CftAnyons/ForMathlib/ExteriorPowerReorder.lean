/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.LinearAlgebra.ExteriorPower.Basic

import Mathlib.GroupTheory.Perm.Fin

/-! # The sign of replacing one entry of an ordered exterior product -/

@[expose] public section

open Function Set.powersetCard

namespace exteriorPower

variable {p : ℕ} {R E : Type*} [CommRing R] [AddCommGroup E] [Module R E]

private theorem update_range {ι : Type*} [LinearOrder ι]
    (J : Set.powersetCard ι p) (i : Fin p) (k : ι) :
    ∀ x, x ∈ Set.range (update (ofFinEmbEquiv.symm J) i k) ↔
      x ∈ insert k (J.1.erase (ofFinEmbEquiv.symm J i)) := by
  let e := ofFinEmbEquiv.symm J
  intro x
  rw [Finset.mem_insert, Finset.mem_erase]
  change x ∈ Set.range (update e i k) ↔ x = k ∨ x ≠ e i ∧ x ∈ J
  rw [← mem_range_ofFinEmbEquiv_symm_iff_mem]
  constructor
  · rintro ⟨a, rfl⟩
    by_cases ha : a = i
    · simp [ha]
    · rw [update_of_ne ha]
      exact Or.inr ⟨e.injective.ne ha, ⟨a, rfl⟩⟩
  · rintro (rfl | ⟨hx, a, rfl⟩)
    · exact ⟨i, update_self _ _ _⟩
    · exact ⟨a, update_of_ne (fun h ↦ hx (congrArg e h)) _ _⟩

private theorem inversion_count_update {ι : Type*} [LinearOrder ι]
    (J : Set.powersetCard ι p) (i : Fin p) (k : ι) :
    let e := ofFinEmbEquiv.symm J
    let u := update e i k
    ((Finset.univ.sigma fun b : Fin p ↦ Finset.Iio b).filter
        fun ab ↦ u ab.1 < u ab.2).card =
      (J.1.filter fun x ↦ min (e i) k < x ∧ x < max (e i) k).card := by
  intro e u
  have inv (a b : Fin p) (hab : a < b) :
      u b < u a ↔
        (a = i ∧ e i < e b ∧ e b < k) ∨ (b = i ∧ k < e a ∧ e a < e i) := by
    by_cases ha : a = i
    · subst a
      simp [u, hab.ne', e.strictMono hab]
    by_cases hb : b = i
    · subst b
      simp [u, hab.ne, e.strictMono hab]
    · simp [u, ha, hb, (e.strictMono hab).not_gt]
  refine Finset.card_bij (fun ab _ ↦ e (if ab.2 = i then ab.1 else ab.2))
    (fun ⟨b, a⟩ h ↦ ?_) (fun ⟨b, a⟩ h₁ ⟨d, c⟩ h₂ h ↦ ?_) (fun x hx ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
      true_and] at h
    obtain ⟨rfl, hj, hk⟩ | ⟨rfl, hk, hj⟩ := (inv a b h.1).mp h.2
    · change e (if a = a then b else a) ∈ _
      rw [ite_eq_left rfl]
      exact Finset.mem_filter.mpr ⟨(mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨b, rfl⟩,
        by simpa only [min_eq_left (hj.trans hk).le, max_eq_right (hj.trans hk).le]
          using And.intro hj hk⟩
    · change e (if a = b then b else a) ∈ _
      rw [ite_eq_right h.1.ne]
      exact Finset.mem_filter.mpr ⟨(mem_range_ofFinEmbEquiv_symm_iff_mem J _).mp ⟨a, rfl⟩,
        by simpa only [min_eq_right (hk.trans hj).le, max_eq_left (hk.trans hj).le]
          using And.intro hk hj⟩
  · simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio,
      true_and] at h₁ h₂
    have hh := e.injective h
    rcases (inv a b h₁.1).mp h₁.2 with ⟨rfl, hja, hka⟩ | ⟨rfl, hka, hja⟩ <;>
      rcases (inv c d h₂.1).mp h₂.2 with ⟨rfl, hjc, hkc⟩ | ⟨rfl, hkc, hjc⟩
    · simp only [ite_true] at hh
      subst d
      rfl
    · simp only [ite_true, ite_eq_right h₂.1.ne] at hh
      subst c
      exact False.elim ((hja.trans hjc).false)
    · simp only [ite_eq_right h₁.1.ne, ite_true] at hh
      subst a
      exact False.elim ((hjc.trans hja).false)
    · simp only [ite_eq_right h₁.1.ne, ite_eq_right h₂.1.ne] at hh
      subst c
      rfl
  · obtain ⟨ha, hx⟩ := Finset.mem_filter.mp hx
    obtain ⟨a, rfl⟩ := (mem_range_ofFinEmbEquiv_symm_iff_mem J x).mpr ha
    change min (e i) k < e a ∧ e a < max (e i) k at hx
    by_cases hk : e i ≤ k
    · have h := hx
      rw [min_eq_left hk, max_eq_right hk] at h
      have ha := e.lt_iff_lt.mp h.1
      refine ⟨⟨a, i⟩, ?_, by simp [e]⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and]
      exact ⟨ha, (inv i a ha).mpr (Or.inl ⟨rfl, h.1, h.2⟩)⟩
    · have h := hx
      rw [min_eq_right (le_of_not_ge hk), max_eq_left (le_of_not_ge hk)] at h
      have ha := e.lt_iff_lt.mp h.2
      refine ⟨⟨i, a⟩, ?_, by simp [ha.ne, e]⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and]
      exact ⟨ha, (inv a i ha).mpr (Or.inr ⟨rfl, h.1, h.2⟩)⟩

/-- Replacing one entry of an ordered exterior product by a new index contributes one
minus sign for each original index strictly between the removed and inserted indices. -/
theorem ιMulti_update_ordered {ι : Type*} [LinearOrder ι] (v : ι → E)
    (J K : Set.powersetCard ι p) (i : Fin p) (k : ι) (hk : k ∉ J)
    (hK : K.1 = insert k (J.1.erase (ofFinEmbEquiv.symm J i))) :
    ιMulti R p (update (v ∘ ofFinEmbEquiv.symm J) i (v k)) =
      (-1 : R) ^ (J.1.filter fun x ↦
        min (ofFinEmbEquiv.symm J i) k < x ∧ x < max (ofFinEmbEquiv.symm J i) k).card •
          ιMulti_family R p v K := by
  let e := ofFinEmbEquiv.symm J
  let f := ofFinEmbEquiv.symm K
  let u := update e i k
  have hr : Set.range u = Set.range f := by
    ext x
    rw [mem_range_ofFinEmbEquiv_symm_iff_mem]
    change x ∈ Set.range u ↔ x ∈ K.1
    rw [hK]
    exact update_range J i k x
  have hu : Injective u := by
    intro a b hab
    by_cases ha : a = i
    · subst a
      by_cases hb : b = i
      · exact hb.symm
      · exact (hk ((mem_range_ofFinEmbEquiv_symm_iff_mem J k).mp
          ⟨b, by simpa [u, hb] using hab.symm⟩)).elim
    by_cases hb : b = i
    · subst b
      exact (hk ((mem_range_ofFinEmbEquiv_symm_iff_mem J k).mp
        ⟨a, by simpa [u, ha] using hab⟩)).elim
    · exact e.injective (by simpa [u, ha, hb] using hab)
  let σ : Equiv.Perm (Fin p) :=
    (Equiv.ofInjective u hu).trans ((Set.equivOfEq hr).trans (Equiv.ofInjective f f.injective).symm)
  have hσ (a : Fin p) : f (σ a) = u a := by
    have h := (Equiv.ofInjective f f.injective).apply_symm_apply
      (Set.equivOfEq hr (Equiv.ofInjective u hu a))
    exact congrArg Subtype.val h
  have hs : σ.sign = (-1 : ℤˣ) ^ (J.1.filter fun x ↦
      min (e i) k < x ∧ x < max (e i) k).card := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_sigma', ← inversion_count_update J i k,
      ← Finset.prod_const (-1 : ℤˣ), Finset.prod_filter]
    refine Finset.prod_congr rfl fun ab _ ↦ ?_
    have hlt : σ ab.2 < σ ab.1 ↔ u ab.2 < u ab.1 := by rw [← hσ, ← hσ, f.lt_iff_lt]
    have hn : σ ab.2 ≠ σ ab.1 := by
      exact σ.injective.ne ((Finset.mem_Iio.mp (Finset.mem_sigma.mp ‹ab ∈ _›).2).ne)
    change (if σ ab.2 < σ ab.1 then (1 : ℤˣ) else -1) =
      if u ab.1 < u ab.2 then -1 else 1
    simp only [hlt]
    have hn' : u ab.2 ≠ u ab.1 := by rw [← hσ, ← hσ]; exact f.injective.ne hn
    by_cases h : u ab.2 < u ab.1
    · simp [h, h.not_gt]
    · simp [h, lt_of_le_of_ne (le_of_not_gt h) (Ne.symm hn')]
  rw [← comp_update]
  change ιMulti R p (v ∘ u) = _
  have hfun : v ∘ u = (v ∘ f) ∘ σ := funext fun a ↦ congrArg v (hσ a).symm
  rw [hfun, AlternatingMap.map_perm, hs, ιMulti_family]
  simp [Units.smul_def, ← Int.cast_smul_eq_zsmul R, e, f]

end exteriorPower
