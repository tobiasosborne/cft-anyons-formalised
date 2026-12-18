/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import Mathlib.GroupTheory.Perm.Fin

/-! # The sign of a permutation that sorts a family of labels

If a permutation `σ` of `Fin p` orders the indices exactly as a family `μ` of labels in a
linear order does, its sign is `(-1)` to the number of inversions of `μ`, the pairs
`a < b` with `μ b < μ a`.
-/

@[expose] public section

namespace Equiv.Perm

/-- The sign of a permutation that sorts the labels `μ` is `(-1)` to the number of
inversions of `μ`. -/
theorem sign_eq_neg_one_pow_inversions {p : ℕ} {α : Type*} [LinearOrder α] (μ : Fin p → α)
    (σ : Equiv.Perm (Fin p)) (h : ∀ i j, σ i < σ j ↔ μ i < μ j) :
    σ.sign = (-1 : ℤˣ) ^
      ((Finset.univ.sigma fun b : Fin p ↦ Finset.Iio b).filter
        fun ab ↦ μ ab.1 < μ ab.2).card := by
  rw [Equiv.Perm.sign_eq_prod_prod_Iio, Finset.prod_sigma', ← Finset.prod_const (-1 : ℤˣ),
    Finset.prod_filter]
  refine Finset.prod_congr rfl fun ⟨b, a⟩ hab ↦ ?_
  simp only [Finset.mem_sigma, Finset.mem_univ, Finset.mem_Iio, true_and] at hab
  have hne : μ a ≠ μ b := by
    intro he
    have hσ : σ a = σ b := by
      by_contra hc
      rcases lt_or_gt_of_ne hc with h₁ | h₁
      · exact absurd ((h a b).mp h₁) (by rw [he]; exact lt_irrefl _)
      · exact absurd ((h b a).mp h₁) (by rw [he]; exact lt_irrefl _)
    exact hab.ne (σ.injective hσ)
  change (if σ a < σ b then (1 : ℤˣ) else -1) = if μ b < μ a then -1 else 1
  by_cases hμ : μ b < μ a
  · have hσ : ¬ σ a < σ b := by rw [h a b]; exact hμ.not_gt
    rw [ite_eq_right hσ, ite_eq_left hμ]
  · have hσ : σ a < σ b := (h a b).mpr (lt_of_le_of_ne (le_of_not_gt hμ) hne)
    rw [ite_eq_left hσ, ite_eq_right hμ]

/-- A strictly monotone family of labels has no inversions. -/
theorem card_inversions_eq_zero_of_strictMono {p : ℕ} {α : Type*} [LinearOrder α]
    {μ : Fin p → α} (hμ : StrictMono μ) :
    ((Finset.univ.sigma fun b : Fin p ↦ Finset.Iio b).filter
      fun ab ↦ μ ab.1 < μ ab.2).card = 0 := by
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro ⟨b, a⟩ hmem
  have hab : a < b := Finset.mem_Iio.mp (Finset.mem_sigma.mp hmem).2
  exact (hμ hab).not_gt

/-- An injective family of labels with values in a finset is the increasing enumeration of
that finset composed with a permutation, and the permutation orders the indices as the
labels do. -/
theorem exists_perm_orderEmbOfFin_eq {α : Type*} [LinearOrder α] {s : Finset α} {k : ℕ}
    (h : s.card = k) (μ : Fin k → α) (hmem : ∀ i, μ i ∈ s) (hinj : Function.Injective μ) :
    ∃ σ : Equiv.Perm (Fin k), (∀ i, s.orderEmbOfFin h (σ i) = μ i) ∧
      ∀ i j, σ i < σ j ↔ μ i < μ j := by
  have hbij : Function.Bijective (fun i ↦ (s.orderIsoOfFin h).symm ⟨μ i, hmem i⟩) := by
    refine Function.Injective.bijective_of_finite fun a b hab ↦ hinj ?_
    have hcon := congrArg (s.orderIsoOfFin h) hab
    simp only [OrderIso.apply_symm_apply] at hcon
    exact congrArg Subtype.val hcon
  refine ⟨Equiv.ofBijective _ hbij, fun i ↦ ?_, fun i j ↦ ?_⟩
  · rw [Equiv.ofBijective_apply, ← Finset.coe_orderIsoOfFin_apply, OrderIso.apply_symm_apply]
  · rw [← (s.orderEmbOfFin h).lt_iff_lt, Equiv.ofBijective_apply, Equiv.ofBijective_apply,
      ← Finset.coe_orderIsoOfFin_apply, ← Finset.coe_orderIsoOfFin_apply,
      OrderIso.apply_symm_apply, OrderIso.apply_symm_apply]

/-- The inversions of an appended pair of label families are the inversions of each family
together with the cross inversions, the pairs of a label of the first family exceeding a
label of the second. -/
theorem card_inversions_append {m q : ℕ} {α : Type*} [LinearOrder α]
    (μ₁ : Fin m → α) (μ₂ : Fin q → α) :
    ((Finset.univ.sigma fun b : Fin (m + q) ↦ Finset.Iio b).filter
        fun ab ↦ Fin.append μ₁ μ₂ ab.1 < Fin.append μ₁ μ₂ ab.2).card =
      ((Finset.univ.sigma fun b : Fin m ↦ Finset.Iio b).filter
          fun ab ↦ μ₁ ab.1 < μ₁ ab.2).card +
        ((Finset.univ ×ˢ Finset.univ).filter
          fun ij : Fin m × Fin q ↦ μ₂ ij.2 < μ₁ ij.1).card +
        ((Finset.univ.sigma fun b : Fin q ↦ Finset.Iio b).filter
          fun ab ↦ μ₂ ab.1 < μ₂ ab.2).card := by
  classical
  set S := (Finset.univ.sigma fun b : Fin (m + q) ↦ Finset.Iio b).filter
    fun ab ↦ Fin.append μ₁ μ₂ ab.1 < Fin.append μ₁ μ₂ ab.2 with hS
  have hSiff : ∀ ab : Σ _ : Fin (m + q), Fin (m + q), ab ∈ S ↔
      ab.2 < ab.1 ∧ Fin.append μ₁ μ₂ ab.1 < Fin.append μ₁ μ₂ ab.2 := by
    intro ab
    rw [hS]
    simp [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Iio]
  have app₁ : ∀ {x : Fin (m + q)} (hx : (x : ℕ) < m),
      Fin.append μ₁ μ₂ x = μ₁ (x.castLT hx) := by
    intro x hx
    conv_lhs => rw [← Fin.castAdd_castLT q x hx, Fin.append_left]
  have app₂ : ∀ {x : Fin (m + q)} (hx : m ≤ (x : ℕ)),
      Fin.append μ₁ μ₂ x = μ₂ ⟨(x : ℕ) - m, by omega⟩ := by
    intro x hx
    have hx2 := x.isLt
    have hcast : x = Fin.natAdd m ⟨(x : ℕ) - m, by omega⟩ := by
      apply Fin.ext
      simp only [Fin.val_natAdd]
      omega
    conv_lhs => rw [hcast, Fin.append_right]
  have hcc : (S.filter (fun ab ↦ (ab.1 : ℕ) < m)).card =
      ((Finset.univ.sigma fun b : Fin m ↦ Finset.Iio b).filter
        fun ab ↦ μ₁ ab.1 < μ₁ ab.2).card := by
    refine Finset.card_bij (fun ab hab ↦ ⟨ab.1.castLT (by
      exact (Finset.mem_filter.mp hab).2), ab.2.castLT (by
      exact (Fin.lt_def.mp ((hSiff ab).mp (Finset.mem_filter.mp hab).1).1).trans
        (Finset.mem_filter.mp hab).2)⟩) ?_ ?_ ?_
    · intro ab hab
      have hp1 : (ab.1 : ℕ) < m := (Finset.mem_filter.mp hab).2
      have hS1 := (hSiff ab).mp (Finset.mem_filter.mp hab).1
      have hp2 : (ab.2 : ℕ) < m := (Fin.lt_def.mp hS1.1).trans hp1
      rw [Finset.mem_filter, Finset.mem_sigma]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Finset.mem_Iio]
        exact hS1.1
      · change μ₁ (ab.1.castLT hp1) < μ₁ (ab.2.castLT hp2)
        rw [← app₁ hp1, ← app₁ hp2]
        exact hS1.2
    · rintro ⟨b₁, a₁⟩ _hab₁ ⟨b₂, a₂⟩ _hab₂ h
      have hb : b₁ = b₂ := by
        refine Fin.ext ?_
        have h1 := congrArg Fin.val (congrArg Sigma.fst h)
        exact h1
      have ha : a₁ = a₂ := by
        refine Fin.ext ?_
        have h2 := congrArg Fin.val (congrArg Sigma.snd h)
        exact h2
      cases hb
      cases ha
      rfl
    · rintro ⟨b, a⟩ hab
      obtain ⟨hmem, hineq⟩ := Finset.mem_filter.mp hab
      have hlt' : a < b := Finset.mem_Iio.mp (Finset.mem_sigma.mp hmem).2
      exact ⟨⟨Fin.castAdd q b, Fin.castAdd q a⟩, Finset.mem_filter.mpr
        ⟨(hSiff _).mpr ⟨by rw [Fin.lt_def]; simpa using Fin.lt_def.mp hlt', by
          rw [Fin.append_left, Fin.append_left]; exact hineq⟩, by simp⟩, by
          simp [Fin.castLT_castAdd]⟩
  have hcd : ((S.filter (fun ab ↦ ¬ (ab.1 : ℕ) < m)).filter (fun ab ↦ (ab.2 : ℕ) < m)).card =
      ((Finset.univ ×ˢ Finset.univ).filter fun ij : Fin m × Fin q ↦ μ₂ ij.2 < μ₁ ij.1).card := by
    refine Finset.card_bij (fun ab hab ↦ (ab.2.castLT (by
      exact (Finset.mem_filter.mp hab).2), ⟨(ab.1 : ℕ) - m, by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
      have h2 := ab.1.isLt
      omega⟩)) ?_ ?_ ?_
    · intro ab hab
      have hp1 : m ≤ (ab.1 : ℕ) :=
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
      have hp2 : (ab.2 : ℕ) < m := (Finset.mem_filter.mp hab).2
      have hS1 := (hSiff ab).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1
      rw [Finset.mem_filter, Finset.mem_product]
      refine ⟨⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
      change μ₂ ⟨(ab.1 : ℕ) - m, by have h2 := ab.1.isLt; omega⟩ < μ₁ (ab.2.castLT hp2)
      rw [← app₂ hp1, ← app₁ hp2]
      exact hS1.2
    · rintro ⟨b₁, a₁⟩ hab₁ ⟨b₂, a₂⟩ hab₂ h
      have hp₁ : m ≤ (b₁ : ℕ) :=
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hab₁).1).2
      have hp₂ : m ≤ (b₂ : ℕ) :=
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hab₂).1).2
      have hb : b₁ = b₂ := by
        refine Fin.ext ?_
        have h1 := congrArg Fin.val (congrArg Prod.snd h)
        change (b₁ : ℕ) - m = (b₂ : ℕ) - m at h1
        omega
      have ha : a₁ = a₂ := by
        refine Fin.ext ?_
        have h2 := congrArg Fin.val (congrArg Prod.fst h)
        exact h2
      cases hb
      cases ha
      rfl
    · rintro ⟨i, j⟩ hab
      obtain ⟨-, hineq⟩ := Finset.mem_filter.mp hab
      exact ⟨⟨Fin.natAdd m j, Fin.castAdd q i⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(hSiff _).mpr ⟨by
          rw [Fin.lt_def]
          simp only [Fin.val_natAdd, Fin.val_castAdd]
          omega, by rw [Fin.append_right, Fin.append_left]; exact hineq⟩, by simp⟩, by simp⟩, by
          refine Prod.ext (Fin.castLT_castAdd q i) (Fin.ext ?_)
          simp⟩
  have hdd : ((S.filter (fun ab ↦ ¬ (ab.1 : ℕ) < m)).filter
        (fun ab ↦ ¬ (ab.2 : ℕ) < m)).card =
      ((Finset.univ.sigma fun b : Fin q ↦ Finset.Iio b).filter
        fun ab ↦ μ₂ ab.1 < μ₂ ab.2).card := by
    refine Finset.card_bij (fun ab hab ↦ ⟨⟨(ab.1 : ℕ) - m, by
      have h1 := (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
      have h2 := ab.1.isLt
      omega⟩, ⟨(ab.2 : ℕ) - m, by
      have h1 := (Finset.mem_filter.mp hab).2
      have h2 := ab.2.isLt
      omega⟩⟩) ?_ ?_ ?_
    · intro ab hab
      have hp1 : m ≤ (ab.1 : ℕ) :=
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).2
      have hp2 : m ≤ (ab.2 : ℕ) := le_of_not_gt (Finset.mem_filter.mp hab).2
      have hS1 := (hSiff ab).mp (Finset.mem_filter.mp (Finset.mem_filter.mp hab).1).1
      rw [Finset.mem_filter, Finset.mem_sigma]
      refine ⟨⟨Finset.mem_univ _, ?_⟩, ?_⟩
      · rw [Finset.mem_Iio, Fin.lt_def]
        have hlt := Fin.lt_def.mp hS1.1
        change (ab.2 : ℕ) - m < (ab.1 : ℕ) - m
        omega
      · change μ₂ ⟨(ab.1 : ℕ) - m, by have h2 := ab.1.isLt; omega⟩ <
          μ₂ ⟨(ab.2 : ℕ) - m, by have h2 := ab.2.isLt; omega⟩
        rw [← app₂ hp1, ← app₂ hp2]
        exact hS1.2
    · rintro ⟨b₁, a₁⟩ hab₁ ⟨b₂, a₂⟩ hab₂ h
      have hp₁ : m ≤ (b₁ : ℕ) :=
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hab₁).1).2
      have hp₂ : m ≤ (b₂ : ℕ) :=
        le_of_not_gt (Finset.mem_filter.mp (Finset.mem_filter.mp hab₂).1).2
      have hpa₁ : m ≤ (a₁ : ℕ) := le_of_not_gt (Finset.mem_filter.mp hab₁).2
      have hpa₂ : m ≤ (a₂ : ℕ) := le_of_not_gt (Finset.mem_filter.mp hab₂).2
      have hb : b₁ = b₂ := by
        refine Fin.ext ?_
        have h1 := congrArg Fin.val (congrArg Sigma.fst h)
        change (b₁ : ℕ) - m = (b₂ : ℕ) - m at h1
        omega
      have ha : a₁ = a₂ := by
        refine Fin.ext ?_
        have h2 := congrArg Fin.val (congrArg Sigma.snd h)
        change (a₁ : ℕ) - m = (a₂ : ℕ) - m at h2
        omega
      cases hb
      cases ha
      rfl
    · rintro ⟨b, a⟩ hab
      obtain ⟨hmem, hineq⟩ := Finset.mem_filter.mp hab
      have hlt' : a < b := Finset.mem_Iio.mp (Finset.mem_sigma.mp hmem).2
      exact ⟨⟨Fin.natAdd m b, Fin.natAdd m a⟩, Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨(hSiff _).mpr ⟨by
          rw [Fin.lt_def]
          simp only [Fin.val_natAdd]
          omega, by rw [Fin.append_right, Fin.append_right]; exact hineq⟩, by simp⟩, by simp⟩, by
          refine Sigma.ext (Fin.ext ?_) (heq_of_eq (Fin.ext ?_)) <;> simp⟩
  have hsplit₁ : (S.filter (fun ab ↦ (ab.1 : ℕ) < m)).card +
      (S.filter (fun ab ↦ ¬ (ab.1 : ℕ) < m)).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hsplit₂ : ((S.filter (fun ab ↦ ¬ (ab.1 : ℕ) < m)).filter (fun ab ↦ (ab.2 : ℕ) < m)).card +
      ((S.filter (fun ab ↦ ¬ (ab.1 : ℕ) < m)).filter (fun ab ↦ ¬ (ab.2 : ℕ) < m)).card =
      (S.filter (fun ab ↦ ¬ (ab.1 : ℕ) < m)).card :=
    Finset.card_filter_add_card_filter_not _
  rw [← hsplit₁, ← hsplit₂, hcc, hcd, hdd, add_assoc]

end Equiv.Perm

namespace Fin

/-- An appended family reindexed by a cast of its total index type depends only on the
pointwise values of its first part: if `u` and `u'` agree under the cast between their
index types, the two reindexed appends are equal. -/
theorem append_comp_cast_congr {E : Type*} {p p' q n : ℕ} {u : Fin p → E} {u' : Fin p' → E}
    {w : Fin q → E} (hpp : p = p') (huv : ∀ i : Fin p, u i = u' (Fin.cast hpp i))
    (h : n = p + q) (h' : n = p' + q) :
    Fin.append u w ∘ Fin.cast h = Fin.append u' w ∘ Fin.cast h' := by
  funext i
  by_cases hi : (i : ℕ) < p
  · have e1 : Fin.cast h i = Fin.castAdd q ⟨(i : ℕ), hi⟩ := Fin.ext rfl
    have e2 : Fin.cast h' i = Fin.castAdd q ⟨(i : ℕ), by omega⟩ := Fin.ext rfl
    rw [Function.comp_apply, Function.comp_apply, e1, e2, Fin.append_left, Fin.append_left]
    exact huv ⟨(i : ℕ), hi⟩
  · have hi2 := i.isLt
    have e1 : Fin.cast h i = Fin.natAdd p ⟨(i : ℕ) - p, by omega⟩ := by
      apply Fin.ext
      change (i : ℕ) = p + ((i : ℕ) - p)
      omega
    have e2 : Fin.cast h' i = Fin.natAdd p' ⟨(i : ℕ) - p', by omega⟩ := by
      apply Fin.ext
      change (i : ℕ) = p' + ((i : ℕ) - p')
      omega
    rw [Function.comp_apply, Function.comp_apply, e1, e2, Fin.append_right, Fin.append_right]
    congr 1
    apply Fin.ext
    change (i : ℕ) - p = (i : ℕ) - p'
    omega

/-- An appended family takes values in a finset if and only if each of its parts does. -/
theorem append_mem {α : Type*} {p q : ℕ} {u : Fin p → α} {v : Fin q → α} {s : Finset α} :
    (∀ i, Fin.append u v i ∈ s) ↔ (∀ i, u i ∈ s) ∧ ∀ j, v j ∈ s := by
  constructor
  · intro h
    refine ⟨fun i ↦ ?_, fun j ↦ ?_⟩
    · have h' := h (Fin.castAdd q i)
      rwa [Fin.append_left] at h'
    · have h' := h (Fin.natAdd p j)
      rwa [Fin.append_right] at h'
  · rintro ⟨hu, hv⟩ i
    cases i using Fin.addCases with
    | left i => rw [Fin.append_left]; exact hu i
    | right j => rw [Fin.append_right]; exact hv j

/-- An appended family whose parts are injective and have disjoint ranges is injective. -/
theorem injective_append {α : Type*} {p q : ℕ} {u : Fin p → α} {v : Fin q → α}
    (hu : Function.Injective u) (hv : Function.Injective v)
    (huv : ∀ i j, u i ≠ v j) : Function.Injective (Fin.append u v) := by
  intro a b hab
  cases a using Fin.addCases with
  | left a =>
    cases b using Fin.addCases with
    | left b =>
      rw [Fin.append_left, Fin.append_left] at hab
      rw [hu hab]
    | right b =>
      rw [Fin.append_left, Fin.append_right] at hab
      exact absurd hab (huv a b)
  | right a =>
    cases b using Fin.addCases with
    | left b =>
      rw [Fin.append_right, Fin.append_left] at hab
      exact absurd hab.symm (huv b a)
    | right b =>
      rw [Fin.append_right, Fin.append_right] at hab
      rw [hv hab]

end Fin

namespace Int

/-- The parity of `p * (2n) + m * (2n - m)`, for `m ≤ 2n`, is the parity of `m`. -/
theorem neg_one_pow_add_mul_mul_sub (p m n : ℕ) (hle : m ≤ 2 * n) :
    (-1 : ℤ) ^ (p * (2 * n) + m * (2 * n - m)) = (-1 : ℤ) ^ m := by
  rcases Nat.even_or_odd m with hm | hm
  · have hN : Even (p * (2 * n) + m * (2 * n - m)) :=
      Even.add (Even.mul_left ⟨n, by ring⟩ _) (hm.mul_right _)
    rw [hN.neg_one_pow, hm.neg_one_pow]
  · have hodd : Odd (2 * n - m) := by
      obtain ⟨t, ht⟩ := hm
      exact ⟨n - t - 1, by omega⟩
    have hN : Odd (p * (2 * n) + m * (2 * n - m)) :=
      Even.add_odd (Even.mul_left ⟨n, by ring⟩ _) (hm.mul hodd)
    rw [hN.neg_one_pow, hm.neg_one_pow]

/-- The parity of `p * (2n) + m * (2n - m)`, for `m ≤ 2n`, is the parity of `m`, as signs. -/
theorem neg_one_pow_add_mul_mul_sub_units (p m n : ℕ) (hle : m ≤ 2 * n) :
    (-1 : ℤˣ) ^ (p * (2 * n) + m * (2 * n - m)) = (-1 : ℤˣ) ^ m := by
  refine Units.ext ?_
  simp only [Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one]
  exact neg_one_pow_add_mul_mul_sub p m n hle

end Int

namespace Equiv.Perm

/-- The sign of the permutation sorting an appended pair of label families whose first
family is strictly monotone is `(-1)^m`, when the cross inversions number `x * (2n)` and
the inversions of the second family number `m * (2n - m)` with `m ≤ 2n`. -/
theorem sign_append_of_strictMono {p n : ℕ} {α : Type*} [LinearOrder α] {μ₁ : Fin p → α}
    {μ₂ : Fin (2 * n) → α} {σ : Equiv.Perm (Fin (p + 2 * n))}
    (hσ : ∀ i j, σ i < σ j ↔ Fin.append μ₁ μ₂ i < Fin.append μ₁ μ₂ j)
    (hmono : StrictMono μ₁) {x m : ℕ}
    (hcross : ((Finset.univ ×ˢ Finset.univ).filter
        fun ij : Fin p × Fin (2 * n) ↦ μ₂ ij.2 < μ₁ ij.1).card = x * (2 * n))
    (hdd : ((Finset.univ.sigma fun b : Fin (2 * n) ↦ Finset.Iio b).filter
        fun ab ↦ μ₂ ab.1 < μ₂ ab.2).card = m * (2 * n - m))
    (hm : m ≤ 2 * n) : σ.sign = (-1 : ℤˣ) ^ m := by
  rw [sign_eq_neg_one_pow_inversions (Fin.append μ₁ μ₂) σ hσ, card_inversions_append,
    card_inversions_eq_zero_of_strictMono hmono, hcross, hdd, zero_add]
  exact Int.neg_one_pow_add_mul_mul_sub_units _ _ _ hm

end Equiv.Perm
