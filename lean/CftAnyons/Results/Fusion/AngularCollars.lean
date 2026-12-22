/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Fusion.BankLocality
public import CftAnyons.Results.Fusion.NaturalArcAlgebra

/-! # Angular collars for bank refinement circuits

A circuit of unitary gates on pairs of children, followed by `depth` layers of disjoint gates on at
most `width` children, moves the bank image of the algebra of a run of parents into the algebra of
that run enlarged by `depth * (width - 1)` children at each end. -/

@[expose] public section

universe v u

open CftAnyons

/-! ### Runs of cells with integer lifts -/

private theorem mem_cyclicArc_intCast {M m : ℕ} [NeZero M] {i : ℤ} {x : ZMod M} :
    x ∈ cyclicArc M m (i : ZMod M) ↔ ∃ y : ℤ, (y : ZMod M) = x ∧ i ≤ y ∧ y < i + m := by
  rw [mem_cyclicArc]
  constructor
  · rintro ⟨r, hr, rfl⟩
    exact ⟨i + r, by push_cast; rfl, by omega, by omega⟩
  · rintro ⟨y, rfl, h₁, h₂⟩
    refine ⟨(y - i).toNat, by omega, ?_⟩
    have h : (((y - i).toNat : ℤ) : ZMod M) = ((y - i : ℤ) : ZMod M) := by
      rw [Int.toNat_of_nonneg (by omega)]
    rw [Int.cast_natCast] at h
    rw [h]; push_cast; ring

/-- Two runs of blocks of `s` cells with a common cell have, after a shift of the first by whole
turns, lifts that overlap on the block grid. -/
private theorem exists_shift_of_not_disjoint {M m s a c : ℕ} [NeZero M] (hM : M = m * s)
    {g p : ℤ}
    (h : ¬ Disjoint (cyclicArc M (s * a) ((s * g : ℤ) : ZMod M))
      (cyclicArc M (s * c) ((s * p : ℤ) : ZMod M))) :
    ∃ q : ℤ, g - m * q < p + c ∧ p < g - m * q + a ∧ 0 < a ∧ 0 < c := by
  obtain ⟨x, hx, hx'⟩ := Finset.not_disjoint_iff.mp h
  obtain ⟨y, rfl, hy₁, hy₂⟩ := mem_cyclicArc_intCast.mp hx
  obtain ⟨z, hz, hz₁, hz₂⟩ := mem_cyclicArc_intCast.mp hx'
  obtain ⟨q, hq⟩ := (ZMod.intCast_eq_intCast_iff_dvd_sub z y M).mp hz
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hMs : (M : ℤ) = m * s := by exact_mod_cast hM
  rw [hMs] at hq
  push_cast at hy₂ hz₂
  refine ⟨q, ?_, ?_, ?_, ?_⟩
  · exact lt_of_mul_lt_mul_left (by linarith : (s : ℤ) * (g - m * q) < s * (p + c)) hs
  · exact lt_of_mul_lt_mul_left (by linarith : (s : ℤ) * p < s * (g - m * q + a)) hs
  · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hy₂; omega)
  · exact Nat.pos_of_ne_zero (by rintro rfl; simp at hz₂; omega)

/-- Runs that are disjoint on the ring of blocks are disjoint on the ring of cells. -/
private theorem disjoint_blocks {M m s a c : ℕ} [NeZero M] [NeZero m] (hM : M = m * s) {g p : ℤ}
    (h : Disjoint (cyclicArc m a (g : ZMod m)) (cyclicArc m c (p : ZMod m))) :
    Disjoint (cyclicArc M (s * a) ((s * g : ℤ) : ZMod M))
      (cyclicArc M (s * c) ((s * p : ℤ) : ZMod M)) := by
  by_contra hcon
  obtain ⟨q, h₁, h₂, ha, hc⟩ := exists_shift_of_not_disjoint hM hcon
  have h₃ : ((max (g - m * q) p : ℤ) : ZMod m) ∈ cyclicArc m a (g : ZMod m) :=
    mem_cyclicArc_intCast.mpr ⟨max (g - m * q) p + m * q, by simp, by omega, by omega⟩
  exact Finset.disjoint_left.mp h h₃ (mem_cyclicArc_intCast.mpr ⟨_, rfl, by omega, by omega⟩)

/-- A run of `a ≤ e + 1` blocks misses a window of blocks or lies in the window enlarged by `e`
blocks at each end. -/
private theorem disjoint_or_subset_collar {M m s a c e : ℕ} [NeZero M] (hM : M = m * s)
    (g p : ℤ) (ha : a ≤ e + 1) :
    Disjoint (cyclicArc M (s * a) ((s * g : ℤ) : ZMod M))
        (cyclicArc M (s * c) ((s * p : ℤ) : ZMod M)) ∨
      cyclicArc M (s * a) ((s * g : ℤ) : ZMod M) ⊆
        cyclicArc M (s * (c + 2 * e)) ((s * (p - e) : ℤ) : ZMod M) := by
  refine or_iff_not_imp_left.mpr fun hcon x hx ↦ ?_
  obtain ⟨q, h₁, h₂, -, -⟩ := exists_shift_of_not_disjoint hM hcon
  obtain ⟨y, rfl, hy₁, hy₂⟩ := mem_cyclicArc_intCast.mp hx
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hMs : (M : ℤ) = m * s := by exact_mod_cast hM
  have hl := mul_le_mul_of_nonneg_left (by omega : p - e ≤ g - m * q) hs
  have hr := mul_le_mul_of_nonneg_left (by omega : g - m * q + a ≤ p - e + (c + 2 * e)) hs
  push_cast at hy₂
  refine mem_cyclicArc_intCast.mpr ⟨y - M * q, by simp, ?_, ?_⟩
  · rw [hMs]; linarith
  · rw [hMs]; push_cast; linarith

/-- Inclusion of runs of blocks, read on the lifts. -/
private theorem cyclicArc_blocks_subset {M s a c : ℕ} [NeZero M] {g p : ℤ} (h₁ : p ≤ g)
    (h₂ : g + a ≤ p + c) :
    cyclicArc M (s * a) ((s * g : ℤ) : ZMod M) ⊆ cyclicArc M (s * c) ((s * p : ℤ) : ZMod M) := by
  intro x hx
  obtain ⟨y, rfl, hy₁, hy₂⟩ := mem_cyclicArc_intCast.mp hx
  have hs : (0 : ℤ) ≤ s := Int.natCast_nonneg s
  have hl := mul_le_mul_of_nonneg_left h₁ hs
  have hr := mul_le_mul_of_nonneg_left h₂ hs
  push_cast at hy₂
  exact mem_cyclicArc_intCast.mpr ⟨y, rfl, by linarith, by push_cast; linarith⟩

/-! ### Conjugation by products of unitaries -/

section Conjugation

variable {R B : Type*} [CommSemiring R] [StarRing R] [Semiring B] [StarRing B] [Algebra R B]
  [StarModule R B]

private theorem conj_eq_of_commute {U X : B} (hU : U ∈ unitary B) (h : Commute U X) :
    U * X * star U = X := by
  rw [h.eq, mul_assoc, Unitary.mul_star_self_of_mem hU, mul_one]

private theorem commute_star_of_mem_unitary {U X : B} (hU : U ∈ unitary B) (h : Commute X U) :
    Commute X (star U) := by
  change X * star U = star U * X
  calc X * star U = star U * U * X * star U := by
        rw [Unitary.star_mul_self_of_mem hU, one_mul]
    _ = star U * X := by
        rw [mul_assoc (star U), ← h.eq, mul_assoc, mul_assoc, Unitary.mul_star_self_of_mem hU,
          mul_one]

/-- A product of unitaries, each of which lies in `S` or commutes with `S`, preserves `S`. -/
private theorem prod_conj_mem (S : StarSubalgebra R B) {l : List B}
    (hU : ∀ U ∈ l, U ∈ unitary B) (h : ∀ U ∈ l, U ∈ S ∨ ∀ X ∈ S, Commute U X) {A : B}
    (hA : A ∈ S) : l.prod * A * star l.prod ∈ S := by
  induction l with
  | nil => simpa using hA
  | cons U l ih =>
    simp only [List.forall_mem_cons] at hU h
    have hX := ih hU.2 h.2
    have he : (U :: l).prod * A * star (U :: l).prod =
        U * (l.prod * A * star l.prod) * star U := by
      simp only [List.prod_cons, star_mul, mul_assoc]
    rw [he]
    rcases h.1 with hS | hS
    · exact mul_mem (mul_mem hS hX) (star_mem hS)
    · rwa [conj_eq_of_commute hU.1 (hS _ hX)]

/-- A product of commuting unitaries, each of which lies in `S` or commutes with `A ∈ S`,
conjugates `A` into `S`. -/
private theorem prod_conj_mem_of_pairwise (S : StarSubalgebra R B) {l : List B}
    (hU : ∀ U ∈ l, U ∈ unitary B) (hl : l.Pairwise Commute) {A : B}
    (h : ∀ U ∈ l, U ∈ S ∨ Commute U A) (hA : A ∈ S) : l.prod * A * star l.prod ∈ S := by
  induction l with
  | nil => simpa using hA
  | cons U l ih =>
    simp only [List.forall_mem_cons] at hU h
    rw [List.pairwise_cons] at hl
    have hX := ih hU.2 hl.2 h.2
    have he : (U :: l).prod * A * star (U :: l).prod =
        U * (l.prod * A * star l.prod) * star U := by
      simp only [List.prod_cons, star_mul, mul_assoc]
    rw [he]
    rcases h.1 with hS | hS
    · exact mul_mem (mul_mem hS hX) (star_mem hS)
    · have hP : Commute U l.prod := Commute.list_prod_right _ _ hl.1
      have hPu : l.prod ∈ unitary B := Submonoid.list_prod_mem _ hU.2
      rwa [conj_eq_of_commute hU.1
        ((hP.mul_right hS).mul_right (commute_star_of_mem_unitary hPu hP))]

end Conjugation

/-! ### The periodic mask -/

section Mask

variable {α : Type*}

private theorem flatten_replicate_add (a b : ℕ) (l : List α) :
    (List.replicate (a + b) l).flatten =
      (List.replicate a l).flatten ++ (List.replicate b l).flatten := by
  rw [List.replicate_add, List.flatten_append]

private theorem length_flatten_replicate (a : ℕ) (l : List α) :
    (List.replicate a l).flatten.length = a * l.length := by
  simp [List.length_flatten]

private theorem count_flatten_replicate [BEq α] (a : ℕ) (l : List α) (x : α) :
    (List.replicate a l).flatten.count x = a * l.count x := by
  simp [List.count_flatten]

private theorem rotate_flatten_replicate {n b : ℕ} (hb : b ≤ n) (l : List α) :
    ((List.replicate n l).flatten).rotate (b * l.length) = (List.replicate n l).flatten := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [flatten_replicate_add, ← length_flatten_replicate b l, List.rotate_append_length_eq,
    ← flatten_replicate_add, ← flatten_replicate_add, Nat.add_comm]

private theorem take_flatten_replicate {n b : ℕ} (hb : b ≤ n) (l : List α) :
    ((List.replicate n l).flatten).take (b * l.length) = (List.replicate b l).flatten := by
  obtain ⟨c, rfl⟩ := Nat.exists_eq_add_of_le hb
  rw [flatten_replicate_add, ← length_flatten_replicate b l, List.take_left]

end Mask

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing
open scoped DaggerCategory

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- One layer of gates on disjoint runs of at most `e + 1` children enlarges the window by `e`
children at each end. -/
private theorem layer_conj_mem (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {m s M : ℕ} [NeZero m] [NeZero M] (hM : M = m * s) {c e : ℕ} (p : ℤ)
    (h : s * c + (M - s * c) = M) (hproper : s * (c + 2 * e) < M)
    (E : List (ZMod m × ℕ × naturalFamilyAlgebra C Y M))
    (hdisj : E.Pairwise (fun g g' ↦
      Disjoint (cyclicArc m g.2.1 g.1) (cyclicArc m g'.2.1 g'.1)))
    (hE : ∀ g ∈ E, g.2.1 ≤ e + 1 ∧ g.2.2 ∈ unitary (naturalFamilyAlgebra C Y M) ∧
      ∃ h : s * g.2.1 + (M - s * g.2.1) = M,
        g.2.2 ∈ arcSubalgebra Y Y' h ((s * g.1.val : ℕ) : ZMod M))
    {A : naturalFamilyAlgebra C Y M}
    (hA : A ∈ arcSubalgebra Y Y' h ((s * p : ℤ) : ZMod M)) :
    (E.map (fun g ↦ g.2.2)).prod * A * star (E.map (fun g ↦ g.2.2)).prod ∈
      arcSubalgebra Y Y' (Nat.add_sub_of_le hproper.le) ((s * (p - e) : ℤ) : ZMod M) := by
  have hstart (g : ZMod m) : ((s * g.val : ℕ) : ZMod M) = ((s * (g.val : ℤ) : ℤ) : ZMod M) := by
    push_cast; rfl
  apply prod_conj_mem_of_pairwise
  · intro U hU
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hU
    exact (hE g hg).2.1
  · rw [List.pairwise_map]
    refine hdisj.imp_of_mem fun {g g'} hg hg' hd ↦ ?_
    obtain ⟨-, -, h₁, hg⟩ := hE g hg
    obtain ⟨-, -, h₂, hg'⟩ := hE g' hg'
    rw [hstart] at hg hg'
    refine commute_of_mem_arcSubalgebra Y Y' h₁ h₂ _ _ (disjoint_blocks hM ?_) _ hg _ hg'
    simpa only [Int.cast_natCast, ZMod.natCast_zmod_val] using hd
  · intro U hU
    obtain ⟨g, hg, rfl⟩ := List.mem_map.mp hU
    obtain ⟨ha, -, h₁, hg⟩ := hE g hg
    rw [hstart] at hg
    rcases disjoint_or_subset_collar (c := c) hM (g.1.val : ℤ) p ha with hd | hd
    · exact Or.inr (commute_of_mem_arcSubalgebra Y Y' h₁ h _ _ hd _ hg _ hA)
    · exact Or.inl (arcSubalgebra_mono Y Y' h₁ _ _ _ hproper hd hg)
  · exact arcSubalgebra_mono Y Y' h _ _ _ hproper
      (cyclicArc_blocks_subset (by omega) (by push_cast; omega)) hA

/-- The layers of a circuit enlarge the window by `e` children at each end per layer. -/
private theorem layers_conj_mem (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {m s M : ℕ} [NeZero m] [NeZero M] (hM : M = m * s) {e : ℕ}
    (layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y M)))
    (hdisj : ∀ E ∈ layers, E.Pairwise (fun g g' ↦
      Disjoint (cyclicArc m g.2.1 g.1) (cyclicArc m g'.2.1 g'.1)))
    (hE : ∀ E ∈ layers, ∀ g ∈ E, g.2.1 ≤ e + 1 ∧
      g.2.2 ∈ unitary (naturalFamilyAlgebra C Y M) ∧
      ∃ h : s * g.2.1 + (M - s * g.2.1) = M,
        g.2.2 ∈ arcSubalgebra Y Y' h ((s * g.1.val : ℕ) : ZMod M))
    {c c' : ℕ} {p p' : ℤ} (h : s * c + (M - s * c) = M) (hproper : s * c' < M)
    (hp : p' ≤ p - layers.length * e) (hc : p + c + layers.length * e ≤ p' + c')
    {A : naturalFamilyAlgebra C Y M}
    (hA : A ∈ arcSubalgebra Y Y' h ((s * p : ℤ) : ZMod M)) :
    (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod * A *
        star (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∈
      arcSubalgebra Y Y' (Nat.add_sub_of_le hproper.le) ((s * p' : ℤ) : ZMod M) := by
  induction layers generalizing c p A with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero, add_zero] at hp hc
    simpa using arcSubalgebra_mono Y Y' h _ _ _ hproper (cyclicArc_blocks_subset hp hc) hA
  | cons E l ih =>
    simp only [List.forall_mem_cons] at hdisj hE
    have hle : (0 : ℤ) ≤ l.length * e := by positivity
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, add_mul, one_mul] at hp hc
    have hproper' : s * (c + 2 * e) < M :=
      (Nat.mul_le_mul_left s (by omega : c + 2 * e ≤ c')).trans_lt hproper
    have hX := ih hdisj.2 hE.2 (Nat.add_sub_of_le hproper'.le) (by omega) (by push_cast; omega)
      (layer_conj_mem Y Y' hM p h hproper' E hdisj.1 hE.1 hA)
    simpa only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, star_mul,
      mul_assoc] using hX

/-- The bank sends the algebra of `k` parents from the lift `j` into the algebra of their `2 * k`
children. -/
private theorem bank_window_mem
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hDD' : IsCentralPairing D D')
    (n t s N M K : ℕ) [NeZero N] [NeZero M]
    (ht : 0 < t) (hts : t ≤ 2 * s) (hNt : N = n * t) (hMs : M = 2 * n * s)
    (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    ∀ (ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] naturalFamilyAlgebra C D.obj.1 M),
      (∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
        (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
        (f : RingSpace p.obj.obj p.dual D.obj.1 M),
        bankTransportAt D D' w hM hN hK 0 p.obj.obj
          (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
          block (T : PunctureSum C D.obj.1 N →L[ℂ] _)
            (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
            (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
            (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
    ∀ (k : ℕ) (j : ℤ) (hwin : s * (2 * k) < M) (hold : t * k + (N - t * k) = N),
      ∀ A ∈ arcSubalgebra D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod N),
        ι A ∈ arcSubalgebra D.obj.1 D'.obj.1 (Nat.add_sub_of_le hwin.le)
          ((s * (2 * j) : ℤ) : ZMod M) := by
  intro ι hι k j hwin hold A hA
  let l := List.replicate t true ++ List.replicate (2 * s - t) false
  have hll : l.length = 2 * s := by simp [l]; omega
  have hlt : l.count true = t := by simp [l, List.count_replicate]
  have hwl : w = (List.replicate n l).flatten := hw
  clear_value l
  have hs : 0 < s := by omega
  have hkn : k < n := by
    refine Nat.lt_of_mul_lt_mul_left (a := 2 * s) ?_
    calc 2 * s * k = s * (2 * k) := by ring
      _ < M := hwin
      _ = 2 * s * n := by rw [hMs]; ring
  have hn : (0 : ℤ) < n := by omega
  -- Cut the mask after the window.
  let b := ((j + k) % n).toNat
  have hb : (b : ℤ) = (j + k) % n := Int.toNat_of_nonneg (Int.emod_nonneg _ hn.ne')
  have hbn : b < n := by have := Int.emod_lt_of_pos (j + k) hn; omega
  have hbj : (b : ℤ) + (n - k : ℕ) = j + n * (1 - (j + k) / n) := by
    rw [hb, Int.emod_def, Nat.cast_sub hkn.le]; ring
  have hcM : b * (2 * s) < M := by
    calc b * (2 * s) < n * (2 * s) := Nat.mul_lt_mul_of_pos_right hbn (by omega)
      _ = M := by rw [hMs]; ring
  have hrot : w.rotate (b * (2 * s)) =
      (List.replicate (n - k) l).flatten ++ (List.replicate k l).flatten := by
    rw [hwl, ← hll, rotate_flatten_replicate hbn.le, ← flatten_replicate_add,
      Nat.sub_add_cancel hkn.le]
  have htake : (w.take (b * (2 * s))).count true = b * t := by
    rw [hwl, ← hll, take_flatten_replicate hbn.le, count_flatten_replicate, hlt]
  have hold_start : (((b * (2 * s) / M) * N + (w.take (b * (2 * s) % M)).count true +
      (List.replicate (n - k) l).flatten.count true : ℕ) : ZMod N) = ((t * j : ℤ) : ZMod N) := by
    rw [Nat.div_eq_of_lt hcM, Nat.mod_eq_of_lt hcM, htake, count_flatten_replicate, hlt,
      ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-(1 - (j + k) / n), ?_⟩
    rw [hNt]; push_cast
    linear_combination (-(t : ℤ)) * hbj
  have hnew_start : ((b * (2 * s) + (List.replicate (n - k) l).flatten.length : ℕ) : ZMod M) =
      ((s * (2 * j) : ℤ) : ZMod M) := by
    rw [length_flatten_replicate, hll, ← Int.cast_natCast, ZMod.intCast_eq_intCast_iff_dvd_sub]
    refine ⟨-(1 - (j + k) / n), ?_⟩
    rw [hMs]; push_cast
    linear_combination (-(2 * (s : ℤ))) * hbj
  have h := bankEmbedding_mem_arcSubalgebra D D' hDD' w hM hN hK ι hι (b * (2 * s)) _ _ hrot hold
    (Nat.add_sub_of_le hwin.le) (by rw [length_flatten_replicate, hll]; ring)
    (by rw [count_flatten_replicate, hlt, Nat.mul_comm])
    (by rw [hNt, Nat.mul_comm]; exact Nat.mul_lt_mul_of_pos_right hkn ht) A
    (hold_start.symm ▸ hA)
  exact hnew_start ▸ h

/-- Conjugation by a refinement circuit, a product of pair gates followed by at most `depth` layers
of disjoint gates on at most `width` children, sends the bank image of the algebra of `k` parents
into the algebra of their `2 * k` children with `depth * (width - 1)` more children at each end.
`module: angular-collars.support` -/
theorem bankCircuit_angularCollar
    (D D' : (Center.isUnitary C).FullSubcategory) [ExactPairing D.obj.1 D'.obj.1]
    [IsStandard D.obj.1 D'.obj.1] (hDD' : IsCentralPairing D D')
    (n m t s N M K : ℕ) [NeZero m] [NeZero N] [NeZero M]
    (ht : 0 < t) (hts : t ≤ 2 * s) (hm : m = 2 * n) (hNt : N = n * t) (hMs : M = m * s)
    (w : List Bool)
    (hw : w =
      (List.replicate n (List.replicate t true ++ List.replicate (2 * s - t) false)).flatten)
    (hM : w.length = M) (hN : w.count true = N) (hK : w.count false = K) :
    letI := tensorPowPairing D D' K
    letI := daggerSwap (tensorPow D K).obj.1 (dualPow D' K).obj.1
    let B := naturalFamilyAlgebra C D.obj.1 M
    ∀ (ι : naturalFamilyAlgebra C D.obj.1 N →⋆ₐ[ℂ] B),
      (∀ (T : naturalFamilyAlgebra C D.obj.1 N) (p : Puncture C)
        (hp : IsStandard (p.obj.obj.1 ⊗ (dualPow D' K).obj.1) ((tensorPow D K).obj.1 ⊗ p.dual))
        (f : RingSpace p.obj.obj p.dual D.obj.1 M),
        bankTransportAt D D' w hM hN hK 0 p.obj.obj
          (block (ι T : PunctureSum C D.obj.1 M →L[ℂ] _) p p f) =
          block (T : PunctureSum C D.obj.1 N →L[ℂ] _)
            (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
            (p.tensor (dualPow D' K) (tensorPow D K).obj.1 hp)
            (bankTransportAt D D' w hM hN hK 0 p.obj.obj f)) →
    ∀ (depth width k : ℕ) (j : ℤ), 0 < k →
      let d := depth * (width - 1)
      let L := s * (2 * k + 2 * d)
      ∀ (hL : L < M) (hold : t * k + (N - t * k) = N) (hpairs : 2 * s + (M - 2 * s) = M)
        (pairs : List (ℕ × B)) (layers : List (List (ZMod m × ℕ × B))),
        (∀ p ∈ pairs, p.2 ∈ unitary B ∧
          p.2 ∈ arcSubalgebra D.obj.1 D'.obj.1 hpairs ((2 * s * p.1 : ℕ) : ZMod M)) →
        layers.length ≤ depth →
        (∀ E ∈ layers, E.Pairwise (fun g g' ↦
          Disjoint (cyclicArc m g.2.1 g.1) (cyclicArc m g'.2.1 g'.1))) →
        (∀ E ∈ layers, ∀ g ∈ E, g.2.1 ≤ width ∧ g.2.2 ∈ unitary B ∧
          ∃ h : s * g.2.1 + (M - s * g.2.1) = M,
            g.2.2 ∈ arcSubalgebra D.obj.1 D'.obj.1 h ((s * g.1.val : ℕ) : ZMod M)) →
        let G := (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod *
          (pairs.map (fun p ↦ p.2)).prod
        ∀ A ∈ arcSubalgebra D.obj.1 D'.obj.1 hold (((t : ℤ) * j : ℤ) : ZMod N),
          G * ι A * star G ∈ arcSubalgebra D.obj.1 D'.obj.1
            (Nat.add_sub_of_le hL.le) (((s : ℤ) * (2 * j - (d : ℤ)) : ℤ) : ZMod M) := by
  intro B ι hι depth width k j hk d L hL hold hpairs pairs layers hpairsG hdepth hdisj hlayers
    G A hA
  have hwin : s * (2 * k) < M := (Nat.mul_le_mul_left s (Nat.le_add_right _ _)).trans_lt hL
  -- Step 1: the bank image of the old run.
  have h₁ : ι A ∈ arcSubalgebra D.obj.1 D'.obj.1 (Nat.add_sub_of_le hwin.le)
      ((s * (2 * j) : ℤ) : ZMod M) :=
    bank_window_mem D D' hDD' n t s N M K ht hts hNt (by rw [hMs, hm]) w hw hM hN hK ι hι k j hwin
      hold A hA
  -- Step 2: the pair gates preserve the window.
  have h₂ : (pairs.map (fun p ↦ p.2)).prod * ι A * star (pairs.map (fun p ↦ p.2)).prod ∈
      arcSubalgebra D.obj.1 D'.obj.1 (Nat.add_sub_of_le hwin.le)
        ((s * (2 * j) : ℤ) : ZMod M) := by
    apply prod_conj_mem _ _ _ h₁
    · intro U hU
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
      exact (hpairsG p hp).1
    · intro U hU
      obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hU
      have hpA := (hpairsG p hp).2
      rcases disjoint_or_subset_collar (M := M) (m := n) (s := 2 * s) (a := 1) (c := k) (e := 0)
        (by rw [hMs, hm]; ring) (p.1 : ℤ) j le_rfl with hd | hd
      · refine Or.inr fun X hX ↦ commute_of_mem_arcSubalgebra _ _ hpairs _ _ _ ?_ _ hpA _ hX
        convert hd using 2 <;> push_cast <;> ring
      · refine Or.inl (arcSubalgebra_mono _ _ hpairs _ _ _ hwin ?_ hpA)
        convert hd using 2 <;> push_cast <;> ring
  -- Steps 3 to 5: the layers.
  have hd : ((layers.length * (width - 1) : ℕ) : ℤ) ≤ (d : ℤ) := by
    exact_mod_cast Nat.mul_le_mul_right _ hdepth
  rw [Nat.cast_mul] at hd
  have h₃ := layers_conj_mem D.obj.1 D'.obj.1 hMs (e := width - 1) layers hdisj
    (fun E hE g hg ↦ ⟨(hlayers E hE g hg).1.trans (by omega), (hlayers E hE g hg).2⟩)
    (Nat.add_sub_of_le hwin.le) hL (p' := 2 * j - d) (by omega) (by push_cast; omega) h₂
  simpa only [G, star_mul, mul_assoc] using h₃

end CategoryTheory.Center
