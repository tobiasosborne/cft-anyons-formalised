/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.ObjectWord
public import CftAnyons.Defs.UnitSite
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import CftAnyons.Results.Carrier.InducedSite
import CftAnyons.Results.Carrier.NeutralRingSchedule
import CftAnyons.Results.Fusion.OrthogonalDecomposition

/-!
# Orthonormal letters with prescribed objects in short powers of a site

Module `charged-letters`. Let `Y` be the object of a unit site of exponent `a`, and let finitely
many objects `Z j` have isometries into powers of `Y`. The vacancy pads these powers to a common
one, `Y^m₀`. A letter with the object `Z j` is a binary word in the two copies of the unit, tensored
with the padded isometry. Different letters have different words, so they are orthogonal whatever
their objects are, and `2 ^ t` letters fit in `Y^(a * t + m₀)`.

## Main results

* `CategoryTheory.IsGeneratingSite.of_simple`: it suffices to embed the simple objects.
* `CategoryTheory.exists_generating_unitSite`: a generating unit site of power one exists.
* `CategoryTheory.Center.UnitSite.exists_isObjectCopies`: many letters with prescribed objects.
* `CategoryTheory.Center.UnitSite.exists_charged_schedule`: blocks of logarithmic length with room
  for a number of letters that is cubic in the number of blocks.
-/

@[expose] public section

universe w v u

namespace CategoryTheory

open MonoidalCategory
open scoped DaggerCategory

section Copies

variable {C : Type u} [Category.{v} C] [DaggerCategory C]

/-- An isometry carries orthonormal copies to orthonormal copies. -/
private theorem IsObjectCopies.comp_isometry [Preadditive C] {ι : Type*} {A : ι → C} {X Y : C}
    {v : ∀ i, A i ⟶ X} (hv : IsObjectCopies v) {g : X ⟶ Y} (hg : g ≫ g† = 𝟙 X) :
    IsObjectCopies fun i ↦ v i ≫ g := by
  have h (i j : ι) : (v i ≫ g) ≫ (v j ≫ g)† = v i ≫ (v j)† := by simp [reassoc_of% hg]
  exact ⟨fun i ↦ (h i i).trans (hv.1 i), fun i j hij ↦ (h i j).trans (hv.2 i j hij)⟩

/-- Isometries beside orthonormal copies of the unit are orthonormal copies of their sources. -/
private theorem IsUnitCopies.tensorHom_isometry [Preadditive C] [MonoidalCategory C]
    [MonoidalPreadditive C] [DaggerMonoidal C] {ι : Type*} {A : ι → C} {X Y : C}
    {e : ι → (𝟙_ C ⟶ X)} (he : IsUnitCopies e) {z : ∀ i, A i ⟶ Y}
    (hz : ∀ i, z i ≫ (z i)† = 𝟙 (A i)) :
    IsObjectCopies fun i ↦ (λ_ (A i)).inv ≫ (e i ⊗ₘ z i) :=
  ⟨fun i ↦ by simp [he.1, hz], fun i j hij ↦ by simp [he.2 i j hij]⟩

/-- A unitary isomorphism is an isometry. -/
private theorem Iso.IsUnitary.comp_dagger {X Y : C} {i : X ≅ Y} (hi : i.IsUnitary) :
    i.hom ≫ i.hom† = 𝟙 X := by rw [hi.dagger_hom, i.hom_inv_id]

/-- The composite of two isometries is an isometry. -/
private theorem comp_comp_dagger {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ≫ f† = 𝟙 X)
    (hg : g ≫ g† = 𝟙 Y) : (f ≫ g) ≫ (f ≫ g)† = 𝟙 X := by simp [reassoc_of% hg, hf]

end Copies

namespace Center.UnitSite

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The vacancy pads a tensor power of the site to a longer one. -/
private theorem exists_isometry_of_le (s : UnitSite C) {m M : ℕ} (h : m ≤ M) :
    ∃ g : tensorPow s.obj.1 m ⟶ tensorPow s.obj.1 M, g ≫ g† = 𝟙 _ := by
  induction M, h using Nat.le_induction with
  | base => exact ⟨𝟙 _, by simp⟩
  | succ M _ ih =>
    obtain ⟨g, hg⟩ := ih
    have hv : IsUnitCopies fun _ : Unit ↦ (s.vacancy.f : 𝟙_ C ⟶ s.obj.1) :=
      ⟨fun _ ↦ s.isCentralVacancy, fun _ _ h ↦ (h rfl).elim⟩
    exact ⟨_, (hv.tensorHom_isometry (z := fun _ ↦ g) fun _ ↦ hg).1 ()⟩

/-- Finitely many objects with isometries into powers of a unit site have orthonormal copies in a
short power: `2 ^ t` copies with prescribed objects fit in the power `a * t + m₀`, where `m₀` does
not depend on `t` or on the prescription. `module: charged-letters.copies` -/
theorem exists_isObjectCopies {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : Center.UnitSite C)
    {J : Type*} [Finite J] (Z : J → C)
    (hZ : ∀ j, ∃ (m : ℕ) (v : Z j ⟶ tensorPow s.obj.1 m), v ≫ v† = 𝟙 (Z j)) :
    ∃ m₀ : ℕ, ∀ (t : ℕ) {I : Type w} [Fintype I] (_ : Fintype.card I ≤ 2 ^ t) (o : I → J),
      ∃ v : ∀ i, Z (o i) ⟶ tensorPow s.obj.1 (s.power * t + m₀), IsObjectCopies v := by
  choose m y hy using hZ
  obtain ⟨m₀, hm₀⟩ := (Set.finite_range m).bddAbove
  choose p hp using fun j ↦ s.exists_isometry_of_le (hm₀ ⟨j, rfl⟩)
  refine ⟨m₀, fun t I _ hI o ↦ ?_⟩
  obtain ⟨e, he⟩ := s.exists_isUnitCopies_of_card_le hI
  exact ⟨_, (he.tensorHom_isometry fun i ↦ comp_comp_dagger (hy (o i)) (hp (o i))).comp_isometry
    (tensorPowIso_isUnitary s.obj.1 (by rw [Nat.mul_comm])).comp_dagger⟩

/-- The length of the binary words that number `(q + 1) * N ^ 3` letters is logarithmic. -/
private theorem clog_mul_cube_le (q : ℕ) {N : ℕ} (hN : 1 < N) :
    (Nat.clog 2 ((q + 1) * N ^ 3) : ℝ) ≤
      (3 + Real.log (q + 1)) / Real.log 2 * (1 + Real.log N) := by
  have hcube : 1 < (q + 1) * N ^ 3 :=
    (Nat.one_lt_pow three_ne_zero hN).trans_le (Nat.le_mul_of_pos_left _ q.succ_pos)
  have h : (2 : ℝ) ^ (Nat.clog 2 ((q + 1) * N ^ 3) - 1) < (q + 1) * (N : ℝ) ^ 3 := by
    exact_mod_cast Nat.pow_pred_clog_lt_self 2 hcube
  have hN' : (0 : ℝ) < N := by positivity
  have h' := Real.log_lt_log (by positivity) h
  rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow,
    Nat.cast_pred (Nat.clog_pos one_lt_two hcube)] at h'
  have h2 : Real.log 2 < 1 := by
    linarith [Real.log_lt_sub_one_of_pos two_pos (by norm_num : (2 : ℝ) ≠ 1)]
  have hq : 0 ≤ Real.log (q + 1) := Real.log_nonneg (by linarith [q.cast_nonneg (α := ℝ)])
  have hlN : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  rw [div_mul_eq_mul_div, le_div_iff₀ (Real.log_pos one_lt_two)]
  push_cast at h'
  nlinarith [mul_nonneg hq hlN]

/-- For prescribed lower bounds there are numbers of blocks and block lengths, logarithmic in the
number `N` of all blocks, such that every block has room for `q * N ^ 3` orthonormal letters with
prescribed objects. `module: charged-letters.schedule` -/
theorem exists_charged_schedule {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : Center.UnitSite C)
    {J : Type*} [Finite J] (Z : J → C)
    (hZ : ∀ j, ∃ (m : ℕ) (v : Z j ⟶ tensorPow s.obj.1 m), v ≫ v† = 𝟙 (Z j)) (q : ℕ)
    (n d : ℕ → ℕ) (hn : ∀ k, 2 ≤ n k) (c : ℕ → ℝ) :
    ∃ (R m : ℕ → ℕ) (L : ℝ), 0 < L ∧
      (∀ k, 2 ≤ R k ∧ d k ^ n k ≤ n k * R k ∧ c k < (n k * R k : ℕ) ∧
        0 < m k ∧ (m k : ℝ) ≤ L * (1 + Real.log (n k * R k : ℕ)) ∧
        R k ∣ R (k + 1) ∧ m k * R k < 2 * m (k + 1) * R (k + 1)) ∧
      ∀ (k : ℕ) {I : Type w} [Fintype I] (_ : Fintype.card I ≤ q * (n k * R k) ^ 3) (o : I → J),
        ∃ v : ∀ i, Z (o i) ⟶ tensorPow s.obj.1 (m k), IsObjectCopies v := by
  obtain ⟨m₀, hm₀⟩ := s.exists_isObjectCopies Z hZ
  obtain ⟨R, hR⟩ := exists_blocks n d hn c
  have ha := s.power_pos
  have hN (k : ℕ) : 1 < n k * R k := one_lt_two.trans_le <|
    (hn k).trans (Nat.le_mul_of_pos_right _ (two_pos.trans_le (hR k).1))
  let t (k : ℕ) : ℕ := Nat.clog 2 ((q + 1) * (n k * R k) ^ 3)
  have ht (k : ℕ) : 0 < t k := Nat.clog_pos one_lt_two <|
    (Nat.one_lt_pow three_ne_zero (hN k)).trans_le (Nat.le_mul_of_pos_left _ q.succ_pos)
  have htm (k : ℕ) : t k ≤ t (k + 1) :=
    Nat.clog_mono_right 2 (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hR k).2.2.2.2 3))
  have hm (k : ℕ) : 0 < s.power * t k + m₀ := Nat.add_pos_left (Nat.mul_pos ha (ht k)) _
  have hq : 0 ≤ Real.log (q + 1) := Real.log_nonneg (by linarith [q.cast_nonneg (α := ℝ)])
  have hlog := Real.log_pos one_lt_two
  refine ⟨R, fun k ↦ s.power * t k + m₀,
    s.power * ((3 + Real.log (q + 1)) / Real.log 2) + m₀, by positivity,
    fun k ↦ ⟨(hR k).1, (hR k).2.1, (hR k).2.2.1, hm k, ?_, (hR k).2.2.2.1, ?_⟩,
    fun k I _ hI o ↦ hm₀ (t k) ?_ o⟩
  · have h₁ := mul_le_mul_of_nonneg_left (clog_mul_cube_le q (hN k))
      (Nat.cast_nonneg (α := ℝ) s.power)
    have h₂ := mul_nonneg (Nat.cast_nonneg (α := ℝ) m₀) (Real.log_natCast_nonneg (n k * R k))
    rw [Nat.cast_add, Nat.cast_mul s.power]
    linarith
  · have hR' : 0 < R (k + 1) := two_pos.trans_le (hR (k + 1)).1
    have h : (s.power * t k + m₀) * R k ≤ (s.power * t (k + 1) + m₀) * R (k + 1) :=
      Nat.mul_le_mul (Nat.add_le_add_right (Nat.mul_le_mul_left _ (htm k)) _)
        (Nat.le_of_dvd hR' (hR k).2.2.2.1)
    have h' := Nat.mul_pos (hm (k + 1)) hR'
    exact (h.trans_lt (lt_two_mul_self h')).trans_eq (mul_assoc 2 _ _).symm
  · exact (hI.trans (Nat.mul_le_mul_right _ q.le_succ)).trans (Nat.le_pow_clog one_lt_two _)

end Center.UnitSite

/-- The object of a unit site is a generating site if every simple object has an isometry into one
of its powers. `module: charged-letters.of_simple` -/
theorem IsGeneratingSite.of_simple {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] (s : Center.UnitSite C)
    (h : ∀ S : C, Simple S → ∃ (m : ℕ) (v : S ⟶ tensorPow s.obj.1 m), v ≫ v† = 𝟙 S) :
    IsGeneratingSite s.obj.1 := by
  intro Z
  obtain ⟨n, S, u, hS, -, -, hu⟩ := exists_orthogonal_decomposition Z
  obtain ⟨m₀, hm₀⟩ := s.exists_isObjectCopies S fun i ↦ h (S i) (hS i)
  obtain ⟨v, hv⟩ := hm₀ n (I := Fin n) (by simpa using Nat.lt_two_pow_self.le) id
  refine ⟨_, ∑ i, (u i)† ≫ v i, ?_⟩
  have key (i : Fin n) : v i ≫ ∑ j, (v j)† ≫ u j = u i := by
    rw [Preadditive.comp_sum, Finset.sum_eq_single i]
    · rw [← Category.assoc, hv.1, Category.id_comp]
    · intro j _ hij
      rw [← Category.assoc, hv.2 i j hij.symm, Limits.zero_comp]
    · simp
  simp only [DaggerCategory.dagger_sum, DaggerCategory.dagger_comp, DaggerCategory.dagger_dagger,
    Preadditive.sum_comp, Category.assoc, key, hu]

/-- Every unitary fusion category has a unit site of power one whose object is a generating site.
`module: charged-letters.exists_site` -/
theorem exists_generating_unitSite {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] :
    ∃ s : Center.UnitSite C, s.power = 1 ∧ IsGeneratingSite s.obj.1 := by
  obtain ⟨n, S, S', p, hS, hp, hinj, hall⟩ := exists_standard_representatives C
  obtain ⟨X, x, hx, hx', -⟩ := exists_orthogonal_biproduct (n + 1) (Fin.cons (𝟙_ C) S)
  let y (i : Fin n) : S i ⟶ X := x i.succ
  have hsimple (T : C) (hT : Simple T) :
      ∃ (i : Fin n) (f : T ⟶ X) (ψ : T ⟶ S i), f = ψ ≫ y i ∧ f ≫ f† = 𝟙 T := by
    obtain ⟨i, hi⟩ := hall T hT
    have := hS i
    obtain ⟨ψ, hψ⟩ := exists_isUnitary_of_simple hi
    exact ⟨i, _, ψ.hom, rfl, comp_comp_dagger hψ.comp_dagger (hx i.succ)⟩
  obtain ⟨i, f, ψ, hf, hf'⟩ := hsimple (𝟙_ C) inferInstance
  have h₀ : x 0 ≫ f† = 0 := by
    have h : (x 0 : 𝟙_ C ⟶ X) ≫ (y i)† = 0 := hx' 0 i.succ i.succ_ne_zero.symm
    rw [hf, DaggerCategory.dagger_comp, reassoc_of% h, Limits.zero_comp]
  have h₁ : f ≫ (x 0)† = 0 := by simpa using congrArg DaggerCategory.dagger h₀
  have hw : IsUnitCopies ![x 0, f] := by
    refine ⟨fun b ↦ ?_, fun b c hbc ↦ ?_⟩
    · fin_cases b
      exacts [hx 0, hf']
    · fin_cases b <;> fin_cases c
      exacts [(hbc rfl).elim, h₀, h₁, (hbc rfl).elim]
  obtain ⟨s, -, η, hs, -, -, -, hη, -⟩ :=
    Center.UnitSite.exists_induced S S' hS hinj hall X (x 0) (hx 0) (.inr ⟨_, hw⟩)
  refine ⟨s, hs, .of_simple s fun T hT ↦ ?_⟩
  obtain ⟨-, g, -, -, hg⟩ := hsimple T hT
  exact ⟨1, (g ≫ η) ≫ (ρ_ s.obj.1).inv, comp_comp_dagger (comp_comp_dagger hg hη)
    (DaggerMonoidal.rightUnitor_isUnitary s.obj.1).symm.comp_dagger⟩

end CategoryTheory
