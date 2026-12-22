/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockPath
public import CftAnyons.Defs.SectorHamiltonian
public import CftAnyons.Defs.SectorWord
import CftAnyons.ForMathlib.FinRotate

/-!
# The program gate on a letter and the edges of the clock path

Part of module `sector-clock-chart`. The program gate acts on a final collecting head by the matrix
of the program and kills every other letter. The edges between the path words are of the five kinds,
at the cell of the moving letter.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory InnerProductSpace

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C]

omit [Preadditive C] [Linear ℂ C] [DaggerCategory C] in
private theorem comp_whiskerUnit {A X : C} (f : A ⟶ X) (S : X ⟶ X) :
    f ≫ (ρ_ X).inv ≫ S ▷ 𝟙_ C = (f ≫ S) ≫ (ρ_ X).inv := by
  rw [← rightUnitor_inv_naturality, Category.assoc]

omit [MonoidalCategory C] in
private theorem comp_sum_copies {Q F : Type*} [Fintype Q] [Fintype F] [DecidableEq (Q × F)]
    {A X : C} (u : Q × F → (A ⟶ X)) (hu : ∀ a b, u a ≫ (u b)† = if a = b then 𝟙 A else 0)
    (c : Q → F → F → ℂ) (q : Q) (x : F) :
    u (q, x) ≫ ∑ q, ∑ x, ∑ y, c q x y • ((u (q, x))† ≫ u (q, y)) = ∑ y, c q x y • u (q, y) := by
  rw [Preadditive.comp_sum, Finset.sum_eq_single q (fun q' _ hq ↦ ?_) (by simp),
    Preadditive.comp_sum, Finset.sum_eq_single x (fun x' _ hx ↦ ?_) (by simp),
    Preadditive.comp_sum]
  · refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc, hu, ite_eq_left rfl, Category.id_comp]
  · rw [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc, hu, ite_eq_right (by simpa using hx.symm),
      Limits.zero_comp, smul_zero]
  · simp only [Preadditive.comp_sum]
    refine Finset.sum_eq_zero fun x' _ ↦ Finset.sum_eq_zero fun y _ ↦ ?_
    rw [Linear.comp_smul, ← Category.assoc, hu, ite_eq_right fun e ↦ hq (Prod.ext_iff.1 e).1.symm,
      Limits.zero_comp, smul_zero]

variable {Q : Type*} {T : TrialObjects C Q} {X : C} {n R : ℕ} {V : Type*} [Fintype V]
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X}

/-- The program gate on a final head, whose index is `n * R - 1`: the matrix of the operator of the
trial between the stored data, turned to their order on the ring.
`module: sector-clock-chart.chart` -/
theorem letter_comp_sectorProgramGate [Fintype Q] [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (q : Q) (i : ℕ) (hi : 1 ≤ i)
    (hi' : i + 1 ≤ n * R) (hN : i + 1 = n * R) (x : Payload n R V (.G () i hi hi')) :
    (v ⟨.G q i hi hi', x⟩ : 𝟙_ C ⟶ X) ≫ (ρ_ X).inv ≫ sectorProgramGate v h K t =
      ∑ y : Payload n R V (.G () i hi hi'),
        (((clockNorm (n * R) / ((((n * R : ℕ) : ℝ) ^ 2)⁻¹) ^ 2 : ℝ) : ℂ) *
          ⟪(wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single (fun a ↦ y.1 (Fin.cast hN.symm a)) 1),
            K q ((wordShift (n * R) (Option V) ^ (finRotate (n * R) t : ℕ))
              (EuclideanSpace.single (fun a ↦ x.1 (Fin.cast hN.symm a)) 1))⟫_ℂ) •
          ((v ⟨.G q i hi hi', y⟩ : 𝟙_ C ⟶ X) ≫ (ρ_ X).inv) := by
  classical
  obtain rfl : i = n * R - 1 := by omega
  refine (comp_whiskerUnit _ _).trans ?_
  let u (a : Q × Payload n R V (.G () (n * R - 1) hi hi')) : 𝟙_ C ⟶ X :=
    v ⟨.G a.1 (n * R - 1) hi hi', a.2⟩
  have hu (a b) : u a ≫ (u b)† = if a = b then 𝟙 _ else 0 := by
    split_ifs with hab
    · rw [hab]; exact hv.1 _
    · refine hv.2 _ _ fun e ↦ hab ?_
      obtain ⟨a₁, a₂⟩ := a
      obtain ⟨b₁, b₂⟩ := b
      cases e
      rfl
  refine (congrArg (· ≫ (ρ_ X).inv) (comp_sum_copies u hu _ q x)).trans ?_
  rw [Preadditive.sum_comp]
  refine Finset.sum_congr rfl fun y _ ↦ ?_
  rw [Linear.smul_comp]
  refine congrArg (· • (u (q, y) ≫ (ρ_ X).inv)) ?_
  simp only [programSite, Matrix.cons_val_fin_one, dite_eq_left hN]

/-- The program gate vanishes on every letter that is not a final head.
`module: sector-clock-chart.chart` -/
theorem letter_comp_sectorProgramGate_eq_zero [Fintype Q] [DecidableEq V] (hv : IsObjectCopies v)
    (h : 2 ≤ n * R)
    (K : Q → EuclideanSpace ℂ (Fin (n * R) → Option V) →L[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) (t : Fin (n * R)) (l : SectorLetter Q n R V)
    (hl : ∀ q i hi hi', i + 1 = n * R → l.1 ≠ .G q i hi hi') :
    v l ≫ (ρ_ X).inv ≫ sectorProgramGate v h K t = 0 := by
  refine (comp_whiskerUnit _ _).trans ?_
  have hz : v l ≫ (∑ q, ∑ x : Payload n R V (.G () (n * R - 1) (by omega) (by omega)),
      ∑ y : Payload n R V (.G () (n * R - 1) (by omega) (by omega)),
        programSite (K q) t ![⟨_, x⟩] ![⟨_, y⟩] •
          ((v ⟨.G q (n * R - 1) (by omega) (by omega), x⟩)† ≫
            v ⟨.G q (n * R - 1) (by omega) (by omega), y⟩)) = 0 := by
    simp only [Preadditive.comp_sum, Linear.comp_smul]
    refine Finset.sum_eq_zero fun q _ ↦ Finset.sum_eq_zero fun x _ ↦
      Finset.sum_eq_zero fun y _ ↦ ?_
    rw [← Category.assoc, hv.2 l _ fun e ↦ hl q _ _ _ (by omega) (congrArg Sigma.fst e),
      Limits.zero_comp, smul_zero]
  exact (congrArg (· ≫ (ρ_ X).inv) hz).trans Limits.zero_comp

end CategoryTheory

namespace CftAnyons

/-- The offset of the next cell of the ring. -/
private theorem val_finRotate_sub {N : ℕ} (i j : Fin N) : ((finRotate N i - j : Fin N) : ℕ) =
    if ((i - j : Fin N) : ℕ) + 1 = N then 0 else ((i - j : Fin N) : ℕ) + 1 := by
  have key (a b : Fin N) : ((a - b : Fin N) : ℕ) = if b.val ≤ a.val then a.val - b.val
      else N - b.val + a.val := by
    rw [Fin.sub_def]
    change (N - b.val + a.val) % N = _
    split_ifs with h
    · rw [show N - b.val + a.val = a.val - b.val + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · exact Nat.mod_eq_of_lt (by omega)
  have hr : ((finRotate N i : Fin N) : ℕ) = if i.val + 1 = N then 0 else i.val + 1 := by
    rw [val_finRotate]
    split_ifs with h
    · rw [h, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  rw [key, key, hr]
  split_ifs <;> omega

/-- The letter of a path word at the offset `r` from the mark. -/
private def pathLetter {Q : Type*} {N : ℕ} (q : Q) (s : ClockStep N) (r : ℕ) : ClockLetter Q N :=
  match s with
  | .idle => if r = 0 then .B0 q else .R
  | .sweep y =>
      if r = 0 then .A q else if r < y.val + 1 then .L q
      else if r = y.val + 1 then .H q else .R
  | .done => if r = 0 then .B1 q else .L q
  | .branch k =>
      if hz : r = 0 then .P q
      else if hl : r < k.val + 1 then .D q r (by omega) (by have := k.isLt; omega)
      else if r = k.val + 1 then .G q (k.val + 1) (by omega) (by have := k.isLt; omega) else .R

private theorem clockPathWord_eq {Q : Type*} {N : ℕ} (q : Q) (j : Fin N) (s : ClockStep N)
    (t : Fin N) : clockPathWord q j s t = pathLetter q s ((t - j : Fin N) : ℕ) := by
  cases s <;> rfl

section Source

variable {Q : Type*} {N : ℕ} {μ : ClockMove Q N} {q : Q} {r r' : ℕ}

private theorem src_idle (h : μ.src = (pathLetter q .idle r, pathLetter q .idle r')) :
    r = 0 ∧ (μ = .emit q ∨ ∃ hn, μ = .collect q hn) := by
  obtain ⟨h₁, -⟩ := Prod.ext_iff.1 h
  clear h
  simp only [pathLetter] at h₁
  split_ifs at h₁ with hr <;> cases μ <;> simp_all [ClockMove.src]

private theorem src_sweep {y : Fin (N - 1)}
    (h : μ.src = (pathLetter q (.sweep y) r, pathLetter q (.sweep y) r')) :
    r = y.val + 1 ∧ μ = .carry q := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  clear h
  have hB : pathLetter q (.sweep y) r' ≠ .B1 q := by
    simp only [pathLetter]
    split_ifs <;> simp
  simp only [pathLetter] at h₁
  split_ifs at h₁ with h₀ hl hr <;> cases μ <;> simp only [ClockMove.src, reduceCtorEq] at h₁
  · cases h₁
    exact absurd h₂.symm hB
  · cases h₁
    exact ⟨hr, rfl⟩

private theorem src_done (h : μ.src = (pathLetter q .done r, pathLetter q .done r')) :
    r' = 0 ∧ μ = .absorb q := by
  obtain ⟨h₁, h₂⟩ := Prod.ext_iff.1 h
  clear h
  simp only [pathLetter] at h₁ h₂
  split_ifs at h₁ <;> cases μ <;> simp_all [ClockMove.src]

private theorem src_branch {k : Fin (N - 1)}
    (h : μ.src = (pathLetter q (.branch k) r, pathLetter q (.branch k) r')) :
    r = k.val + 1 ∧ ∃ h₁ h₂, μ = .extend q (k.val + 1) h₁ h₂ := by
  obtain ⟨h₁, -⟩ := Prod.ext_iff.1 h
  clear h
  simp only [pathLetter] at h₁
  split_ifs at h₁ with h₀ hl hr <;> cases μ <;> simp only [ClockMove.src, reduceCtorEq] at h₁
  cases h₁
  exact ⟨hr, _, _, rfl⟩

end Source

namespace MoveEdge

variable {Q : Type*} {n R : ℕ} (hN : 3 ≤ n * R) (δ : ℝ) (e : MoveEdge Q (n * R)) (q : Q)
  (j : Fin (n * R))

private theorem weight_eq : e.weight δ = e.kind.weight δ := by
  have h : e.1.1 e.1.2.1 = e.kind.src.1 := (congrArg Prod.fst e.kind_src).symm
  rw [weight, h]
  cases e.kind <;> rfl

variable {q j} in
private theorem kind_src_eq {s : ClockStep (n * R)} (hs : e.src = clockPathWord q j s) :
    e.kind.src = (pathLetter q s ((e.1.2.1 - j : Fin (n * R)) : ℕ),
      pathLetter q s ((finRotate (n * R) e.1.2.1 - j : Fin (n * R)) : ℕ)) := by
  rw [e.kind_src, hs, clockPathWord_eq, clockPathWord_eq]

variable {q j} in
private theorem kind_tgt_fst {s : ClockStep (n * R)} (ht : e.tgt = clockPathWord q j s) :
    e.kind.tgt.1 = pathLetter q s ((e.1.2.1 - j : Fin (n * R)) : ℕ) := by
  rw [← clockPathWord_eq, ← ht, e.kind_tgt, ← e.tgt_pair]

include hN

-- The source word alone fixes the offset and, but for the idle word, the kind. The hypotheses on
-- the length and on the target are kept, since they say which edge of the path is meant.
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false

/-- The edge from the idle word to the first sweep word. `module: sector-clock-chart.chart` -/
theorem kind_of_idle_sweep {y : Fin (n * R - 1)} (hy : y.val = 0)
    (hs : e.src = clockPathWord q j .idle) (ht : e.tgt = clockPathWord q j (.sweep y)) :
    e.kind = .emit q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = 0 ∧ e.weight δ = δ := by
  obtain ⟨hr, h | ⟨hn, h⟩⟩ := src_idle (kind_src_eq e hs)
  · exact ⟨h, hr, by rw [weight_eq, h]; rfl⟩
  · have := kind_tgt_fst e ht
    rw [h, hr] at this
    simp [ClockMove.tgt, pathLetter] at this

/-- An edge between two sweep words. `module: sector-clock-chart.chart` -/
theorem kind_of_sweep_sweep {y y' : Fin (n * R - 1)} (hy : y'.val = y.val + 1)
    (hs : e.src = clockPathWord q j (.sweep y)) (ht : e.tgt = clockPathWord q j (.sweep y')) :
    e.kind = .carry q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = y.val + 1 ∧ e.weight δ = 1 := by
  obtain ⟨hr, h⟩ := src_sweep (kind_src_eq e hs)
  exact ⟨h, hr, by rw [weight_eq, h]; rfl⟩

/-- The edge from the finished word to the last sweep word. `module: sector-clock-chart.chart` -/
theorem kind_of_done_sweep {y : Fin (n * R - 1)} (hy : y.val + 2 = n * R)
    (hs : e.src = clockPathWord q j .done) (ht : e.tgt = clockPathWord q j (.sweep y)) :
    e.kind = .absorb q ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = n * R - 1 ∧ e.weight δ = 1 := by
  obtain ⟨hr, h⟩ := src_done (kind_src_eq e hs)
  rw [val_finRotate_sub] at hr
  refine ⟨h, ?_, by rw [weight_eq, h]; rfl⟩
  split_ifs at hr
  omega

/-- The edge from the idle word to the first branch word. `module: sector-clock-chart.chart` -/
theorem kind_of_idle_branch {k : Fin (n * R - 1)} (hk : k.val = 0)
    (hs : e.src = clockPathWord q j .idle) (ht : e.tgt = clockPathWord q j (.branch k)) :
    e.kind = .collect q (by omega) ∧ ((e.1.2.1 - j : Fin (n * R)) : ℕ) = 0 ∧ e.weight δ = δ := by
  obtain ⟨hr, h | ⟨hn, h⟩⟩ := src_idle (kind_src_eq e hs)
  · have := kind_tgt_fst e ht
    rw [h, hr] at this
    simp [ClockMove.tgt, pathLetter] at this
  · exact ⟨h, hr, by rw [weight_eq, h]; rfl⟩

/-- An edge between two branch words. `module: sector-clock-chart.chart` -/
theorem kind_of_branch_branch {k k' : Fin (n * R - 1)} (hk : k'.val = k.val + 1)
    (hs : e.src = clockPathWord q j (.branch k)) (ht : e.tgt = clockPathWord q j (.branch k')) :
    e.kind = .extend q (k.val + 1) (by omega) (by omega) ∧
      ((e.1.2.1 - j : Fin (n * R)) : ℕ) = k.val + 1 ∧ e.weight δ = 1 := by
  obtain ⟨hr, _, _, h⟩ := src_branch (kind_src_eq e hs)
  exact ⟨h, hr, by rw [weight_eq, h]; rfl⟩

end MoveEdge

end CftAnyons
