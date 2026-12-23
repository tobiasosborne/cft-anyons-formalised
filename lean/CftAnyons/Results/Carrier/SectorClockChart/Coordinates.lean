/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ClockKernelVector
public import CftAnyons.Results.Carrier.SectorClockChart.States

/-!
# Coordinates of the sectors of the path words

Module `sector-clock-chart`, the payloads and the relative words. In a path word that is read from
its mark, the free data of the letters are a word of data, one datum for every cell: a letter with
one register has the datum of its cell, and the collecting head has the data of all cells up to its
own. For the branch words the data of the head are a prefix of a sparse word.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct

section Letters

variable {Q : Type*} {n R : ℕ} {V : Type*}

/-- The cell `r` after the mark, on the ring. -/
private theorem clockPathWord_rotate {N : ℕ} (q : Q) (j : Fin N) (s : ClockStep N) (r : Fin N) :
    clockPathWord q j s ((finRotate N ^ (j : ℕ)) r) =
      haveI : NeZero N := j.neZero; clockPathWord q 0 s r := by
  have : NeZero N := j.neZero
  have h : (finRotate N ^ (j : ℕ)) r = j + r := by
    apply Fin.ext
    rw [val_finRotate_pow, Fin.val_add, add_comm]
  rw [h, clockPathWord_add]

/-- A letter with one register and the datum `d`. For the other letters the value is not used. -/
private def reg (a : ClockLetter Q (n * R)) (d : Option V) : SectorLetter Q n R V :=
  match a with
  | .B0 q => ⟨.B0 q, ⟨fun _ ↦ d, trivial⟩⟩
  | .A q => ⟨.A q, ⟨fun _ ↦ d, trivial⟩⟩
  | .B1 q => ⟨.B1 q, ⟨fun _ ↦ d, trivial⟩⟩
  | .L q => ⟨.L q, ⟨fun _ ↦ d, trivial⟩⟩
  | .H q => ⟨.H q, ⟨fun _ ↦ d, trivial⟩⟩
  | _ => ⟨.R, ⟨fun _ ↦ d, trivial⟩⟩

/-- The letters with one register. -/
private def IsReg : ClockLetter Q (n * R) → Prop
  | .P _ | .D .. | .G .. => False
  | _ => True

private theorem reg_injective (a : ClockLetter Q (n * R)) :
    (reg (V := V) a).Injective := by
  intro d d' h
  cases a <;>
    exact congrFun (congrArg Subtype.val (eq_of_heq (Sigma.mk.inj h).2)) (0 : Fin 1)

private theorem exists_eq_reg_iff {a : ClockLetter Q (n * R)} (ha : IsReg a)
    (l : SectorLetter Q n R V) : l.1 = a ↔ ∃ d, l = reg a d := by
  constructor
  · obtain ⟨b, p⟩ := l
    rintro rfl
    cases b <;> first
      | exact ha.elim
      | exact ⟨p.1 (0 : Fin 1), congrArg (Sigma.mk _) (Subtype.ext (funext fun t ↦
          congrArg p.1 (Subsingleton.elim (α := Fin 1) t 0)))⟩
  · rintro ⟨d, rfl⟩
    cases a <;> first | exact ha.elim | rfl

/-- A letter with its object, for the letter `a` of a path word. -/
private theorem sigma_reg_eq {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C] {T : TrialObjects C Q}
    {X : C} (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X) {a a' : ClockLetter Q (n * R)}
    (h : a = a') (d : Option V) :
    (⟨_, v (reg a d)⟩ : Σ D, D ⟶ X) = ⟨_, v (reg a' d)⟩ := by
  rw [h]

/-- The payloads of a word whose letters all have one register are the words of data. -/
private theorem forall_eq_reg_iff {w : Fin (n * R) → ClockLetter Q (n * R)} (hw : ∀ r, IsReg (w r))
    (μ : Fin (n * R) → SectorLetter Q n R V) :
    (∀ r, (μ r).1 = w r) ↔ ∃ b : Fin (n * R) → Option V, μ = fun r ↦ reg (w r) (b r) := by
  constructor
  · intro h
    choose b hb using fun r ↦ (exists_eq_reg_iff (hw r) (μ r)).1 (h r)
    exact ⟨b, funext hb⟩
  · rintro ⟨b, rfl⟩ r
    exact (exists_eq_reg_iff (hw r) _).2 ⟨_, rfl⟩

private theorem reg_word_injective (w : Fin (n * R) → ClockLetter Q (n * R)) :
    Function.Injective fun (b : Fin (n * R) → Option V) r ↦ reg (w r) (b r) :=
  fun _ _ h ↦ funext fun r ↦ reg_injective _ (congrFun h r)

end Letters

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
  (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
  [ExactPairing X X'] [IsStandard X X']
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)

include hz hv

/-- Coordinates for the path words whose letters all have one register. -/
private theorem exists_coordinates_reg {O : C} (q : Q) (j : Fin (n * R)) [NeZero (n * R)]
    (s : ClockStep (n * R)) (hs : ∀ r : Fin (n * R), IsReg (clockPathWord q 0 s r))
    (ω : (Fin (n * R) → Option V) → (O ⟶ tensorPow X (n * R)))
    (hω : ∀ b, ∃ E : wordObj (n * R)
        (fun r ↦ T.obj (reg (n := n) (R := R) (clockPathWord q 0 s r) (b r)).1) ≅ O,
      E.IsUnitary ∧ objectWord (n * R) (fun r ↦ v (reg (clockPathWord q 0 s r) (b r))) =
        E.hom ≫ ω b) :
    ∃ B : wordSector z a' X v (clockPathWord q j s) →ₗᵢ[ℂ]
        HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V),
      LinearMap.range B.toLinearMap = ⊤ ∧
      (∀ b (m : z.1 ⟶ O), ∃ x : wordSector z a' X v (clockPathWord q j s),
        (x : RingSpace z a' X (n * R)) =
          (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b) ∧
        B x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] EuclideanSpace.single b 1) ∧
      Submodule.span ℂ {x : wordSector z a' X v (clockPathWord q j s) | ∃ b, ∃ m : z.1 ⟶ O,
        (x : RingSpace z a' X (n * R)) =
          (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b)} = ⊤ := by
  obtain ⟨B, hr, hB, ht⟩ := exists_wordSector_relative_coordinates z hz a' X X' hv id
    Function.injective_id _ (reg_word_injective _) ω hω j (clockPathWord q j s) (fun μ ↦ by
      simp only [clockPathWord_rotate]
      exact forall_eq_reg_iff hs μ)
  refine ⟨B, hr.trans (LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective _ ?_)), hB, ht⟩
  have h : Submodule.span ℂ (Set.range fun b : Fin (n * R) → Option V ↦
      EuclideanSpace.single (id b) (1 : ℂ)) = ⊤ := by
    rw [← (EuclideanSpace.basisFun (Fin (n * R) → Option V) ℂ).toBasis.span_eq]
    congr 2
    funext b
    simp
  rw [h]
  exact fun x ↦ ⟨⟨x, trivial⟩, rfl⟩

/-- Coordinates for the path words whose letters all have one register, with a unitary of the
data. -/
private theorem exists_coordinates_reg_equiv {O : C} (q : Q) (j : Fin (n * R)) [NeZero (n * R)]
    (s : ClockStep (n * R)) (hs : ∀ r : Fin (n * R), IsReg (clockPathWord q 0 s r))
    (ω : (Fin (n * R) → Option V) → (O ⟶ tensorPow X (n * R)))
    (hω : ∀ b, ∃ E : wordObj (n * R)
        (fun r ↦ T.obj (reg (n := n) (R := R) (clockPathWord q 0 s r) (b r)).1) ≅ O,
      E.IsUnitary ∧ objectWord (n * R) (fun r ↦ v (reg (clockPathWord q 0 s r) (b r))) =
        E.hom ≫ ω b)
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    ∃ Θ : wordSector z a' X v (clockPathWord q j s) ≃ₗᵢ[ℂ]
        HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V),
      ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ O),
        (Θ.symm ((m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
          RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫ ω b) := by
  obtain ⟨B, hr, hB, -⟩ := exists_coordinates_reg z hz a' X X' hv q j s hs ω hω
  let Θ := (LinearIsometryEquiv.ofSurjective B (LinearMap.range_eq_top.1 hr)).trans
    (A.lTensor (HomSpace z.1 a' O))
  refine ⟨Θ, fun b m ↦ ?_⟩
  obtain ⟨x, hx, hBx⟩ := hB b m
  have e : Θ x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1) :=
    congrArg (A.lTensor (HomSpace z.1 a' O)) hBx
  exact (congrArg Subtype.val ((congrArg Θ.symm e.symm).trans (Θ.symm_apply_apply x))).trans hx

/-- Coordinates of the idle words. The state with the coordinate `m ⊗ A b` is the word with the data
`b`, read from the mark and turned to the cell `j`, for any unitary `A` of the data. -/
theorem exists_idle_coordinates [NeZero (n * R)] (q : Q) (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    ∃ Θ : wordSector z a' X v (clockPathWord q j .idle) ≃ₗᵢ[ℂ]
        HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V),
      ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.mark q),
        (Θ.symm ((m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
          RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫
      markWord (v ⟨.B0 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.R, ⟨fun _ ↦ b i, trivial⟩⟩) := by
  have h₀ : clockPathWord q 0 .idle (0 : Fin (n * R)) = .B0 q := by simp [clockPathWord]
  have h₁ (r : Fin (n * R)) (hr : r ≠ 0) : clockPathWord q 0 .idle r = .R := by
    simp [clockPathWord, hr]
  refine exists_coordinates_reg_equiv z hz a' X X' hv q j .idle (fun r ↦ ?_) _ (fun b ↦ ?_) A
  · by_cases hr : r = 0
    · rw [hr, h₀]
      trivial
    · rw [h₁ r hr]
      trivial
  · exact exists_objectWord_eq_markWord_of_sigma _ _ _ (sigma_reg_eq v h₀ _)
      fun i hi ↦ sigma_reg_eq v (h₁ i hi) _

/-- Coordinates of the finished words. -/
theorem exists_done_coordinates [NeZero (n * R)] (q : Q) (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    ∃ Θ : wordSector z a' X v (clockPathWord q j .done) ≃ₗᵢ[ℂ]
        HomSpace z.1 a' (T.mark q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V),
      ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.mark q),
        (Θ.symm ((m : HomSpace z.1 a' (T.mark q)) ⊗ₜ[ℂ] A (EuclideanSpace.single b 1)) :
          RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫
      markWord (v ⟨.B1 q, ⟨fun _ ↦ b 0, trivial⟩⟩) id (n * R) 0
        fun i ↦ v ⟨.L q, ⟨fun _ ↦ b i, trivial⟩⟩) := by
  have h₀ : clockPathWord q 0 .done (0 : Fin (n * R)) = .B1 q := by simp [clockPathWord]
  have h₁ (r : Fin (n * R)) (hr : r ≠ 0) : clockPathWord q 0 .done r = .L q := by
    simp [clockPathWord, hr]
  refine exists_coordinates_reg_equiv z hz a' X X' hv q j .done (fun r ↦ ?_) _ (fun b ↦ ?_) A
  · by_cases hr : r = 0
    · rw [hr, h₀]
      trivial
    · rw [h₁ r hr]
      trivial
  · exact exists_objectWord_eq_markWord_of_sigma _ _ _ (sigma_reg_eq v h₀ _)
      fun i hi ↦ sigma_reg_eq v (h₁ i hi) _

/-- Coordinates of the sweep words. -/
theorem exists_sweep_coordinates [NeZero (n * R)] (hN : n * R - 1 + 1 = n * R)
    (y : Fin (n * R - 1)) (q : Q) (j : Fin (n * R))
    (A : EuclideanSpace ℂ (Fin (n * R) → Option V) ≃ₗᵢ[ℂ]
      EuclideanSpace ℂ (Fin (n * R) → Option V)) :
    ∃ Θ : wordSector z a' X v (clockPathWord q j (.sweep y)) ≃ₗᵢ[ℂ]
        HomSpace z.1 a' (T.swept q ⊗ T.probe q) ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V),
      ∀ (b : Fin (n * R) → Option V) (m : z.1 ⟶ T.swept q ⊗ T.probe q),
        (Θ.symm ((m : HomSpace z.1 a' (T.swept q ⊗ T.probe q)) ⊗ₜ[ℂ]
          A (EuclideanSpace.single b 1)) :
          RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ (j : ℕ)) (m ≫
      pairWord (v ⟨.A q, ⟨fun _ ↦ b 0, trivial⟩⟩) (v ⟨.H q, ⟨fun _ ↦ b ⟨y + 1, by omega⟩, trivial⟩⟩)
        id (n * R - 1) y (fun i ↦ if i.val < y.val then
          v ⟨.L q, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩
          else v ⟨.R, ⟨fun _ ↦ b ⟨i + 1, by omega⟩, trivial⟩⟩) ≫
        eqToHom (congrArg (tensorPow X) hN)) := by
  have h₀ : clockPathWord q 0 (.sweep y) (⟨0, by omega⟩ : Fin (n * R)) = .A q := by
    simp [clockPathWord]
  have h₁ (i : ℕ) (hi : i + 1 < n * R) : clockPathWord q 0 (.sweep y) (⟨i + 1, hi⟩ : Fin (n * R)) =
      if i < y.val then .L q else if i = y.val then .H q else .R := by
    simp [clockPathWord]
  refine exists_coordinates_reg_equiv z hz a' X X' hv q j (.sweep y) (fun r ↦ ?_) _ (fun b ↦ ?_) A
  · obtain ⟨_ | i, hi⟩ := r
    · rw [h₀]
      trivial
    · rw [h₁ i hi]
      split_ifs <;> trivial
  · have h₂ : clockPathWord q 0 (.sweep y) (⟨y + 1, by omega⟩ : Fin (n * R)) = .H q :=
      (h₁ y (by omega)).trans (by simp)
    refine exists_objectWord_eq_pairWord_of_sigma hN _ _ _ y _ (sigma_reg_eq v h₀ _)
      (sigma_reg_eq v h₂ _) fun i hi ↦ ?_
    have hi' : i.val ≠ y.val := fun e ↦ hi (Fin.ext e)
    by_cases hlt : i.val < y.val
    · exact (sigma_reg_eq v ((h₁ i (by omega)).trans (ite_eq_left hlt)) _).trans
        (congrArg (Sigma.mk (𝟙_ C)) (ite_eq_left hlt).symm)
    · have h₃ : clockPathWord q 0 (.sweep y) (⟨i + 1, by omega⟩ : Fin (n * R)) = .R :=
        (h₁ i (by omega)).trans (by simp [hlt, hi'])
      exact (sigma_reg_eq v h₃ _).trans
        (congrArg (Sigma.mk (𝟙_ C)) (ite_eq_right hlt).symm)

end Center

end CategoryTheory
