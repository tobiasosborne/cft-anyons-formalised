/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.FinRotatePow
public import CftAnyons.Results.Carrier.SectorClockMovesCore
public import CftAnyons.Results.Fusion.ObjectWordWindow

/-!
# The rows of the ring selector as isometries between word sectors

Module `sector-clock-moves`. A row of the ring selector reads the two cells of a clock move with the
letters of the source and of the target. For the three moves of the probe the gate of the move
carries the sector of the source word isometrically into the sector of the target word. For the two
collecting moves the target has fewer data, and the adjoint of the gate carries the sector of the
target isometrically into the sector of the source. The row measures the distance of the graph of
this isometry. The words need not be legal.

## Main results

* `CategoryTheory.Center.rowTarget_sub_rowSource_probe`: the moves of the probe.
* `CategoryTheory.Center.rowTarget_sub_rowSource_collect`: the collecting moves.
-/

@[expose] public section

universe v u

namespace CftAnyons

open UnitChart

section Data

variable {Q : Type*} {n R : ℕ} {V : Type*}

/-- The data determine the payloads of a pair of letters. -/
private theorem pairData_injective {a b : ClockLetter Unit (n * R)} :
    (pairData : Payload n R V a × Payload n R V b → List (Option V)).Injective := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := List.append_inj h (by simp)
  exact Prod.ext (Subtype.ext (List.ofFn_injective h₁)) (Subtype.ext (List.ofFn_injective h₂))

/-- For the moves of the probe the source and the target have the same data. -/
private theorem exists_pairData_probe {μ : ClockMove Q (n * R)} {q : Q}
    (hμ : μ = .emit q ∨ μ = .carry q ∨ μ = .absorb q) :
    (∀ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
      ∃ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget, pairData y = pairData x) ∧
    ∀ y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget,
      ∃ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
        pairData y = pairData x := by
  rcases hμ with rfl | rfl | rfl <;>
    exact ⟨fun x ↦ ⟨(⟨x.1.1, trivial⟩, ⟨x.2.1, trivial⟩), rfl⟩,
      fun y ↦ ⟨(⟨y.1.1, trivial⟩, ⟨y.2.1, trivial⟩), rfl⟩⟩

/-- For the collecting moves all data of the target are data of the source, since a prefix of a
sparse prefix is a sparse prefix. -/
private theorem exists_pairData_collect {μ : ClockMove Q (n * R)} {q : Q}
    (hμ : (∃ hn, μ = .collect q hn) ∨ ∃ i hi hn, μ = .extend q i hi hn)
    (y : Payload n R V μ.tgt.1.forget × Payload n R V μ.tgt.2.forget) :
    ∃ x : Payload n R V μ.src.1.forget × Payload n R V μ.src.2.forget,
      pairData y = pairData x := by
  rcases hμ with ⟨hn, rfl⟩ | ⟨i, hi, hn, rfl⟩
  · let g : Fin 2 → Option V := y.2.1
    refine ⟨(⟨fun _ ↦ g 0, trivial⟩, ⟨fun _ ↦ g 1, trivial⟩), ?_⟩
    change List.ofFn (n := 0) y.1.1 ++ List.ofFn g =
      List.ofFn (n := 1) (fun _ ↦ g 0) ++ List.ofFn (n := 1) (fun _ ↦ g 1)
    simp [List.ofFn_succ]
  · let g : Fin (i + 1 + 1) → Option V := y.2.1
    obtain ⟨s, u, hg⟩ := y.2.2
    refine ⟨(⟨fun t : Fin (i + 1) ↦ g t.castSucc, s, u, fun t ↦ hg t.castSucc⟩,
      ⟨fun _ ↦ g (Fin.last _), trivial⟩), ?_⟩
    change List.ofFn (n := 0) y.1.1 ++ List.ofFn g =
      List.ofFn (fun t : Fin (i + 1) ↦ g t.castSucc) ++ List.ofFn (n := 1) (fun _ ↦ g (Fin.last _))
    rw [List.ofFn_succ' g]
    simp

end Data

section Cells

variable {N : ℕ}

/-- The first cell after turning by `j`. -/
private theorem finRotate_zpow_zero (h : 2 + (N - 2) = N) (j : Fin N) :
    (finRotate N ^ ((j : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd (N - 2) 0)) = j := by
  apply Fin.ext
  rw [zpow_natCast, val_finRotate_pow]
  simp [Nat.mod_eq_of_lt j.isLt]

/-- The second cell after turning by `j`. -/
private theorem finRotate_zpow_one (h : 2 + (N - 2) = N) (j : Fin N) :
    (finRotate N ^ ((j : ℕ) : ℤ)) (Fin.cast h (Fin.castAdd (N - 2) 1)) = finRotate N j := by
  apply Fin.ext
  rw [zpow_natCast, val_finRotate_pow, val_finRotate]
  simp [Nat.add_comm]

/-- A move does not change the letters outside its pair of cells. -/
private theorem MoveEdge.tgt_outside {Q : Type*} (h : 2 + (N - 2) = N) (e : MoveEdge Q N)
    (i : Fin (N - 2)) :
    e.tgt ((finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i))) =
      e.src ((finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i))) := by
  have h₀ : (finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i)) ≠ e.1.2.1 := by
    conv_rhs => rw [← finRotate_zpow_zero h e.1.2.1]
    exact fun e' ↦ by simpa using congrArg Fin.val (Equiv.injective _ e')
  have h₁ : (finRotate N ^ ((e.1.2.1 : ℕ) : ℤ)) (Fin.cast h (Fin.natAdd 2 i)) ≠
      finRotate N e.1.2.1 := by
    conv_rhs => rw [← finRotate_zpow_one h e.1.2.1]
    exact fun e' ↦ by
      have := congrArg Fin.val (Equiv.injective _ e')
      simp at this
      omega
  rw [tgt, replacePair, Function.update_of_ne h₁, Function.update_of_ne h₀]
  rfl

end Cells

end CftAnyons

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory

section Pairs

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The pair of two letters is the word of length two, up to a unitor. -/
private theorem letterPair_eq_objectWord {A : Fin 2 → C} (v : ∀ i, A i ⟶ X) :
    letterPair (v 0) (v 1) = A 0 ◁ (ρ_ (A 1)).inv ≫ objectWord 2 v := by
  change v 0 ⊗ₘ (v 1 ≫ (ρ_ X).inv) = A 0 ◁ (ρ_ (A 1)).inv ≫ (v 0 ⊗ₘ (v 1 ⊗ₘ 𝟙 (𝟙_ C)))
  rw [whiskerLeft_comp_tensorHom, tensorHom_id, rightUnitor_inv_naturality]

variable [Preadditive C] [DaggerCategory C] [DaggerMonoidal C]

private theorem letterPair_comp_dagger {A B A' B' : C} (x : A ⟶ X) (y : B ⟶ X) (x' : A' ⟶ X)
    (y' : B' ⟶ X) : letterPair x y ≫ (letterPair x' y')† = (x ≫ x'†) ⊗ₘ (y ≫ y'†) := by
  simp [letterPair]

variable [MonoidalPreadditive C]

/-- The pairs of letters with given clock letters are orthonormal copies. -/
private theorem isObjectCopies_letterPair {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*}
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v)
    (a b : ClockLetter Q (n * R)) :
    IsObjectCopies fun x : Payload n R V a.forget × Payload n R V b.forget ↦
      letterPair (v ⟨a, x.1⟩) (v ⟨b, x.2⟩) := by
  refine ⟨fun x ↦ ?_, fun x y hxy ↦ ?_⟩
  · rw [letterPair_comp_dagger, hv.1, hv.1, id_tensorHom_id]
  · rw [letterPair_comp_dagger]
    by_cases h : x.1 = y.1
    · have h₂ : x.2 ≠ y.2 := fun h' ↦ hxy (Prod.ext h h')
      rw [hv.2 _ _ fun e ↦ h₂ (eq_of_heq (Sigma.mk.inj e).2)]
      simp [tensorHom_def]
    · rw [hv.2 _ _ fun e ↦ h (eq_of_heq (Sigma.mk.inj e).2)]
      simp [tensorHom_def]

/-- The morphism of a clock move is an isometry. -/
private theorem TrialObjects.move_comp_dagger {Q : Type*} (T : TrialObjects C Q) {n : ℕ}
    (μ : ClockMove Q n) : T.move μ ≫ (T.move μ)† = 𝟙 _ := by
  cases μ with
  | emit q => simp [TrialObjects.move, reassoc_of% T.after_isometry q]; rfl
  | carry q => simp [TrialObjects.move]; rfl
  | absorb q => simp [TrialObjects.move, reassoc_of% T.before_isometry q]; rfl
  | collect q hn => simp [TrialObjects.move]; rfl
  | extend q i hi hn => simp [TrialObjects.move]; rfl

/-- The morphism of a collecting move is unitary. -/
private theorem TrialObjects.dagger_comp_move {Q : Type*} (T : TrialObjects C Q) {n : ℕ}
    {μ : ClockMove Q n} {q : Q}
    (hμ : (∃ hn, μ = .collect q hn) ∨ ∃ i hi hn, μ = .extend q i hi hn) :
    (T.move μ)† ≫ T.move μ = 𝟙 _ := by
  rcases hμ with ⟨hn, rfl⟩ | ⟨i, hi, hn, rfl⟩ <;> simp [TrialObjects.move] <;> rfl

end Pairs

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The states of a word are the states with a pair of letters at the cells `j`, `j + 1` beside the
word of the other cells. -/
private theorem exists_eq_comp_objectWord_iff (z : Center C) (hz : z.2.IsUnitary) (X X' : C)
    [ExactPairing X X'] [IsStandard X X'] {m M : ℕ} [NeZero M] (h : 2 + m = M) (j : ℤ)
    {A : Fin M → C} (v : ∀ i, A i ⟶ X) (ψ : z.1 ⟶ tensorPow X M) :
    let l : Fin 2 → Fin M := fun i ↦ (finRotate M ^ j) (Fin.cast h (Fin.castAdd m i))
    let r : Fin m → Fin M := fun i ↦ (finRotate M ^ j) (Fin.cast h (Fin.natAdd 2 i))
    (∃ f : z.1 ⟶ wordObj M A, ψ = f ≫ objectWord M v) ↔
      ∃ f : z.1 ⟶ (A (l 0) ⊗ A (l 1)) ⊗ wordObj m fun i ↦ A (r i),
        ψ = (ringRotation z X X' M ^ j) ((f ≫ (letterPair (v (l 0)) (v (l 1)) ⊗ₘ
          objectWord m fun i ↦ v (r i))) ≫ (tensorPowIso X h).hom) := by
  intro l r
  obtain ⟨Ψ, -, hΨ⟩ := exists_objectWord_window z hz h j A
  let κ : A (l 0) ⊗ A (l 1) ≅ wordObj 2 fun i ↦ A (l i) := whiskerLeftIso _ (ρ_ (A (l 1))).symm
  have hκ : letterPair (v (l 0)) (v (l 1)) = κ.hom ≫ objectWord 2 fun i ↦ v (l i) :=
    letterPair_eq_objectWord fun i ↦ v (l i)
  have key (f : z.1 ⟶ (A (l 0) ⊗ A (l 1)) ⊗ wordObj m fun i ↦ A (r i)) :
      (f ≫ (letterPair (v (l 0)) (v (l 1)) ⊗ₘ objectWord m fun i ↦ v (r i))) ≫
        (tensorPowIso X h).hom = (f ≫ κ.hom ▷ _) ≫ ((objectWord 2 fun i ↦ v (l i)) ⊗ₘ
          objectWord m fun i ↦ v (r i)) ≫ (tensorPowIso X h).hom := by
    rw [hκ, Category.assoc, Category.assoc, whiskerRight_comp_tensorHom_assoc]
  constructor
  · rintro ⟨f, rfl⟩
    refine ⟨Ψ f ≫ κ.inv ▷ _, ?_⟩
    rw [key, hΨ X X' v f, Category.assoc (Ψ f), inv_hom_whiskerRight, Category.comp_id]
  · rintro ⟨f, rfl⟩
    refine ⟨Ψ.symm (f ≫ κ.hom ▷ _), ?_⟩
    rw [key, hΨ X X' v, LinearEquiv.apply_symm_apply]

variable (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C) [ExactPairing z.1 a']
  [ExactPairing X X'] [IsStandard X X'] {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*}
  [Fintype V] (v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X)

include hz in
/-- The sector of a word is spanned by the states with a pair of letters at the cells `j`, `j + 1`
beside a word of the other cells. -/
private theorem wordSector_eq_span (h : 2 + (n * R - 2) = n * R) [NeZero (n * R)] (j : ℤ)
    {w : Fin (n * R) → ClockLetter Q (n * R)} {s₀ s₁ : ClockLetter Q (n * R)}
    {o : Fin (n * R - 2) → ClockLetter Q (n * R)}
    (h₀ : w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd (n * R - 2) 0))) = s₀)
    (h₁ : w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.castAdd (n * R - 2) 1))) = s₁)
    (ho : ∀ i, w ((finRotate (n * R) ^ j) (Fin.cast h (Fin.natAdd 2 i))) = o i) :
    wordSector z a' X v w = Submodule.span ℂ {ψ : RingSpace z a' X (n * R) |
      ∃ (x : Payload n R V s₀.forget × Payload n R V s₁.forget)
        (c : ∀ i, Payload n R V (o i).forget)
        (f : z.1 ⟶ (T.obj s₀ ⊗ T.obj s₁) ⊗ wordObj (n * R - 2) fun i ↦ T.obj (o i)),
        ψ = (ringRotation z X X' (n * R) ^ j)
          ((f ≫ (letterPair (v ⟨s₀, x.1⟩) (v ⟨s₁, x.2⟩) ⊗ₘ
            objectWord (n * R - 2) fun i ↦ v ⟨o i, c i⟩)) ≫ (tensorPowIso X h).hom)} := by
  obtain rfl := funext ho
  subst h₀ h₁
  let e : Fin 2 ⊕ Fin (n * R - 2) ≃ Fin (n * R) :=
    (finSumFinEquiv.trans (finCongr h)).trans (finRotate (n * R) ^ j)
  refine congrArg (Submodule.span ℂ) (Set.ext fun ψ ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf⟩ := (exists_eq_comp_objectWord_iff z hz X X' h j (fun i ↦ v ⟨w i, x i⟩) ψ).1 hx
    exact ⟨(x _, x _), fun i ↦ x _, f, hf⟩
  · rintro ⟨⟨x₀, x₁⟩, c, f, hf⟩
    obtain ⟨y, hy⟩ : ∃ y : ∀ i, Payload n R V (w i).forget, ∀ i, y (e i) =
        Sum.rec (motive := fun i ↦ Payload n R V (w (e i)).forget)
          (Fin.cases x₀ (Fin.cases x₁ Fin.elim0)) c i :=
      ⟨Equiv.piCongrLeft (fun i ↦ Payload n R V (w i).forget) e _,
        Equiv.piCongrLeft_apply_apply _ _ _⟩
    obtain rfl : y _ = x₀ := hy (.inl 0)
    obtain rfl : y _ = x₁ := hy (.inl 1)
    obtain rfl : (fun i ↦ y _) = c := funext fun i ↦ hy (.inr i)
    exact ⟨y, (exists_eq_comp_objectWord_iff z hz X X' h j (fun i ↦ v ⟨w i, y i⟩) ψ).2 ⟨f, hf⟩⟩

end Center

end CategoryTheory
