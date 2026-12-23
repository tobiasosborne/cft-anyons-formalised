/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.GeneratingSite
public import CftAnyons.Defs.SectorModel
public import CftAnyons.Defs.UnitSite
public import Mathlib.SetTheory.Cardinal.Finite
import CftAnyons.Results.Carrier.NeutralRingSchedule
import CftAnyons.Results.Fusion.ChargedLetters

/-!
# The numbers and charged letters of the lattice tower

Module `sector-schedule`. The payload of a clock letter does not depend on its trial, so the letters
of the clock with a finite list of trials number at most `4 (|Q| + 1) (n R) ^ 3`. The objects of
these letters are among finitely many, so a site that is a unit site and a generating site has room
for orthonormal copies of all of them in blocks of logarithmic length.
-/

public section

universe v u

open CategoryTheory MonoidalCategory CftAnyons.UnitChart
open scoped DaggerCategory

namespace CftAnyons

/-- The trial of a clock letter, if it has one. -/
private def trial {Q : Type*} {n : ℕ} : ClockLetter Q n → Option Q
  | .B0 q | .A q | .B1 q | .P q | .L q | .H q | .D q .. | .G q .. => some q
  | .R => none

/-- A clock letter is determined by its trial and its kind. -/
private theorem trial_forget_injective {Q : Type*} {n : ℕ} :
    Function.Injective fun a : ClockLetter Q n ↦ (trial a, a.forget) := by
  intro a b h
  cases a <;> cases b <;> simp_all [trial, ClockLetter.forget]

/-- There are at most `4 (|Q| + 1) (n R) ^ 3` letters of the clock with the trials `Q`.
`module: sector-schedule.card` -/
theorem card_sectorLetter_le {Q : Type*} [Fintype Q] {n R : ℕ} {V : Type*} [Fintype V] (hn : 2 ≤ n)
    (hR : 2 ≤ R) (hV : Fintype.card V ^ n ≤ n * R) :
    Nat.card (SectorLetter Q n R V) ≤ 4 * (Fintype.card Q + 1) * (n * R) ^ 3 := by
  let Φ (x : SectorLetter Q n R V) :
      Option Q × (Σ a : ClockLetter Unit (n * R), Payload n R V a) := (trial x.1, ⟨x.1.forget, x.2⟩)
  have hΦ : Function.Injective Φ := by
    rintro ⟨a, x⟩ ⟨b, y⟩ h
    obtain ⟨h₁, h₂⟩ := Prod.mk.inj h
    obtain ⟨h₂, h₃⟩ := Sigma.mk.inj h₂
    obtain rfl : a = b := trial_forget_injective (Prod.ext h₁ h₂)
    exact congrArg _ (eq_of_heq h₃)
  calc Nat.card (SectorLetter Q n R V) ≤
        Nat.card (Option Q × (Σ a : ClockLetter Unit (n * R), Payload n R V a)) :=
        Nat.card_le_card_of_injective Φ hΦ
    _ = (Fintype.card Q + 1) *
        Fintype.card (Σ a : ClockLetter Unit (n * R), Payload n R V a) := by
      rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_option]
    _ ≤ (Fintype.card Q + 1) * (4 * (n * R) ^ 3) :=
      Nat.mul_le_mul_left _ (card_sigma_payload_le hn hR hV)
    _ = _ := by ring

end CftAnyons

namespace CategoryTheory

open CftAnyons

section Objects

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [DaggerCategory C] {Q : Type*}

/-- The objects of the clock letters of a list of trials, the unit first. -/
private def TrialObjects.objects (T : TrialObjects C Q) : Option (Q × Fin 3) → C
  | none => 𝟙_ C
  | some (q, 0) => T.mark q
  | some (q, 1) => T.swept q
  | some (q, 2) => T.probe q

/-- The place of the object of a clock letter in the finite list. -/
private def objectIndex {n : ℕ} : ClockLetter Q n → Option (Q × Fin 3)
  | .B0 q | .B1 q | .P q => some (q, 0)
  | .A q => some (q, 1)
  | .H q => some (q, 2)
  | .R | .L _ | .D .. | .G .. => none

private theorem TrialObjects.objects_objectIndex (T : TrialObjects C Q) {n : ℕ}
    (a : ClockLetter Q n) : T.objects (objectIndex a) = T.obj a := by
  cases a <;> rfl

end Objects

namespace Center

/-- A unit site that is a generating site has a schedule with charged letters for every finite list
of punctures with a probe and every sequence of rings. `module: sector-schedule.exists` -/
theorem UnitSite.nonempty_sectorSchedule {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (u : UnitSite C) (hu : IsGeneratingSite u.obj.1) {ι : Type*} [Finite ι] {ζ : ι → Puncture C}
    (P : SectorProbe ζ) (n d : ℕ → ℕ) (hn : ∀ k, 2 ≤ n k) (c : ℕ → ℝ) :
    Nonempty (SectorSchedule u.obj.1 P n d c) := by
  have := Fintype.ofFinite ι
  obtain ⟨R, m, L, hL, h, hv⟩ := u.exists_charged_schedule P.trials.objects (fun j ↦ hu _)
    (4 * (Fintype.card ι + 1)) n d hn c
  have hv' (k : ℕ) : ∃ v : ∀ a : SectorLetter ι (n k) (R k) (Fin (d k)),
      P.trials.obj a.1 ⟶ tensorPow u.obj.1 (m k), IsObjectCopies v := by
    have hcard : Fintype.card (SectorLetter ι (n k) (R k) (Fin (d k))) ≤
        4 * (Fintype.card ι + 1) * (n k * R k) ^ 3 := by
      rw [← Nat.card_eq_fintype_card]
      exact card_sectorLetter_le (hn k) (h k).1 (by simpa using (h k).2.1)
    have ho : (fun a : SectorLetter ι (n k) (R k) (Fin (d k)) ↦
        P.trials.objects (objectIndex a.1)) = fun a ↦ P.trials.obj a.1 :=
      funext fun a ↦ P.trials.objects_objectIndex a.1
    have := hv k hcard fun a ↦ objectIndex a.1
    change ∃ v : ∀ a, (fun a : SectorLetter ι (n k) (R k) (Fin (d k)) ↦
      P.trials.objects (objectIndex a.1)) a ⟶ _, IsObjectCopies v at this
    rwa [ho] at this
  choose v hv using hv'
  exact ⟨⟨R, m, fun k ↦ (h k).1, fun k ↦ (h k).2.2.2.1, fun k ↦ (h k).2.1, fun k ↦ (h k).2.2.1,
    fun k ↦ (h k).2.2.2.2.2.1, fun k ↦ (h k).2.2.2.2.2.2, L, hL, fun k ↦ (h k).2.2.2.2.1, v, hv⟩⟩

end Center

end CategoryTheory
