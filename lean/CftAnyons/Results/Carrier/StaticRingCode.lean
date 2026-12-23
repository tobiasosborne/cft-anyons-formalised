/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.StaticRing
public import CftAnyons.Defs.UnitaryCentre
public import CftAnyons.Defs.UnitaryFusion.UnitBlock
public import CftAnyons.Defs.UnitaryFusion.UnitTrace
public import CftAnyons.Results.Carrier.StaticRingCode.Matrices
public import CftAnyons.Results.Carrier.UnitCodeRing
public import CftAnyons.Results.Carrier.UnitCodeSector
public import CftAnyons.Results.Carrier.UnitSpinLift
public import CftAnyons.Results.Carrier.UnusedSector
public import CftAnyons.Results.Fusion.RingLocality
public import CftAnyons.Results.Limits.AllPunctureBound

/-!
# The static Hamiltonian at every puncture

The static Hamiltonian on the ring of `N = n * R` blocks is a sum of arc operators on one and two
blocks, defined at every object `z` of the centre. On a state `f ≫ b_u` with `f : z ⟶ 𝟙` and a word
`u` of letters of the chain it acts by the matrix of the chain Hamiltonian. Off these states the
penalty `R ^ 36` dominates. So the Hamiltonian is nonnegative at every puncture with a unitary
half-braiding if the chain Hamiltonian minus its constant is.

The matrices of the chain are studied in `StaticRingCode.Matrices`.

## Main results

* `CategoryTheory.Center.staticHamiltonian_comp_unitWord`: the action on words.
* `CategoryTheory.Center.staticTerm_spec`: self-adjointness and size of one summand.
* `CategoryTheory.Center.staticHamiltonian_ge_of_orthogonal`: the lower bound off the words.
* `CategoryTheory.Center.staticHamiltonian_nonneg`: positivity.
* `CategoryTheory.Center.exists_wordIsometry_chain`: the isometry of words at the unit.
-/

@[expose] public section

universe v u

open CftAnyons ContinuousLinearMap
open scoped CategoryTheory.DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

open MonoidalCategory ExactPairing

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]

/-! ### The projections onto sets of letters -/

section Letters

variable {B : C} {ι : Type*} [Fintype ι] (b : ι → (𝟙_ C ⟶ B)) (s : ι → Bool)

/-- The sum of the projections onto the letters in the set `s`. -/
private def lettersEnd : B ⟶ B := ∑ l, if s l then (b l)† ≫ b l else 0

private theorem dagger_lettersEnd : (lettersEnd b s)† = lettersEnd b s := by
  rw [lettersEnd, DaggerCategory.dagger_sum]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs <;> simp

variable {b}

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem comp_lettersEnd (hb : IsUnitCopies b) (l : ι) :
    b l ≫ lettersEnd b s = if s l then b l else 0 := by
  classical
  rw [lettersEnd, Preadditive.comp_sum, Finset.sum_eq_single l]
  · split_ifs
    · rw [← Category.assoc, hb.1, Category.id_comp]
    · exact Limits.comp_zero
  · intro m _ hm
    split_ifs
    · rw [← Category.assoc, hb.2 _ _ hm.symm, Limits.zero_comp]
    · exact Limits.comp_zero
  · simp

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem lettersEnd_comp_self (hb : IsUnitCopies b) :
    lettersEnd b s ≫ lettersEnd b s = lettersEnd b s := by
  conv_lhs => arg 1; rw [lettersEnd]
  rw [Preadditive.sum_comp, lettersEnd]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  split_ifs with h
  · rw [Category.assoc]
    refine congrArg ((b l)† ≫ ·) ((comp_lettersEnd s hb l).trans ?_)
    rw [h]
    rfl
  · exact Limits.zero_comp

variable (b)

/-- The projection `lettersEnd` on words of length one. -/
private def lettersGate : tensorPow B 1 ⟶ tensorPow B 1 := lettersEnd b s ▷ 𝟙_ C

private theorem dagger_lettersGate : (lettersGate b s)† = lettersGate b s := by
  change (lettersEnd b s ▷ 𝟙_ C)† = lettersEnd b s ▷ 𝟙_ C
  rw [DaggerMonoidal.dagger_whiskerRight, dagger_lettersEnd]

/-- The sum over all letters splits into the letters in a set and the others. -/
private theorem whiskerRight_eq_lettersGate_add :
    ((∑ l, (b l)† ≫ b l) ▷ 𝟙_ C : tensorPow B 1 ⟶ tensorPow B 1) =
      lettersGate b s + lettersGate b fun l ↦ !s l := by
  have h : ∑ l, (b l)† ≫ b l = lettersEnd b s + lettersEnd b fun l ↦ !s l := by
    rw [lettersEnd, lettersEnd, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    cases s l <;> simp
  rw [h]
  exact MonoidalPreadditive.add_whiskerRight ..

variable {b}

omit [Linear ℂ C] [IsUnitaryFusionCategory C] in
private theorem lettersGate_comp_self (hb : IsUnitCopies b) :
    lettersGate b s ≫ lettersGate b s = lettersGate b s := by
  change lettersEnd b s ▷ 𝟙_ C ≫ lettersEnd b s ▷ 𝟙_ C = lettersEnd b s ▷ 𝟙_ C
  rw [← comp_whiskerRight, lettersEnd_comp_self s hb]

omit [IsUnitaryFusionCategory C] in
open Classical in
private theorem unitWord_comp_lettersGate (hb : IsUnitCopies b) (p : Fin 1 → ι) :
    unitWord b 1 p ≫ lettersGate b s =
      ∑ q, (if p = q ∧ s (p 0) then (1 : ℂ) else 0) • unitWord b 1 q := by
  have h1 : unitWord b 1 p ≫ lettersGate b s = (b (p 0) ≫ lettersEnd b s) ≫ (ρ_ B).inv := by
    rw [unitWord_one]
    change (b (p 0) ≫ (ρ_ B).inv) ≫ lettersEnd b s ▷ 𝟙_ C = _
    rw [Category.assoc, Category.assoc, rightUnitor_inv_naturality]
  rw [h1, comp_lettersEnd s hb, Finset.sum_eq_single p]
  · by_cases h : s (p 0)
    · rw [ite_eq_left h, ite_eq_left ⟨rfl, h⟩, one_smul, unitWord_one]
    · rw [ite_eq_right h, ite_eq_right fun h' ↦ h h'.2, zero_smul, Limits.zero_comp]
      rfl
  · intro q _ hq
    rw [ite_eq_right fun h' ↦ hq h'.1.symm, zero_smul]
  · simp

end Letters

section Arcs

variable (z : Center C) (a' B B' : C) [ExactPairing z.1 a'] [ExactPairing B B'] {ι : Type*}
  [Fintype ι] (b : ι → (𝟙_ C ⟶ B)) {k l N : ℕ}

/-- The projection onto the states with a letter from the set `s` on the block `j`. -/
private noncomputable def lettersAt (h₁ : 1 + l = N) (s : ι → Bool) (j : ℤ) :
    RingSpace z a' B N →L[ℂ] RingSpace z a' B N :=
  ringOp a' (arcOp z B B' h₁ j (lettersGate b s))

private theorem isStarProjection_lettersAt (hz : z.2.IsUnitary) [IsStandard z.1 a']
    [IsStandard B B'] {b : ι → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h₁ : 1 + l = N) (s : ι → Bool)
    (j : ℤ) : IsStarProjection (lettersAt z a' B B' b h₁ s j) :=
  ⟨(congrArg (ringOp a') (arcOp_comp z B B' h₁ j _ _)).symm.trans
      (congrArg (fun T ↦ ringOp a' (arcOp z B B' h₁ j T)) (lettersGate_comp_self s hb)),
    isSelfAdjoint_ringOp_arcOp z hz a' B B' h₁ j (dagger_lettersGate b s)⟩

/-- The operator of the unused projection. -/
private theorem ringOp_arcOp_unused (h₁ : 1 + l = N) (s : ι → Bool) (j : ℤ) :
    ringOp a' (arcOp z B B' h₁ j (𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C)) =
      1 - lettersAt z a' B B' b h₁ s j - lettersAt z a' B B' b h₁ (fun l ↦ !s l) j := by
  have key (S T : tensorPow B 1 ⟶ tensorPow B 1) :
      ringOp (z := z) a' (arcOp z B B' h₁ j (𝟙 _ - (S + T))) =
        1 - ringOp a' (arcOp z B B' h₁ j S) - ringOp a' (arcOp z B B' h₁ j T) := by
    rw [arcOp_sub, arcOp_add, arcOp_id, ringOp_sub, ringOp_add, ringOp_id, sub_sub]
  exact (congrArg (fun T ↦ ringOp a' (arcOp z B B' h₁ j (𝟙 _ - T)))
    (whiskerRight_eq_lettersGate_add b s)).trans (key _ _)

variable {b}

open Classical in
/-- The projections onto letters act on words by reading the letter. -/
private theorem lettersAt_comp_unitWord (hz : z.2.IsUnitary) [IsStandard B B'] [NeZero N]
    (hb : IsUnitCopies b) (h₁ : 1 + l = N) (s : ι → Bool) (j : ℕ) (f : z.1 ⟶ 𝟙_ C)
    (u : ZMod N → ι) :
    lettersAt z a' B B' b h₁ s j (f ≫ unitWord b N (u ∘ ZMod.finEquiv N)) =
      if s (u j) then f ≫ unitWord b N (u ∘ ZMod.finEquiv N) else 0 := by
  refine (arcOp_comp_unitWord_eq_sum z hz B B' b h₁ _ _ (unitWord_comp_lettersGate s hb) j f _).trans ?_
  have hj (v : ZMod N → ι) : ((v ∘ ZMod.finEquiv N) ∘ finWindow h₁ (j : ℤ)) 0 = v j := by
    refine congrArg v ((finEquiv_finWindow h₁ (j : ℤ) 0).trans ?_)
    simp
  rw [Finset.sum_eq_single (u ∘ ZMod.finEquiv N)]
  · simp only [implies_true, ite_true, true_and, hj]
    split_ifs
    · exact one_smul ℂ _
    · exact zero_smul ℂ _
  · intro w _ hw
    refine (congrArg (· • (f ≫ unitWord b N w)) ?_).trans (zero_smul ℂ _)
    split_ifs with h h'
    · refine absurd (funext fun i ↦ ?_) hw
      by_cases hi : i ∈ Set.range (finWindow h₁ (j : ℤ))
      · obtain ⟨a, rfl⟩ := hi
        exact (congrFun h'.1 a).symm
      · exact (h i hi).symm
    · rfl
    · rfl
  · simp

/-- An arc operator acts on words by the placed matrix. -/
private theorem ringOp_arcOp_comp_unitWord {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S]
    [DecidableEq S] {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hz : z.2.IsUnitary) [IsStandard B B']
    [NeZero N] (hb : IsUnitCopies b) (h : k + l = N)
    (t : Matrix (Fin k → ChainLetter X S) (Fin k → ChainLetter X S) ℂ) (j : ℕ)
    (f : z.1 ⟶ 𝟙_ C) (u : ZMod N → ChainLetter X S) :
    ringOp a' (arcOp z B B' h j (wordGate b k t)) (f ≫ unitWord b N (u ∘ ZMod.finEquiv N)) =
      ∑ w, ⟪(EuclideanSpace.single w 1 : ChainWords N X S),
        chainAt k t (j : ZMod N) (EuclideanSpace.single u 1)⟫_ℂ •
          (f ≫ unitWord b N (w ∘ ZMod.finEquiv N)) := by
  classical
  refine (arcOp_comp_unitWord_eq_sum z hz B B' b h _ _ (unitWord_comp_wordGate hb k t) j f _).trans
    ?_
  refine (Fintype.sum_equiv ((ZMod.finEquiv N).toEquiv.arrowCongr (Equiv.refl _)).symm _ _
    fun w ↦ ?_).symm
  have hw (v : ZMod N → ChainLetter X S) : (v ∘ ZMod.finEquiv N) ∘ finWindow h (j : ℤ) =
      fun a ↦ v ((j : ZMod N) + (a.val : ZMod N)) := by
    funext a
    refine congrArg v ((finEquiv_finWindow h (j : ℤ) a).trans ?_)
    rw [Int.cast_natCast]
  have hc : (∀ i, (∀ a : Fin k, i ≠ (j : ZMod N) + (a.val : ZMod N)) → w i = u i) ↔
      ∀ i ∉ Set.range (finWindow h (j : ℤ)), (u ∘ ZMod.finEquiv N) i =
        (w ∘ ZMod.finEquiv N) i := by
    rw [(ZMod.finEquiv N).surjective.forall]
    refine forall_congr' fun i ↦ ?_
    have hi : (∀ a : Fin k, ZMod.finEquiv N i ≠ (j : ZMod N) + (a.val : ZMod N)) ↔
        i ∉ Set.range (finWindow h (j : ℤ)) := by
      rw [Set.mem_range, not_exists]
      refine forall_congr' fun a ↦ not_congr ?_
      rw [← (ZMod.finEquiv N).injective.eq_iff (a := finWindow h (j : ℤ) a), finEquiv_finWindow,
        Int.cast_natCast, eq_comm]
    rw [hi]
    exact imp_congr_right fun _ ↦ eq_comm
  refine congrArg (· • (f ≫ unitWord b N (w ∘ ZMod.finEquiv N)))
    ((inner_chainAt k t _ w u).trans ?_)
  split_ifs with h₁ h₂ h₂
  · exact congrArg₂ t (hw u).symm (hw w).symm
  · exact absurd (hc.1 h₁) h₂
  · exact absurd (hc.2 h₂) h₁
  · rfl

end Arcs

/-! ### One summand -/

section Terms

variable (z : Center C) (a' B B' : C) [ExactPairing z.1 a'] [ExactPairing B B']
  {R N l₁ l₂ : ℕ} (h₁ : 1 + l₁ = N) (h₂ : 2 + l₂ = N) {X S : Type*} [Fintype X] [DecidableEq X]
  [Fintype S] [DecidableEq S] (b : ChainLetter X S → (𝟙_ C ⟶ B)) (P Q : S → Matrix X X ℂ) (c : ℝ)
  (i : ℕ) (j : ℤ)

/-- The part of a summand of the static Hamiltonian without the penalty. -/
private noncomputable def restAt (R : ℕ) : RingSpace z a' B N →L[ℂ] RingSpace z a' B N :=
  (R : ℂ) ^ 32 • ringOp a' (arcOp z B B' h₁ j
      (wordGate b 1 (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i))) - (c : ℂ) • 1 +
    (R : ℂ) ^ 32 • ringOp a' (arcOp z B B' h₂ j
      (wordGate b 2 (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)))

omit [DecidableEq X] in
/-- A summand is the penalty on the states without an allowed letter plus the rest. -/
private theorem ringOp_arcOp_staticTerms :
    ringOp a' (arcOp z B B' h₁ j (staticSiteTerm R b P Q c i)) +
        ringOp a' (arcOp z B B' h₂ j (staticBondTerm R b P Q i)) =
      (R : ℂ) ^ 36 • (1 - lettersAt z a' B B' b h₁ (ChainLetter.allowed i) j) +
        restAt z a' B B' h₁ h₂ b P Q c i j R := by
  have h1 : arcOp z B B' h₁ j (staticSiteTerm R b P Q c i) =
      (R : ℂ) ^ 36 • (LinearMap.id - arcOp z B B' h₁ j
        (lettersGate b (ChainLetter.allowed i))) +
      (R : ℂ) ^ 32 • arcOp z B B' h₁ j (wordGate b 1 (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)) -
        (c : ℂ) • LinearMap.id := by
    rw [← arcOp_id z B B' h₁ j, ← arcOp_sub, ← arcOp_smul, ← arcOp_smul, ← arcOp_smul, ← arcOp_add,
      ← arcOp_sub]
    rfl
  rw [h1, staticBondTerm, arcOp_smul, restAt]
  simp only [ringOp_add, ringOp_sub, ringOp_smul, ringOp_id]
  rw [← add_assoc, ← add_sub_assoc]
  rfl

variable [IsStandard z.1 a'] [IsStandard B B'] {b} {P Q} {κ : ℝ}

private theorem norm_restAt_le (hz : z.2.IsUnitary) (hb : IsUnitCopies b)
    (hκ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ) :
    ‖restAt z a' B B' h₁ h₂ b P Q c i j R‖ ≤ 2 * κ * (R : ℝ) ^ 32 + |c| := by
  have h3 : ‖(c : ℂ) • (1 : RingSpace z a' B N →L[ℂ] RingSpace z a' B N)‖ ≤ |c| := by
    rw [norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_of_le_one_right (abs_nonneg c) ContinuousLinearMap.norm_id_le
  have hR (T : RingSpace z a' B N →L[ℂ] RingSpace z a' B N) (hT : ‖T‖ ≤ κ) :
      ‖(R : ℂ) ^ 32 • T‖ ≤ (R : ℝ) ^ 32 * κ := by
    rw [norm_smul, norm_pow, Complex.norm_natCast]
    gcongr
  have h1 := hR _ ((norm_ringOp_arcOp_wordLift_le z hz a' B B' hb h₁ _ j).trans hκ.1)
  have h2 := hR _ ((norm_ringOp_arcOp_wordLift_le z hz a' B B' hb h₂ _ j).trans hκ.2)
  refine (norm_add_le_of_le ((norm_sub_le _ _).trans (add_le_add h1 h3)) h2).trans_eq ?_
  ring

/-- One summand of the static Hamiltonian is self-adjoint, and its norm is at most
`R ^ 36 + 2 κ R ^ 32 + |c|`, where `κ` bounds the matrices of the chain.
`module: static-ring-code.terms` -/
theorem staticTerm_spec {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {R N l₁ l₂ : ℕ}
    (h₁ : 1 + l₁ = N) (h₂ : 2 + l₂ = N) {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S]
    [DecidableEq S] {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b)
    {P Q : S → Matrix X X ℂ} (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) (c : ℝ) {κ : ℝ}
    {i : ℕ} (hκ : ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ) (j : ℤ) :
    let x : RingSpace z a' B N →L[ℂ] RingSpace z a' B N :=
      ringOp a' (arcOp z B B' h₁ j (staticSiteTerm R b P Q c i)) +
        ringOp a' (arcOp z B B' h₂ j (staticBondTerm R b P Q i))
    IsSelfAdjoint x ∧ ‖x‖ ≤ (R : ℝ) ^ 36 + 2 * κ * (R : ℝ) ^ 32 + |c| := by
  intro x
  have hx : x = _ := ringOp_arcOp_staticTerms z a' B B' h₁ h₂ b P Q c i j
  have hp := (isStarProjection_lettersAt z a' B B' hz hb h₁ (ChainLetter.allowed i) j).one_sub
  have hR (k : ℕ) : IsSelfAdjoint ((R : ℂ) ^ k) := (IsSelfAdjoint.natCast R).pow k
  have hc : IsSelfAdjoint (c : ℂ) := Complex.conj_ofReal c
  rw [hx]
  refine ⟨.add ((hR 36).smul hp.isSelfAdjoint) (.add (.sub ((hR 32).smul ?_) (hc.smul (.one _)))
    ((hR 32).smul ?_)), ?_⟩
  · exact isSelfAdjoint_ringOp_arcOp_wordGate z hz a' B B' b h₁ j (isHermitian_chainSite hPQ R _ i)
  · exact isSelfAdjoint_ringOp_arcOp_wordGate z hz a' B B' b h₂ j (isHermitian_chainBond hPQ R _ i)
  · rw [add_assoc]
    refine norm_add_le_of_le ?_ (norm_restAt_le z a' B B' h₁ h₂ c i j hz hb hκ)
    rw [norm_smul, norm_pow, Complex.norm_natCast]
    exact mul_le_of_le_one_right (by positivity) (IsStarProjection.norm_le _ hp)

end Terms

/-! ### The action on words -/

/-- On a word of letters of the chain the static Hamiltonian acts by the matrix of the chain
Hamiltonian minus the constant `n * R * c`, at every puncture.
`module: static-ring-code.code` -/
theorem staticHamiltonian_comp_unitWord {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [ExactPairing B B'] [IsStandard B B'] {n R : ℕ}
    [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (P Q : S → Matrix X X ℂ) (c : ℝ) (f : z.1 ⟶ 𝟙_ C) (u : ZMod (n * R) → ChainLetter X S) :
    staticHamiltonian z a' B B' h b P Q c (f ≫ unitWord b (n * R) (u ∘ ZMod.finEquiv (n * R))) =
      ∑ w, ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
        (chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1)
          (EuclideanSpace.single u 1)⟫_ℂ •
        (f ≫ unitWord b (n * R) (w ∘ ZMod.finEquiv (n * R))) := by
  let e (w : ZMod (n * R) → ChainLetter X S) : RingSpace z a' B (n * R) :=
    f ≫ unitWord b (n * R) (w ∘ ZMod.finEquiv (n * R))
  let g (k : ℕ) (t : Matrix (Fin k → ChainLetter X S) (Fin k → ChainLetter X S) ℂ) (j : ℕ)
      (w : ZMod (n * R) → ChainLetter X S) : ℂ :=
    ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
      chainAt k t (j : ZMod (n * R)) (EuclideanSpace.single u 1)⟫_ℂ
  let s (j : ℕ) := chainSite R P Q ((R : ℝ) ^ 16)⁻¹ (j % R)
  let t (j : ℕ) := chainBond R P Q ((R : ℝ) ^ 16)⁻¹ (j % R)
  let q (j : ℕ) : ℂ := if (u (j : ZMod (n * R))).allowed (j % R) then 0 else 1
  have hj (j : Fin (n * R)) :
      (ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
          (staticSiteTerm R b P Q c (j.val % R))) +
        ringOp a' (arcOp z B B' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
          (staticBondTerm R b P Q (j.val % R)))) (e u) =
      ((R : ℂ) ^ 36 * q j - c) • e u +
        ∑ w, ((R : ℂ) ^ 32 * (g 1 (s j) j w + g 2 (t j) j w)) • e w := by
    rw [ringOp_arcOp_staticTerms]
    have h1 : lettersAt z a' B B' b (show 1 + (n * R - 1) = n * R by omega)
        (ChainLetter.allowed (j.val % R)) (j : ℤ) (e u) = (1 - q j) • e u := by
      refine (lettersAt_comp_unitWord z a' B B' hz hb _ _ j f u).trans ?_
      simp only [q]
      split_ifs
      · rw [sub_zero, one_smul]
      · rw [sub_self, zero_smul]
        rfl
    have h2 : ringOp a' (arcOp z B B' (show 1 + (n * R - 1) = n * R by omega) (j : ℤ)
        (wordGate b 1 (s j))) (e u) = ∑ w, g 1 (s j) j w • e w :=
      ringOp_arcOp_comp_unitWord z a' B B' hz hb _ _ j f u
    have h3 : ringOp a' (arcOp z B B' (show 2 + (n * R - 2) = n * R by omega) (j : ℤ)
        (wordGate b 2 (t j))) (e u) = ∑ w, g 2 (t j) j w • e w :=
      ringOp_arcOp_comp_unitWord z a' B B' hz hb _ _ j f u
    rw [restAt]
    simp only [add_apply, sub_apply, smul_apply, one_apply_eq_self]
    rw [h1, h2, h3]
    simp only [mul_add, add_smul, Finset.sum_add_distrib, mul_smul, ← Finset.smul_sum]
    module
  have hH : staticHamiltonian z a' B B' h b P Q c (e u) =
      (∑ j : Fin (n * R), ((R : ℂ) ^ 36 * q j - c)) • e u +
        ∑ w, ((R : ℂ) ^ 32 * ∑ j : Fin (n * R), (g 1 (s j) j w + g 2 (t j) j w)) • e w := by
    refine (sum_apply _ _ (e u)).trans ((Finset.sum_congr rfl fun j _ ↦ hj j).trans ?_)
    rw [Finset.sum_add_distrib, Finset.sum_smul, Finset.sum_comm]
    simp only [Finset.mul_sum, Finset.sum_smul]
  refine hH.trans ?_
  change _ = ∑ w, ⟪(EuclideanSpace.single w 1 : ChainWords (n * R) X S),
    (chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1)
      (EuclideanSpace.single u 1)⟫_ℂ • e w
  simp only [inner_chainHamiltonian_sub, add_smul, Finset.sum_add_distrib, ite_smul, zero_smul,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  rw [add_comm]
  congr 2
  rw [Finset.sum_sub_distrib]
  simp [q]

/-! ### The states orthogonal to the words -/

/-- Off the words the static Hamiltonian is at least half the penalty, if the other terms are small.
`module: static-ring-code.bound` -/
theorem staticHamiltonian_ge_of_orthogonal {C : Type u} [Category.{v} C] [Preadditive C]
    [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {n R : ℕ}
    {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    (P Q : S → Matrix X X ℂ) (c : ℝ) {κ : ℝ}
    (hκ : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ)
    (hc : (n * R : ℕ) * (2 * κ * (R : ℝ) ^ 32 + |c|) ≤ (R : ℝ) ^ 36 / 2)
    (x : RingSpace z a' B (n * R))
    (hx : ∀ (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * R) → ChainLetter X S),
      inner ℂ (E := RingSpace z a' B (n * R)) (f ≫ unitWord b (n * R) w) x = 0) :
    (R : ℝ) ^ 36 / 2 * ‖x‖ ^ 2 ≤ (⟪x, staticHamiltonian z a' B B' h b P Q c x⟫_ℂ).re := by
  have : NeZero (n * R) := ⟨by omega⟩
  have h₁ : 1 + (n * R - 1) = n * R := by omega
  have h₂ : 2 + (n * R - 2) = n * R := by omega
  let U (j : ℤ) : RingSpace z a' B (n * R) →L[ℂ] RingSpace z a' B (n * R) :=
    ringOp a' (arcOp z B B' h₁ j (𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C))
  obtain ⟨hU, hUc, hK⟩ := unitCode_sector z hz a' B B' hb h₁
  -- the unused projections have a common kernel spanned by the words, and one turn is enough
  have hsum : ‖x‖ ^ 2 ≤ ∑ j : Fin (n * R), (⟪x, U (j : ℤ) x⟫_ℂ).re := by
    have hker : (⨅ j : Fin (n * R), LinearMap.ker (U (j : ℤ) :
        RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))) =
          Submodule.span ℂ {x | ∃ (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * R) → ChainLetter X S),
            x = f ≫ unitWord b (n * R) w} := by
      refine Eq.trans (le_antisymm (le_iInf fun j ↦ ?_) (le_iInf fun j ↦ iInf_le _ (j : ℤ))) hK
      have hj : U j = U (((⟨(j : ZMod (n * R)).val, ZMod.val_lt _⟩ : Fin (n * R)) : ℕ) : ℤ) :=
        congrArg (ringOp a') (arcOp_eq_of_intCast_eq z hz a' B B' h₁ (by simp) _)
      change _ ≤ LinearMap.ker (U j : RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))
      rw [hj]
      exact iInf_le (fun j : Fin (n * R) ↦ LinearMap.ker (U (j : ℤ) :
        RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))) _
    refine (le_re_inner_sum_of_commute (fun j : Fin (n * R) ↦ U (j : ℤ)) (fun j ↦ hU j)
      (fun i j ↦ hUc i j) x ?_).trans_eq ?_
    · rw [hker]
      refine (Submodule.mem_orthogonal _ _).2 fun y hy ↦ ?_
      induction hy using Submodule.span_induction with
      | mem y hy =>
        obtain ⟨f, w, rfl⟩ := hy
        exact hx f w
      | zero => exact inner_zero_left _
      | add y y' _ _ h₁ h₂ => rw [inner_add_left, h₁, h₂, add_zero]
      | smul c y _ h₁ => rw [inner_smul_left, h₁, mul_zero]
    · rw [sum_apply, inner_sum, map_sum]
      rfl
  -- every summand is at least the unused projection minus the small terms
  have hterm (j : Fin (n * R)) :
      (R : ℝ) ^ 36 * (⟪x, U (j : ℤ) x⟫_ℂ).re - (2 * κ * (R : ℝ) ^ 32 + |c|) * ‖x‖ ^ 2 ≤
        (⟪x, (ringOp a' (arcOp z B B' h₁ (j : ℤ) (staticSiteTerm R b P Q c (j.val % R))) +
          ringOp a' (arcOp z B B' h₂ (j : ℤ) (staticBondTerm R b P Q (j.val % R)))) x⟫_ℂ).re := by
    let V := lettersAt z a' B B' b h₁ (fun l ↦ !ChainLetter.allowed (j.val % R) l) (j : ℤ)
    let Y := restAt z a' B B' h₁ h₂ b P Q c (j.val % R) (j : ℤ) R
    have hV : 0 ≤ (⟪x, V x⟫_ℂ).re :=
      ((nonneg_iff_isPositive.1 (isStarProjection_lettersAt z a' B B' hz hb h₁ _ _).nonneg)
        ).re_inner_nonneg_right x
    have hY : -((2 * κ * (R : ℝ) ^ 32 + |c|) * ‖x‖ ^ 2) ≤ (⟪x, Y x⟫_ℂ).re := by
      refine neg_le_of_abs_le ((Complex.abs_re_le_norm _).trans ((norm_inner_le_norm _ _).trans ?_))
      have hn := norm_restAt_le z a' B B' h₁ h₂ c (j.val % R) (j : ℤ) hz hb (hκ _)
      calc ‖x‖ * ‖Y x‖ ≤ ‖x‖ * ((2 * κ * (R : ℝ) ^ 32 + |c|) * ‖x‖) := by
            gcongr
            exact Y.le_of_opNorm_le hn x
        _ = _ := by ring
    have he : ringOp a' (arcOp z B B' h₁ (j : ℤ) (staticSiteTerm R b P Q c (j.val % R))) +
        ringOp a' (arcOp z B B' h₂ (j : ℤ) (staticBondTerm R b P Q (j.val % R))) =
          ((R : ℝ) ^ 36 : ℝ) • (U (j : ℤ) + V) + Y := by
      rw [ringOp_arcOp_staticTerms, show U (j : ℤ) = _ from
        ringOp_arcOp_unused z a' B B' b h₁ (ChainLetter.allowed (j.val % R)) (j : ℤ),
        ← Complex.coe_smul, Complex.ofReal_pow, Complex.ofReal_natCast]
      congr 2
      exact (sub_add_cancel _ _).symm
    rw [he]
    simp only [add_apply, smul_apply, inner_add_right, ← Complex.coe_smul, inner_smul_right,
      Complex.add_re, Complex.re_ofReal_mul]
    have hR : 0 ≤ (R : ℝ) ^ 36 * (⟪x, V x⟫_ℂ).re := mul_nonneg (by positivity) hV
    linarith
  have hall : (⟪x, staticHamiltonian z a' B B' h b P Q c x⟫_ℂ).re =
      ∑ j : Fin (n * R), (⟪x, (ringOp a' (arcOp z B B' h₁ (j : ℤ)
        (staticSiteTerm R b P Q c (j.val % R))) + ringOp a' (arcOp z B B' h₂ (j : ℤ)
          (staticBondTerm R b P Q (j.val % R)))) x⟫_ℂ).re := by
    rw [staticHamiltonian, sum_apply, inner_sum, Complex.re_sum]
  rw [hall]
  refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ hterm j)
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← mul_assoc]
  have h1 := mul_le_mul_of_nonneg_left hsum (show 0 ≤ (R : ℝ) ^ 36 by positivity)
  have h2 := mul_le_mul_of_nonneg_right hc (sq_nonneg ‖x‖)
  linarith

/-! ### Positivity -/

/-- The static Hamiltonian is nonnegative at every puncture with a unitary half-braiding if the chain
Hamiltonian minus its constant is and the terms without the penalty are small.
`module: static-ring-code.nonneg` -/
theorem staticHamiltonian_nonneg {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing B B'] [IsStandard B B'] {n R : ℕ}
    [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R)
    {P Q : S → Matrix X X ℂ} (hPQ : ∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) {c κ : ℝ}
    (hκ : ∀ i, ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainSite R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ ∧
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (chainBond R P Q ((R : ℝ) ^ 16)⁻¹ i)‖ ≤ κ)
    (hc : (n * R : ℕ) * (2 * κ * (R : ℝ) ^ 32 + |c|) ≤ (R : ℝ) ^ 36 / 2)
    (hL : 0 ≤ chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1) :
    0 ≤ staticHamiltonian z a' B B' h b P Q c := by
  let H := staticHamiltonian z a' B B' h b P Q c
  let L := chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1
  let e := ZMod.finEquiv (n * R)
  let v (w : Fin (n * R) → ChainLetter X S) : ChainWords (n * R) X S :=
    EuclideanSpace.single (w ∘ e.symm) 1
  have hH : IsSelfAdjoint H := isSelfAdjoint_sum _ fun j _ ↦
    (staticTerm_spec z hz a' B B' _ _ hb hPQ c (hκ _) _).1
  have hword (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * R) → ChainLetter X S) :
      H (f ≫ unitWord b (n * R) w) = ∑ w', ⟪v w', L (v w)⟫_ℂ • (f ≫ unitWord b (n * R) w') := by
    have he (w : Fin (n * R) → ChainLetter X S) : (w ∘ e.symm) ∘ e = w :=
      funext fun i ↦ congrArg w (e.symm_apply_apply i)
    have := staticHamiltonian_comp_unitWord z hz a' B B' hb h P Q c f (w ∘ e.symm)
    rw [he] at this
    refine this.trans (Fintype.sum_equiv (e.toEquiv.arrowCongr (Equiv.refl _)).symm _ _ fun w' ↦ ?_)
    have hw' : (w' ∘ e) ∘ e.symm = w' := funext fun i ↦ congrArg w' (e.apply_symm_apply i)
    change _ = ⟪(EuclideanSpace.single ((w' ∘ e) ∘ e.symm) 1 : ChainWords (n * R) X S), _⟫_ℂ • _
    rw [hw']
    rfl
  have h₁ : 1 + (n * R - 1) = n * R := by omega
  have hK := (unitCode_sector z hz a' B B' hb h₁).2.2
  let y (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * R) → ChainLetter X S) : RingSpace z a' B (n * R) :=
    f ≫ unitWord b (n * R) w
  have hy (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * R) → ChainLetter X S) :
      y f w ∈ Submodule.span ℂ {x : RingSpace z a' B (n * R) | ∃ (f : z.1 ⟶ 𝟙_ C)
        (w : Fin (n * R) → ChainLetter X S), x = f ≫ unitWord b (n * R) w} :=
    Submodule.subset_span ⟨f, w, rfl⟩
  have hinv : ∀ x ∈ (⨅ j : ℤ, LinearMap.ker (ringOp a' (arcOp z B B' h₁ j
      (𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C)) :
        RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))),
      H x ∈ (⨅ j : ℤ, LinearMap.ker (ringOp a' (arcOp z B B' h₁ j
        (𝟙 _ - (∑ l, (b l)† ≫ b l) ▷ 𝟙_ C)) :
          RingSpace z a' B (n * R) →ₗ[ℂ] RingSpace z a' B (n * R))) := by
    rw [hK]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨f, w, rfl⟩ := hx
      rw [hword]
      change (∑ w', ⟪v w', L (v w)⟫_ℂ • y f w' : RingSpace z a' B (n * R)) ∈ _
      exact Submodule.sum_mem _ fun w' _ ↦ Submodule.smul_mem _ _ (hy f w')
    | zero => rw [map_zero]; exact Submodule.zero_mem _
    | add x y _ _ hx hy => rw [map_add]; exact Submodule.add_mem _ hx hy
    | smul c x _ hx => rw [map_smul]; exact Submodule.smul_mem _ c hx
  have key := min_mul_norm_sq_le_re_inner z hz a' B B' hb h₁ H (fun w w' ↦ ⟪v w', L (v w)⟫_ℂ) 0
    ((R : ℝ) ^ 36 / 2) hinv (fun x hx ↦ (Submodule.mem_orthogonal _ _).2 fun y hy ↦ by
      rw [← hH.adjoint_eq, adjoint_inner_right]
      exact (Submodule.mem_orthogonal _ _).1 hx _ (hinv y hy)) hword (fun φ ↦ ?_) fun x hx ↦ ?_
  · refine nonneg_iff_isPositive.2 (isPositive_def'.2 ⟨hH, fun x ↦ ?_⟩)
    have := key x
    rw [min_eq_left (by positivity), zero_mul] at this
    rw [reApplyInnerSelf_apply, ← inner_re_symm]
    exact this
  · rw [zero_mul]
    let ψ : ChainWords (n * R) X S := ∑ w, φ w • v w
    refine ((nonneg_iff_isPositive.1 hL).re_inner_nonneg_right ψ).trans_eq ?_
    change (⟪ψ, L ψ⟫_ℂ).re = _
    simp only [ψ, map_sum, map_smul, sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      Finset.mul_sum]
    refine congrArg Complex.re (Finset.sum_congr rfl fun w _ ↦ Finset.sum_congr rfl fun w' _ ↦ ?_)
    ring
  · refine staticHamiltonian_ge_of_orthogonal z hz a' B B' hb h P Q c hκ hc x fun f w ↦ ?_
    exact (Submodule.mem_orthogonal _ _).1 hx (y f w) (hK.ge (hy f w))

/-! ### The isometry of words at the unit of the centre -/

/-- At the unit of the centre the words of letters are an orthonormal family. The isometry that they
define intertwines the chain Hamiltonian minus its constant with the static Hamiltonian. A state
orthogonal to its range is orthogonal to `f ≫ b_w` for all `f` and `w`.
`module: static-ring-code.words` -/
theorem exists_wordIsometry_chain {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (B B' : C) [ExactPairing B B'] [IsStandard B B']
    [ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)] [IsStandard (𝟙_ (Center C)).1 (𝟙_ C)] {n R : ℕ}
    [NeZero (n * R)] {X S : Type*} [Fintype X] [DecidableEq X] [Fintype S] [DecidableEq S]
    {b : ChainLetter X S → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * R) :
    ∃ W : ChainWords (n * R) X S →ₗᵢ[ℂ] RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R),
      (∀ w, W (EuclideanSpace.single w 1) = unitWord b (n * R) (w ∘ ZMod.finEquiv (n * R))) ∧
      (∀ (P Q : S → Matrix X X ℂ) (c : ℝ),
        staticHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' h b P Q c ∘L W.toContinuousLinearMap =
          W.toContinuousLinearMap ∘L
            (chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1)) ∧
      ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ, ∀ (f : 𝟙_ C ⟶ 𝟙_ C)
        (w : Fin (n * R) → ChainLetter X S),
        inner ℂ (E := RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R))
          (f ≫ unitWord b (n * R) w) x = 0 := by
  have hz : (𝟙_ (Center C)).2.IsUnitary := (isUnitary C).prop_unit
  let e := ZMod.finEquiv (n * R)
  let E := EuclideanSpace.basisFun (ZMod (n * R) → ChainLetter X S) ℂ
  let v (w : ZMod (n * R) → ChainLetter X S) : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R) :=
    unitWord b (n * R) (w ∘ e)
  have hv (w : ZMod (n * R) → ChainLetter X S) : (𝟙 (𝟙_ C) ≫ unitWord b (n * R) (w ∘ e) :
      RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) = v w := Category.id_comp _
  have ho : Orthonormal ℂ v := by
    refine orthonormal_iff_ite.2 fun w w' ↦ ?_
    rw [← hv, ← hv]
    refine (traceForm_comp_unitWord (𝟙_ (Center C)) (𝟙_ C) hb _ (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) _ _).trans ?_
    have h1 : traceForm (X := (𝟙_ (Center C)).1) (𝟙_ C) (𝟙 (𝟙_ C)) (𝟙 (𝟙_ C)) = 1 := by
      let hp : ExactPairing (𝟙_ C) (𝟙_ C) := ‹ExactPairing (𝟙_ (Center C)).1 (𝟙_ C)›
      have hs : @IsStandard C _ _ _ (𝟙_ C) (𝟙_ C) hp := ‹IsStandard (𝟙_ (Center C)).1 (𝟙_ C)›
      exact @traceForm_id_unit C _ _ _ _ _ _ hp hs
    rw [h1]
    exact if_congr (e.surjective.injective_comp_right.eq_iff) rfl rfl
  let T := E.toBasis.constr ℂ v
  have hT (w : ZMod (n * R) → ChainLetter X S) : T (EuclideanSpace.single w 1) = v w := by
    have := E.toBasis.constr_basis ℂ v w
    rwa [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at this
  let W := T.isometryOfOrthonormal (v := E.toBasis) E.orthonormal (by
    rw [show T ∘ E.toBasis = v from funext fun w ↦ E.toBasis.constr_basis ℂ v w]
    exact ho)
  have hW (w : ZMod (n * R) → ChainLetter X S) : W (EuclideanSpace.single w 1) = v w := hT w
  refine ⟨W, hW, fun P Q c ↦ ?_, fun x hx f w ↦ ?_⟩
  · refine ContinuousLinearMap.coe_injective (E.toBasis.ext fun u ↦ ?_)
    rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
    let L := chainHamiltonian n R P Q - (((n * R : ℕ) * c : ℝ) : ℂ) • 1
    change staticHamiltonian (𝟙_ (Center C)) (𝟙_ C) B B' h b P Q c (W (EuclideanSpace.single u 1)) =
      W (L (EuclideanSpace.single u 1))
    rw [hW, ← hv]
    refine (staticHamiltonian_comp_unitWord (𝟙_ (Center C)) hz (𝟙_ C) B B' hb h P Q c (𝟙 (𝟙_ C))
      u).trans ?_
    conv_rhs => rw [← E.sum_repr (L (EuclideanSpace.single u 1)), map_sum]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    rw [map_smul, E.repr_apply_apply, EuclideanSpace.basisFun_apply, hW, ← hv]
    rfl
  · have hf : (f ≫ unitWord b (n * R) w : RingSpace (𝟙_ (Center C)) (𝟙_ C) B (n * R)) =
        W (unitScalar f • EuclideanSpace.single (w ∘ e.symm) 1) := by
      have he : (w ∘ e.symm) ∘ e = w := funext fun i ↦ congrArg w (e.symm_apply_apply i)
      rw [map_smul, hW, ← hv, he]
      conv_lhs => rw [← unitScalar_smul_id f]
      exact Linear.smul_comp ..
    rw [hf]
    exact (Submodule.mem_orthogonal _ _).1 hx _ ⟨_, rfl⟩

-- The hypotheses of the lower bound are consistent: without types of excitations and with one block
-- per group all matrices vanish, and `κ = 0`, `c = 0` satisfy the condition on the size.
example (z : Center C) (hz : z.2.IsUnitary) (a' B B' : C) [ExactPairing z.1 a'] [IsStandard z.1 a']
    [ExactPairing B B'] [IsStandard B B'] {n : ℕ} {X : Type*} [Fintype X] [DecidableEq X]
    {b : ChainLetter X Empty → (𝟙_ C ⟶ B)} (hb : IsUnitCopies b) (h : 2 ≤ n * 1)
    (P Q : Empty → Matrix X X ℂ) (x : RingSpace z a' B (n * 1))
    (hx : ∀ (f : z.1 ⟶ 𝟙_ C) (w : Fin (n * 1) → ChainLetter X Empty),
      inner ℂ (E := RingSpace z a' B (n * 1)) (f ≫ unitWord b (n * 1) w) x = 0) :
    1 / 2 * ‖x‖ ^ 2 ≤ (⟪x, staticHamiltonian z a' B B' h b P Q 0 x⟫_ℂ).re := by
  have h1 (τ : ℝ) (i : ℕ) : chainSite 1 P Q τ i = 0 := by
    ext p q
    simp only [chainSite]
    rcases p 0 with y | _ | ⟨⟨⟩⟩ <;> rcases q 0 with y' | _ | ⟨⟨⟩⟩ <;> simp
  have h2 (τ : ℝ) (i : ℕ) : chainBond 1 P Q τ i = 0 := by
    ext p q
    simp only [chainBond]
    rcases p 0 with y | _ | ⟨⟨⟩⟩ <;> rcases p 1 with y' | _ | ⟨⟨⟩⟩ <;>
      rcases q 0 with w | _ | ⟨⟨⟩⟩ <;> rcases q 1 with w' | _ | ⟨⟨⟩⟩ <;> rfl
  have := staticHamiltonian_ge_of_orthogonal z hz a' B B' hb h P Q 0 (κ := 0)
    (fun i ↦ by simp [h1, h2]) (by simp) x hx
  simpa using this

end CategoryTheory.Center
