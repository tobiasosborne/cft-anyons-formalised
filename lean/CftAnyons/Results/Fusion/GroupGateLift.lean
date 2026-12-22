/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.ArcUnitaryLayers
public import CftAnyons.Defs.BinCircuit
public import CftAnyons.Defs.GroupCode
public import CftAnyons.Defs.UnitSite
public import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Carrier.UnitIsotypicUnitary
public import CftAnyons.Results.Fusion.BlockGate
public import CftAnyons.Results.Fusion.GroupCode

/-!
# Lifts of the gates of a refinement circuit to the ring

Module `group-gate-lift`. A gate on a run of bins acts on spin words by a matrix on the letters of
the run. The same matrix, with the identity on the registers, carries the words of the group copies
on the run to another orthonormal family of copies of the unit. A unitary endomorphism of the run
that extends this map gives a unitary natural family in the subalgebra of the run. It intertwines
the group code map with the gate, whatever the register amplitudes are. Runs through the seam, empty
runs and runs longer than the ring are included.

## Main results

* `CategoryTheory.Center.exists_gateLift`: the lift of one gate.
* `CategoryTheory.Center.exists_layerLift`: the lift of all layers of a circuit.
-/

@[expose] public section

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons
open scoped DaggerCategory InnerProductSpace

namespace CategoryTheory.Center

section Words

/-! ### Words cut along a run -/

variable {m r b : ℕ} [NeZero m] (h : r + b = m) (j : ZMod m) {β : Type*}

/-- The positions of a ring, first those of the run of `r` from `j`, then the others. -/
private def runEquiv : Fin r ⊕ Fin b ≃ ZMod m :=
  finSumFinEquiv.trans ((finCongr h).trans
    (Equiv.trans (finRotate m ^ (j.val : ℤ)) (ZMod.finEquiv m).toEquiv))

/-- The word that reads `u` on the run of `r` positions from `j` and `e` on the others. -/
private def runWord (u : Fin r → β) (e : Fin b → β) : ZMod m → β :=
  Sum.elim u e ∘ (runEquiv h j).symm

private theorem runWord_inl (u : Fin r → β) (e : Fin b → β) (x : Fin r) :
    runWord h j u e (runEquiv h j (.inl x)) = u x := by simp [runWord]

private theorem runWord_inr (u : Fin r → β) (e : Fin b → β) (y : Fin b) :
    runWord h j u e (runEquiv h j (.inr y)) = e y := by simp [runWord]

private theorem runWord_surjective (w : ZMod m → β) : ∃ u e, runWord h j u e = w := by
  refine ⟨w ∘ runEquiv h j ∘ .inl, w ∘ runEquiv h j ∘ .inr, funext fun i ↦ ?_⟩
  obtain ⟨x | y, rfl⟩ := (runEquiv h j).surjective i
  · exact runWord_inl h j _ _ x
  · exact runWord_inr h j _ _ y

private theorem runWord_inj {u u' : Fin r → β} {e e' : Fin b → β} :
    runWord h j u e = runWord h j u' e' ↔ u = u' ∧ e = e' := by
  refine ⟨fun hw ↦ ⟨funext fun x ↦ ?_, funext fun y ↦ ?_⟩, by rintro ⟨rfl, rfl⟩; rfl⟩
  · rw [← runWord_inl h j u e, hw, runWord_inl]
  · rw [← runWord_inr h j u e, hw, runWord_inr]

/-- The word in the coordinates of `Fin m`, as in `exists_blockGate`. -/
private theorem runWord_finEquiv (u : Fin r → β) (e : Fin b → β) (i : Fin m) :
    runWord h j u e (ZMod.finEquiv m i) =
      (Fin.append u e ∘ Fin.cast h.symm ∘ ⇑(finRotate m ^ (-(j.val : ℤ)))) i := by
  obtain ⟨x, hx⟩ : ∃ x, runEquiv h j x = ZMod.finEquiv m i := (runEquiv h j).surjective _
  have hi : i = (finRotate m ^ (j.val : ℤ)) (Fin.cast h (finSumFinEquiv x)) :=
    ((ZMod.finEquiv m).injective hx).symm
  have hc : (finRotate m ^ (-(j.val : ℤ))) i = Fin.cast h (finSumFinEquiv x) := by
    rw [hi, ← Equiv.Perm.mul_apply, ← zpow_add, neg_add_cancel, zpow_zero, Equiv.Perm.one_apply]
  rw [← hx, Function.comp_apply, Function.comp_apply, hc, Fin.cast_cast, Fin.cast_eq_self]
  rcases x with x | y
  · rw [runWord_inl, finSumFinEquiv_apply_left, Fin.append_left]
  · rw [runWord_inr, finSumFinEquiv_apply_right, Fin.append_right]

private theorem finEquiv_finRotate_pow (n : ℕ) (i : Fin m) :
    ZMod.finEquiv m ((finRotate m ^ n) i) = ZMod.finEquiv m i + n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply, finRotate_apply, map_add, ih, map_one]
    push_cast
    ring

/-- The run consists of the positions `j, …, j + r - 1`. -/
private theorem runEquiv_inl (x : Fin r) : runEquiv h j (.inl x) = j + (x.val : ZMod m) := by
  have hv (i : Fin m) : ZMod.finEquiv m i = (i.val : ZMod m) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne m)
    exact (Fin.cast_val_eq_self i).symm
  change ZMod.finEquiv m ((finRotate m ^ (j.val : ℤ)) (Fin.cast h (Fin.castAdd b x))) = _
  rw [zpow_natCast, finEquiv_finRotate_pow, hv, ZMod.natCast_zmod_val, add_comm]
  rfl

/-- A position lies on the run exactly when it is one of its `r` positions. -/
private theorem runEquiv_mem_cyclicArc (x : Fin r ⊕ Fin b) :
    runEquiv h j x ∈ cyclicArc m r j ↔ ∃ y, x = .inl y := by
  rw [mem_cyclicArc]
  constructor
  · rintro ⟨q, hq, e⟩
    exact ⟨⟨q, hq⟩, (runEquiv h j).injective (e.symm.trans (runEquiv_inl h j ⟨q, hq⟩).symm)⟩
  · rintro ⟨y, rfl⟩
    exact ⟨y, y.isLt, (runEquiv_inl h j y).symm⟩

/-- A run longer than the ring is the whole ring. -/
private theorem cyclicArc_min (k : ℕ) : cyclicArc m (min k m) j = cyclicArc m k j := by
  ext i
  rw [mem_cyclicArc, mem_cyclicArc]
  refine ⟨fun ⟨q, hq, e⟩ ↦ ⟨q, hq.trans_le (min_le_left _ _), e⟩, fun ⟨q, hq, e⟩ ↦ ⟨q % m, ?_, ?_⟩⟩
  · exact lt_min ((Nat.mod_le q m).trans_lt hq) (Nat.mod_lt q (NeZero.pos m))
  · rw [ZMod.natCast_mod, e]

/-- An operator supported on a run acts on words by a matrix on the letters of the run. The matrix
of a unitary has orthonormal columns. -/
private theorem exists_run_matrix {d : ℕ} [NeZero d] {O : SpinWords m d →L[ℂ] SpinWords m d}
    (hu : O ∈ unitary (SpinWords m d →L[ℂ] SpinWords m d))
    (hO : IsBinSupportedOn (spinWordBasis m d) (cyclicArc m r j : Set (ZMod m)) O) :
    ∃ F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ,
      (∀ u e, O (spinWordBasis m d (runWord h j u e)) =
        ∑ u', F u' u • spinWordBasis m d (runWord h j u' e)) ∧
      ∀ u₁ u₂, ∑ u', starRingEnd ℂ (F u' u₁) * F u' u₂ = if u₁ = u₂ then 1 else 0 := by
  classical
  obtain ⟨f, hf⟩ := hO
  let e₀ : Fin b → Fin d := 0
  let w (u : Fin r → Fin d) (e : Fin b → Fin d) := spinWordBasis m d (runWord h j u e)
  let F (u' u : Fin r → Fin d) : ℂ := ⟪w u' e₀, O (w u e₀)⟫_ℂ
  have hw (u u' e e') : ⟪w u e, w u' e'⟫_ℂ = if u = u' ∧ e = e' then 1 else 0 :=
    (orthonormal_iff_ite.1 (spinWordBasis m d).orthonormal _ _).trans
      (if_congr (runWord_inj h j) rfl rfl)
  have hoff (u u' : Fin r → Fin d) (e e' : Fin b → Fin d) : (∀ i ∉ (cyclicArc m r j : Set (ZMod m)),
      runWord h j u' e' i = runWord h j u e i) ↔ e' = e := by
    refine ⟨fun hi ↦ funext fun y ↦ ?_, ?_⟩
    · rw [← runWord_inr h j u' e', ← runWord_inr h j u e]
      refine hi _ fun hy ↦ ?_
      obtain ⟨z, hz⟩ := (runEquiv_mem_cyclicArc h j _).1 (Finset.mem_coe.1 hy)
      cases hz
    · rintro rfl i hi
      obtain ⟨x | y, rfl⟩ := (runEquiv h j).surjective i
      · exact absurd (Finset.mem_coe.2 ((runEquiv_mem_cyclicArc h j _).2 ⟨x, rfl⟩)) hi
      · rw [runWord_inr, runWord_inr]
  have hon (u : Fin r → Fin d) (e e' : Fin b → Fin d) :
      (fun i : (cyclicArc m r j : Set (ZMod m)) ↦ runWord h j u e i) =
      fun i : (cyclicArc m r j : Set (ZMod m)) ↦ runWord h j u e' i := by
    funext ⟨i, hi⟩
    obtain ⟨x, rfl⟩ := (runEquiv h j).surjective i
    obtain ⟨y, rfl⟩ := (runEquiv_mem_cyclicArc h j _).1 (Finset.mem_coe.1 hi)
    exact (runWord_inl h j u e y).trans (runWord_inl h j u e' y).symm
  have hF (u u' e e') : ⟪w u' e', O (w u e)⟫_ℂ = if e' = e then F u' u else 0 := by
    have h₀ : F u' u = f (fun i ↦ runWord h j u' e' i) (fun i ↦ runWord h j u e i) := by
      refine (hf _ _).trans ?_
      rw [ite_eq_left ((hoff u u' e₀ e₀).2 rfl), hon u' e₀ e', hon u e₀ e]
    rw [h₀]
    exact (hf _ _).trans (by simp only [hoff])
  have hs (u e) : O (w u e) = ∑ u', F u' u • w u' e := by
    apply (spinWordBasis m d).repr.injective
    ext y
    obtain ⟨u', e', rfl⟩ := runWord_surjective h j y
    rw [(spinWordBasis m d).repr_apply_apply, (spinWordBasis m d).repr_apply_apply]
    refine (hF u u' e e').trans ?_
    change _ = ⟪w u' e', _⟫_ℂ
    simp only [inner_sum, inner_smul_right, hw]
    by_cases he : e' = e <;> simp [he]
  refine ⟨F, hs, fun u₁ u₂ ↦ ?_⟩
  have hi : ⟪O (w u₁ e₀), O (w u₂ e₀)⟫_ℂ = ⟪w u₁ e₀, w u₂ e₀⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_right]
    exact congrArg (fun A : SpinWords m d →L[ℂ] SpinWords m d ↦ ⟪w u₁ e₀, A (w u₂ e₀)⟫_ℂ)
      (Unitary.star_mul_self_of_mem hu)
  rw [hs, hs, hw] at hi
  simpa [sum_inner, inner_sum, inner_smul_left, inner_smul_right, hw, mul_comm] using hi

end Words

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- A matrix with orthonormal rows is realised on orthonormal copies of the unit by a unitary. -/
private theorem exists_unitary_of_matrix {X : C} {κ : Type*} [Fintype κ] [DecidableEq κ]
    {v : κ → (𝟙_ C ⟶ X)} (hv : IsUnitCopies v) (τ : κ → κ → ℂ)
    (hτ : ∀ a a', ∑ k, starRingEnd ℂ (τ a k) * τ a' k = if a = a' then 1 else 0) :
    ∃ U : X ⟶ X, U ≫ U† = 𝟙 _ ∧ U† ≫ U = 𝟙 _ ∧ ∀ a, v a ≫ U = ∑ k, τ a k • v k := by
  have hvv (j k : κ) : v j ≫ (v k)† = if j = k then 𝟙 (𝟙_ C) else 0 := by
    split_ifs with hjk
    · rw [hjk, hv.1]
    · exact hv.2 j k hjk
  have key (a a' : κ) : (∑ k, τ a k • v k) ≫ (∑ k, τ a' k • v k)† =
      (if a' = a then 1 else 0 : ℂ) • 𝟙 (𝟙_ C) := by
    rw [← hτ]
    simp [DaggerCategory.dagger_sum, Preadditive.sum_comp, Preadditive.comp_sum, hvv,
      Finset.sum_smul, smul_smul, mul_comm]
  have hw : IsUnitCopies fun a ↦ ∑ k, τ a k • v k :=
    ⟨fun a ↦ (key a a).trans (by simp), fun a a' ha ↦ (key a a').trans (by simp [Ne.symm ha])⟩
  let σ := Fintype.equivFin κ
  have hσ {f : κ → (𝟙_ C ⟶ X)} (hf : IsUnitCopies f) : IsUnitCopies (f ∘ σ.symm) :=
    ⟨fun b ↦ hf.1 _, fun b c hbc ↦ hf.2 _ _ (σ.symm.injective.ne hbc)⟩
  obtain ⟨U, hU, hUv, -⟩ := exists_isUnitary_comp_unitCopies _ _ (hσ hv) (hσ hw)
  refine ⟨U.hom, ?_, ?_, fun a ↦ by simpa using hUv (σ a)⟩
  · rw [hU.dagger_hom, U.hom_inv_id]
  · rw [hU.dagger_hom, U.inv_hom_id]

/-- The spins of a word of group letters. -/
private abbrev spins {r d : ℕ} {Λ : Type*} (z : Fin r → Fin d × Λ) : Fin r → Fin d :=
  fun x ↦ (z x).1

/-- The registers of a word of group letters. -/
private abbrev registers {r d : ℕ} {Λ : Type*} (z : Fin r → Fin d × Λ) : Fin r → Λ :=
  fun x ↦ (z x).2

/-- The matrix of a gate with the identity on the registers has orthonormal rows. -/
private theorem sum_registerMatrix {r d : ℕ} {Λ : Type*} [Fintype Λ] [DecidableEq Λ]
    {F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ}
    (hF : ∀ u₁ u₂, ∑ u', starRingEnd ℂ (F u' u₁) * F u' u₂ = if u₁ = u₂ then 1 else 0)
    (z z' : Fin r → Fin d × Λ) :
    ∑ k : Fin r → Fin d × Λ,
      starRingEnd ℂ (if registers k = registers z then F (spins k) (spins z) else 0) *
        (if registers k = registers z' then F (spins k) (spins z') else 0) =
      if z = z' then 1 else 0 := by
  have hz : z = z' ↔ registers z = registers z' ∧ spins z = spins z' :=
    ⟨by rintro rfl; exact ⟨rfl, rfl⟩, fun h ↦ funext fun i ↦
      Prod.ext (congrFun h.2 i) (congrFun h.1 i)⟩
  rw [← (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ ↦ Fin d) (fun _ ↦ Λ)).symm.sum_comp,
    Fintype.sum_prod_type, Finset.sum_comm]
  change ∑ l : Fin r → Λ, ∑ u : Fin r → Fin d,
    starRingEnd ℂ (if l = registers z then F u (spins z) else 0) *
      (if l = registers z' then F u (spins z') else 0) = _
  rw [Finset.sum_eq_single (registers z) (fun l _ hl ↦ by simp [hl]) (by simp)]
  by_cases hs : registers z = registers z'
  · simp only [hs, ite_true, hF, hz, true_and]
  · simp [hs, hz]

/-- The regrouped word of the group copies for a spin word and a register configuration. -/
private noncomputable def groupVec {Y : C} {m s d : ℕ} [NeZero m] {Λ : Type*}
    (g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y s)) (y : ZMod m → Fin d) (l : ZMod m → Λ) :
    NeutralRing C Y (m * s) :=
  (unitWord g m (fun i ↦ (y (ZMod.finEquiv m i), l (ZMod.finEquiv m i))) ≫
    (blockPowerIso Y s m).hom : 𝟙_ C ⟶ tensorPow Y (m * s))

/-- A unitary matrix on the spins of a run of `r` groups gives a unitary natural family in the
subalgebra of the run that acts by the matrix on the spins and fixes the registers. -/
private theorem exists_matrixLift (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    {m s d r b : ℕ} [NeZero m] [NeZero (m * s)] (h : r + b = m) (j : ZMod m) {Λ : Type*} [Finite Λ]
    {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y s)} (hg : IsUnitCopies g)
    (F : (Fin r → Fin d) → (Fin r → Fin d) → ℂ)
    (hF : ∀ u₁ u₂, ∑ u', starRingEnd ℂ (F u' u₁) * F u' u₂ = if u₁ = u₂ then 1 else 0)
    (h' : r * s + b * s = m * s) :
    ∃ W ∈ arcSubalgebra Y Y' h' (((j.val : ℤ) * s : ℤ) : ZMod (m * s)),
      W ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
      ∀ (u : Fin r → Fin d) (e : Fin b → Fin d) (l : ZMod m → Λ),
        neutralProjection Y (m * s) W (groupVec g (runWord h j u e) l) =
          ∑ u', F u' u • groupVec g (runWord h j u' e) l := by
  classical
  have := Fintype.ofFinite Λ
  let τ (z z' : Fin r → Fin d × Λ) : ℂ :=
    if registers z' = registers z then F (spins z') (spins z) else 0
  obtain ⟨B, hB₁, hB₂, hB⟩ := exists_unitary_of_matrix (hg.unitWord r) τ (sum_registerMatrix hF)
  obtain ⟨W, hW, hWu, hWa⟩ := exists_blockGate Y Y' h rfl h' j.val g B τ hB
  refine ⟨W, hW, hWu hB₁ hB₂, fun u e l ↦ ?_⟩
  obtain ⟨p, q, rfl⟩ := runWord_surjective h j l
  have hv (u : Fin r → Fin d) (p : Fin r → Λ) :
      (unitWord g m (Fin.append (fun x ↦ (u x, p x)) (fun y ↦ (e y, q y)) ∘ Fin.cast h.symm ∘
        ⇑(finRotate m ^ (-(j.val : ℤ)))) ≫ (blockPowerIso Y s m).hom) ≫ eqToHom rfl =
      groupVec g (runWord h j u e) (runWord h j p q) := by
    refine (Category.comp_id _).trans (congrArg (fun w ↦ unitWord g m w ≫ _) (funext fun i ↦ ?_))
    rw [runWord_finEquiv, runWord_finEquiv]
    simp only [Function.comp_apply]
    generalize Fin.cast h.symm _ = x
    refine Fin.addCases (fun x ↦ ?_) (fun x ↦ ?_) x <;>
      simp only [Fin.append_left, Fin.append_right]
  refine (congrArg (neutralProjection Y (m * s) W) (hv u p).symm).trans ((hWa _ _).trans ?_)
  have hk (k : Fin r → Fin d × Λ) : τ (fun x ↦ (u x, p x)) k •
      ((unitWord g m (Fin.append k (fun y ↦ (e y, q y)) ∘ Fin.cast h.symm ∘
        ⇑(finRotate m ^ (-(j.val : ℤ)))) ≫ (blockPowerIso Y s m).hom) ≫ eqToHom rfl) =
      ((if registers k = p then F (spins k) u else 0) •
        groupVec g (runWord h j (spins k) e) (runWord h j (registers k) q) :
          NeutralRing C Y (m * s)) :=
    congrArg (τ (fun x ↦ (u x, p x)) k • ·) (hv (spins k) (registers k))
  refine (Finset.sum_congr rfl fun k _ ↦ hk k).trans ?_
  let G (k : (Fin r → Fin d) × (Fin r → Λ)) : NeutralRing C Y (m * s) :=
    (if k.2 = p then F k.1 u else 0) • groupVec g (runWord h j k.1 e) (runWord h j k.2 q)
  change ∑ k, G (Equiv.arrowProdEquivProdArrow (Fin r) (fun _ ↦ Fin d) (fun _ ↦ Λ) k) = _
  rw [Equiv.sum_comp _ G, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u' _ ↦ ?_
  rw [Finset.sum_eq_single p (fun l _ hl ↦ by simp [G, hl]) (by simp)]
  simp [G]

/-- An intertwining relation on one vector, from expansions with common coefficients. -/
private theorem apply_eq_of_expansions {H K κ L : Type*} [Fintype κ] [Fintype L]
    [NormedAddCommGroup H] [NormedSpace ℂ H] [NormedAddCommGroup K] [NormedSpace ℂ K]
    (P : K →L[ℂ] K) (V : H →L[ℂ] K) {x : H} {z : κ → H} {c : κ → ℂ} {χ : L → ℂ} {p : L → K}
    {q : κ → L → K} (hx : V x = ∑ l, χ l • p l) (hz : ∀ k, V (z k) = ∑ l, χ l • q k l)
    (hP : ∀ l, P (p l) = ∑ k, c k • q k l) : P (V x) = V (∑ k, c k • z k) := by
  simp only [hx, map_sum, map_smul, hP, hz, Finset.smul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ smul_comm _ _ _

/-- The lift of one gate: the identity on all registers, also through the seam and for gates longer
than the ring. `module: group-gate-lift.gate` -/
theorem exists_gateLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m s d : ℕ} [NeZero m] [NeZero (m * s)]
    {Λ : Type*} [Fintype Λ] {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y s)} (hg : IsUnitCopies g)
    {width : ℕ} (G : BinGate (spinWordBasis m d) width) :
    ∃ W : naturalFamilyAlgebra C Y (m * s), W ∈ unitary (naturalFamilyAlgebra C Y (m * s)) ∧
      (∃ h : s * min G.size m + (m * s - s * min G.size m) = m * s,
        W ∈ arcSubalgebra Y Y' h ((s * G.start.val : ℕ) : ZMod (m * s))) ∧
      ∀ χ : (ZMod m → Λ) → ℂ,
        neutralProjection Y (m * s) W ∘L groupCode g χ = groupCode g χ ∘L G.op := by
  have hr : s * min G.size m + (m * s - s * min G.size m) = m * s :=
    Nat.add_sub_cancel' ((Nat.mul_le_mul_left s (min_le_right _ _)).trans_eq (mul_comm s m))
  obtain rfl | hd := d.eq_zero_or_pos
  · exact ⟨1, one_mem _, ⟨hr, one_mem _⟩, fun χ ↦
      wordBasis_ext (b := spinWordBasis m 0) fun w ↦ (w 0).elim0⟩
  have : NeZero d := ⟨hd.ne'⟩
  obtain ⟨b, hb⟩ : ∃ b, min G.size m + b = m := ⟨m - min G.size m, by lia⟩
  have h' : min G.size m * s + b * s = m * s := by rw [← add_mul, hb]
  obtain ⟨F, hG, hF⟩ := exists_run_matrix hb G.start G.op_mem_unitary
    (by rw [cyclicArc_min]; exact G.isBinSupportedOn)
  obtain ⟨W, hW, hWu, hWa⟩ := exists_matrixLift Y Y' hb G.start hg F hF h'
  refine ⟨W, hWu, ⟨hr, ?_⟩, fun χ ↦ wordBasis_ext (b := spinWordBasis m d) fun y ↦ ?_⟩
  · have key {k l k' l' : ℕ} (hk : k = k') (hl : l = l') (e : k + l = m * s) (e' : k' + l' = m * s)
        {i i' : ZMod (m * s)} (hi : i = i') (hW : W ∈ arcSubalgebra Y Y' e i) :
        W ∈ arcSubalgebra Y Y' e' i' := by
      subst hk hl hi
      exact hW
    refine key (mul_comm _ _) ?_ h' hr (by push_cast; ring) hW
    rw [mul_comm s]
    lia
  · obtain ⟨u, e, rfl⟩ := runWord_surjective hb G.start y
    have ha (y : ZMod m → Fin d) :
        groupCode g χ (spinWordBasis m d y) = ∑ l, χ l • groupVec g y l := groupCode_apply g χ y
    exact (apply_eq_of_expansions _ _ (ha _) (fun u' ↦ ha _) (hWa u e)).trans
      (congrArg (groupCode g χ) (hG u e).symm)

/-- Intertwining relations multiply. -/
private theorem mul_comp_eq_comp_mul {H K : Type*} [NormedAddCommGroup H] [NormedSpace ℂ H]
    [NormedAddCommGroup K] [NormedSpace ℂ K] {V : H →L[ℂ] K} {P Q : K →L[ℂ] K} {A B : H →L[ℂ] H}
    (hA : P ∘L V = V ∘L A) (hB : Q ∘L V = V ∘L B) : (P * Q) ∘L V = V ∘L (A * B) :=
  ContinuousLinearMap.ext fun x ↦
    (congrArg P (DFunLike.congr_fun hB x)).trans (DFunLike.congr_fun hA (B x))

/-- The lift of all layers. `module: group-gate-lift.layers` -/
theorem exists_layerLift {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] [IsUnitaryFusionCategory C]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] {m s d : ℕ} [NeZero m] [NeZero (m * s)]
    {Λ : Type*} [Fintype Λ] {g : Fin d × Λ → (𝟙_ C ⟶ tensorPow Y s)} (hg : IsUnitCopies g)
    {depth width : ℕ} (Ls : List (List (BinGate (spinWordBasis m d) width)))
    (hdepth : Ls.length ≤ depth)
    (hdisj : ∀ L ∈ Ls, L.Pairwise fun G G' ↦
      Disjoint (cyclicArc m G.size G.start) (cyclicArc m G'.size G'.start)) :
    ∃ layers : List (List (ZMod m × ℕ × naturalFamilyAlgebra C Y (m * s))),
      ArcUnitaryLayers Y Y' m s depth width layers ∧
      ∀ χ : (ZMod m → Λ) → ℂ,
        neutralProjection Y (m * s)
            (layers.map (fun E ↦ (E.map (fun g ↦ g.2.2)).prod)).reverse.prod ∘L groupCode g χ =
          groupCode g χ ∘L (Ls.map fun L ↦ (L.map BinGate.op).prod).reverse.prod := by
  choose W hWu hWa hW using fun G : BinGate (spinWordBasis m d) width ↦ exists_gateLift Y Y' hg G
  let lift (G : BinGate (spinWordBasis m d) width) :
      ZMod m × ℕ × naturalFamilyAlgebra C Y (m * s) := (G.start, min G.size m, W G)
  refine ⟨Ls.map (List.map lift), ⟨by simpa using hdepth, ?_, ?_⟩, fun χ ↦ ?_⟩
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    intro L hL
    refine List.pairwise_map.2 ((hdisj L hL).imp fun {G G'} hd ↦ ?_)
    simpa only [lift, cyclicArc_min] using hd
  · simp only [List.mem_map, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂]
    exact fun L _ G _ ↦ ⟨(min_le_left _ _).trans G.size_le, hWu G, hWa G⟩
  · -- The lifts of a product of lifted operators multiply in the same order.
    have hL (L : List (BinGate (spinWordBasis m d) width)) :
        neutralProjection Y (m * s) ((L.map lift).map (fun g ↦ g.2.2)).prod ∘L groupCode g χ =
          groupCode g χ ∘L (L.map BinGate.op).prod := by
      induction L with
      | nil => simp only [List.map_nil, List.prod_nil, map_one]; rfl
      | cons G L ih =>
        simp only [List.map_cons, List.prod_cons, map_mul]
        exact mul_comp_eq_comp_mul (hW G χ) ih
    induction Ls with
    | nil => simp only [List.map_nil, List.reverse_nil, List.prod_nil, map_one]; rfl
    | cons L Ls ih =>
      have ih := ih (by simp at hdepth; lia) fun L' hL' ↦ hdisj L' (List.mem_cons_of_mem _ hL')
      simp only [List.map_cons, List.reverse_cons, List.prod_append, List.prod_singleton, map_mul]
      exact mul_comp_eq_comp_mul ih (hL L)

end CategoryTheory.Center
