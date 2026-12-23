/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Carrier.SectorClockChart.Pieces
public import CftAnyons.Results.Carrier.SectorWordCoordinates

/-!
# States of a sector in words that are read from the mark

Module `sector-clock-chart`, the states. A family of words with one object `O`, read from the mark,
labels the states of a sector: they are the turned words, with a coefficient from the puncture to
`O` and free data. So the sector is the space of these coefficients tensor the span of the data.
-/

@[expose] public section

universe v u

namespace CategoryTheory

open MonoidalCategory ExactPairing CftAnyons CftAnyons.UnitChart
open scoped DaggerCategory TensorProduct

section Letters

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {X : C}

/-- The unit letter in the cell of the mark is not used. -/
private theorem markWord_congr {b : C} (c : b ⟶ X) {ι κ : Type*} (v : ι → (𝟙_ C ⟶ X))
    (v' : κ → (𝟙_ C ⟶ X)) {M : ℕ} (j : Fin M) (w : Fin M → ι) (w' : Fin M → κ)
    (h : ∀ i, i ≠ j → v (w i) = v' (w' i)) : markWord c v M j w = markWord c v' M j w' := by
  have unit (M : ℕ) (w : Fin M → ι) (w' : Fin M → κ) (h : ∀ i, v (w i) = v' (w' i)) :
      unitWord v M w = unitWord v' M w' := by
    induction M with
    | zero => rfl
    | succ M ih =>
      rw [unitWord_succ, unitWord_succ, h 0,
        ih (Fin.tail w) (Fin.tail w') fun i ↦ h i.succ]
  induction M with
  | zero => exact j.elim0
  | succ M ih =>
    cases j using Fin.cases with
    | zero => rw [markWord_zero, markWord_zero, unit _ (Fin.tail w) (Fin.tail w')
        fun i ↦ h i.succ i.succ_ne_zero]
    | succ j =>
      rw [markWord_succ, markWord_succ, h 0 j.succ_ne_zero.symm,
        ih j (Fin.tail w) (Fin.tail w') fun i hi ↦ h i.succ fun e ↦ hi (Fin.succ_injective _ e)]

omit [MonoidalCategory C] in
private theorem eqToHom_comp_of_sigma_eq {A B : C} {f : A ⟶ X} {g : B ⟶ X}
    (h : (⟨A, f⟩ : Σ D, D ⟶ X) = ⟨B, g⟩) (e : B = A) : eqToHom e ≫ f = g := by
  cases h
  exact Category.id_comp _

variable [Preadditive C] [DaggerCategory C] [DaggerMonoidal C]

/-- A word whose letters are the letter `c` in the cell `0` and unit letters in the others is, up to
a unitary, the word with one charged letter. Letters are compared together with their objects. -/
theorem exists_objectWord_eq_markWord_of_sigma {N : ℕ} [NeZero N] {A : Fin N → C}
    (v : ∀ i, A i ⟶ X) {b : C} (c : b ⟶ X) (u : Fin N → (𝟙_ C ⟶ X))
    (h₀ : (⟨A 0, v 0⟩ : Σ D, D ⟶ X) = ⟨b, c⟩)
    (hu : ∀ i, i ≠ 0 → (⟨A i, v i⟩ : Σ D, D ⟶ X) = ⟨𝟙_ C, u i⟩) :
    ∃ E : wordObj N A ≅ b, E.IsUnitary ∧ objectWord N v = E.hom ≫ markWord c id N 0 u := by
  obtain rfl : A 0 = b := congrArg Sigma.fst h₀
  obtain rfl : v 0 = c := eq_of_heq (Sigma.mk.inj h₀).2
  obtain ⟨E, hE, hEv⟩ := exists_objectWord_eq_markWord A 0 fun i hi ↦ congrArg Sigma.fst (hu i hi)
  refine ⟨E, hE, (hEv v).trans (congrArg (E.hom ≫ ·) (markWord_congr _ _ _ _ _ _ fun i hi ↦ ?_))⟩
  rw [id, dite_eq_right hi]
  exact eqToHom_comp_of_sigma_eq (hu i hi) _

/-- A word with two charged letters, one of them in the cell `0`, and unit letters in the others is,
up to a unitary, the word with a mark and a moving letter. -/
theorem exists_objectWord_eq_pairWord_of_sigma {N : ℕ} (hN : N - 1 + 1 = N) {A : Fin N → C}
    (v : ∀ i, A i ⟶ X) {a c : C} (β : a ⟶ X) (γ : c ⟶ X) (y : Fin (N - 1))
    (u : Fin (N - 1) → (𝟙_ C ⟶ X))
    (h₀ : (⟨_, v ⟨0, by omega⟩⟩ : Σ D, D ⟶ X) = ⟨a, β⟩)
    (hy : (⟨_, v ⟨y + 1, by omega⟩⟩ : Σ D, D ⟶ X) = ⟨c, γ⟩)
    (hu : ∀ i, i ≠ y → (⟨_, v ⟨i + 1, by omega⟩⟩ : Σ D, D ⟶ X) = ⟨𝟙_ C, u i⟩) :
    ∃ E : wordObj N A ≅ a ⊗ c, E.IsUnitary ∧ objectWord N v =
      E.hom ≫ pairWord β γ id (N - 1) y u ≫
        eqToHom (congrArg (tensorPow X) hN) := by
  obtain _ | M := N
  · exact y.elim0
  obtain rfl : A 0 = a := congrArg Sigma.fst h₀
  obtain rfl : v 0 = β := eq_of_heq (Sigma.mk.inj h₀).2
  obtain rfl : A (Fin.succ y) = c := congrArg Sigma.fst hy
  obtain rfl : v (Fin.succ y) = γ := eq_of_heq (Sigma.mk.inj hy).2
  obtain ⟨E, hE, hEv⟩ := exists_objectWord_eq_mark_tensor_markWord (M := M) A y
    fun i hi ↦ congrArg Sigma.fst (hu i hi)
  refine ⟨E, hE, (hEv v).trans (congrArg (E.hom ≫ ·) ?_)⟩
  rw [eqToHom_refl, Category.comp_id]
  refine congrArg (v 0 ⊗ₘ ·) (markWord_congr _ _ _ _ _ _ fun i hi ↦ ?_)
  rw [id, dite_eq_right hi]
  exact eqToHom_comp_of_sigma_eq (hu i hi) _

end Letters

section Tensor

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {S D : Type*} [Fintype S]
  [Fintype D] [DecidableEq S] [DecidableEq D]

omit [Fintype S] in
private theorem span_tmul_single_eq_top [Finite S] :
    Submodule.span ℂ {t : E ⊗[ℂ] EuclideanSpace ℂ S | ∃ (b : S) (m : E),
      t = m ⊗ₜ[ℂ] EuclideanSpace.single b 1} = ⊤ := by
  have := Fintype.ofFinite S
  rw [eq_top_iff, ← TensorProduct.span_tmul_eq_top, Submodule.span_le]
  rintro _ ⟨m, c, rfl⟩
  have hc : c = ∑ b, c b • EuclideanSpace.single b (1 : ℂ) := by
    ext i
    simp
  rw [hc, TensorProduct.tmul_sum]
  refine Submodule.sum_mem _ fun b _ ↦ ?_
  rw [TensorProduct.tmul_smul]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, m, rfl⟩)

private theorem exists_linearIsometry_single (dat : S → D) (hdat : dat.Injective) :
    ∃ ι : EuclideanSpace ℂ S →ₗᵢ[ℂ] EuclideanSpace ℂ D,
      ∀ b, ι (EuclideanSpace.single b 1) = EuclideanSpace.single (dat b) 1 := by
  let b := EuclideanSpace.basisFun S ℂ
  let f : S → EuclideanSpace ℂ D := fun x ↦ EuclideanSpace.single (dat x) 1
  let T := b.toBasis.constr ℂ f
  have he (x : S) : T (b.toBasis x) = f x := Module.Basis.constr_basis _ _ _ x
  have hf : Orthonormal ℂ f :=
    (EuclideanSpace.orthonormal_single (𝕜 := ℂ)).comp _ hdat
  refine ⟨T.isometryOfOrthonormal (v := b.toBasis) b.orthonormal (by
    rw [show T ∘ b.toBasis = f from funext he]; exact hf), fun x ↦ ?_⟩
  have h := he x
  rw [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply] at h
  exact h

omit [NormedAddCommGroup E] [InnerProductSpace ℂ E] in
private theorem range_eq_span_single {dat : S → D}
    {ι : EuclideanSpace ℂ S →ₗᵢ[ℂ] EuclideanSpace ℂ D}
    (hι : ∀ b, ι (EuclideanSpace.single b 1) = EuclideanSpace.single (dat b) 1) :
    LinearMap.range ι.toLinearMap =
      Submodule.span ℂ (Set.range fun b ↦ EuclideanSpace.single (dat b) (1 : ℂ)) := by
  rw [LinearMap.range_eq_map, ← (EuclideanSpace.basisFun S ℂ).toBasis.span_eq, Submodule.map_span,
    ← Set.range_comp]
  congr 2
  funext b
  simp only [Function.comp_apply, OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
  exact hι b

private theorem range_lTensor_of_range_eq {F G : Type*} [AddCommGroup F] [Module ℂ F]
    [AddCommGroup G] [Module ℂ G] (f : F →ₗ[ℂ] G) {Y : Submodule ℂ G}
    (hf : LinearMap.range f = Y) :
    LinearMap.range (f.lTensor E) = LinearMap.range (Y.subtype.lTensor E) := by
  subst hf
  have e : f = (LinearMap.range f).subtype ∘ₗ f.rangeRestrict := rfl
  conv_lhs => rw [e, LinearMap.lTensor_comp]
  exact LinearMap.range_comp_of_range_eq_top _
    (LinearMap.range_eq_top.2 (LinearMap.lTensor_surjective _ f.surjective_rangeRestrict))

end Tensor

namespace Center

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- The powers of the rotation are unitary on the Hilbert space of the ring. -/
private theorem exists_isometry_ringRotation_pow (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X'] (N j : ℕ) :
    ∃ W : HomSpace z.1 a' (tensorPow X N) ≃ₗᵢ[ℂ] HomSpace z.1 a' (tensorPow X N),
      ∀ f, W f = (ringRotation z X X' N ^ j) f := by
  have h (f g : z.1 ⟶ tensorPow X N) : traceForm a' ((ringRotation z X X' N ^ j) f)
      ((ringRotation z X X' N ^ j) g) = traceForm a' f g := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [pow_succ', mul_apply_eq_comp, mul_apply_eq_comp, traceForm_ringRotation z hz, ih]
  exact ⟨LinearEquiv.isometryOfInner (E := HomSpace z.1 a' (tensorPow X N))
    (E' := HomSpace z.1 a' (tensorPow X N)) (ringRotation z X X' N ^ j) h, fun _ ↦ rfl⟩

section Sector

variable {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} {X : C}
  {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} {O : C} {S : Type*}
  (lam : S → Fin (n * R) → SectorLetter Q n R V) (ω : S → (O ⟶ tensorPow X (n * R)))
  (hω : ∀ b, ∃ E : wordObj (n * R) (fun i ↦ T.obj (lam b i).1) ≅ O, E.IsUnitary ∧
    objectWord (n * R) (fun i ↦ v (lam b i)) = E.hom ≫ ω b)

include hω

/-- The relative words are orthonormal copies of `O`. -/
private theorem isObjectCopies_relative (hv : IsObjectCopies v) (hlam : lam.Injective) :
    IsObjectCopies ω := by
  have hW := IsObjectCopies.objectWord v hv (n * R)
  have e (b : S) : ∃ E : wordObj (n * R) (fun i ↦ T.obj (lam b i).1) ≅ O, E.IsUnitary ∧
      ω b = E.inv ≫ objectWord (n * R) fun i ↦ v (lam b i) := by
    obtain ⟨E, hE, hEv⟩ := hω b
    exact ⟨E, hE, by rw [hEv, E.inv_hom_id_assoc]⟩
  refine ⟨fun b ↦ ?_, fun b b' hb ↦ ?_⟩
  · obtain ⟨E, hE, hEv⟩ := e b
    have h := hW.1 (lam b)
    dsimp only at h
    rw [hEv, DaggerCategory.dagger_comp, Category.assoc, reassoc_of% h, hE.dagger_inv, E.inv_hom_id]
  · obtain ⟨E, hE, hEv⟩ := e b
    obtain ⟨E', hE', hEv'⟩ := e b'
    have h := hW.2 (lam b) (lam b') (hlam.ne hb)
    dsimp only at h
    rw [hEv, hEv', DaggerCategory.dagger_comp, Category.assoc, reassoc_of% h]
    simp

/-- The sector is spanned by the turned relative words. -/
private theorem wordSector_eq_span_relative (z : Center C) (hz : z.2.IsUnitary) (a' X' : C)
    [ExactPairing z.1 a'] [ExactPairing X X'] [IsStandard X X'] (j : ℕ)
    (w : Fin (n * R) → ClockLetter Q (n * R))
    (hw : ∀ μ : Fin (n * R) → SectorLetter Q n R V,
      (∀ r, (μ r).1 = w ((finRotate (n * R) ^ j) r)) ↔ ∃ b, μ = lam b) :
    wordSector z a' X v w = Submodule.span ℂ {ψ : RingSpace z a' X (n * R) |
      ∃ (b : S) (m : z.1 ⟶ O), ψ = (ringRotation z X X' (n * R) ^ j) (m ≫ ω b)} := by
  refine congrArg (Submodule.span ℂ) (Set.ext fun ψ ↦ ⟨?_, ?_⟩)
  · rintro ⟨x, hx⟩
    obtain ⟨f, hf⟩ := (exists_eq_comp_objectWord_iff_turn z X X' hz j
      (fun i ↦ v ⟨w i, x i⟩) ψ).1 hx
    obtain ⟨b, hb⟩ := (hw fun r ↦ ⟨w ((finRotate (n * R) ^ j) r), x _⟩).1 fun r ↦ rfl
    have key (μ : Fin (n * R) → SectorLetter Q n R V) (h : μ = lam b)
        (f : z.1 ⟶ wordObj (n * R) fun i ↦ T.obj (μ i).1) :
        ∃ m : z.1 ⟶ O, f ≫ objectWord (n * R) (fun i ↦ v (μ i)) = m ≫ ω b := by
      subst h
      obtain ⟨E, -, hEv⟩ := hω b
      exact ⟨f ≫ E.hom, by rw [hEv, Category.assoc]⟩
    obtain ⟨m, hm⟩ := key _ hb f
    exact ⟨b, m, hf.trans (congrArg _ hm)⟩
  · rintro ⟨b, m, rfl⟩
    have hx (i : Fin (n * R)) : ∃ p, lam b ((finRotate (n * R) ^ j).symm i) = ⟨w i, p⟩ := by
      have h := (hw (lam b)).2 ⟨b, rfl⟩ ((finRotate (n * R) ^ j).symm i)
      rw [Equiv.apply_symm_apply] at h
      generalize lam b ((finRotate (n * R) ^ j).symm i) = l at h
      obtain ⟨a, p⟩ := l
      cases h
      exact ⟨p, rfl⟩
    choose x hx using hx
    refine ⟨x, (exists_eq_comp_objectWord_iff_turn z X X' hz j (fun i ↦ v ⟨w i, x i⟩) _).2 ?_⟩
    have key (μ : Fin (n * R) → SectorLetter Q n R V) (h : μ = lam b) :
        ∃ f : z.1 ⟶ wordObj (n * R) fun i ↦ T.obj (μ i).1,
          m ≫ ω b = f ≫ objectWord (n * R) (fun i ↦ v (μ i)) := by
      subst h
      obtain ⟨E, -, hEv⟩ := hω b
      exact ⟨m ≫ E.inv, by rw [hEv, Category.assoc, E.inv_hom_id_assoc]⟩
    obtain ⟨f, hf⟩ := key (fun r ↦ ⟨w ((finRotate (n * R) ^ j) r), x _⟩)
      (funext fun r ↦ by rw [← hx, Equiv.symm_apply_apply])
    exact ⟨f, congrArg _ hf⟩

end Sector

/-- Coordinates of the sector of a word `w`. The words `ω b : O ⟶ X^N` are the words of the letter
families `lam b`, read from the cell `j` on, up to unitaries, and `lam` lists all families of
payloads. Then the sector is spanned by the turned states `U^j (m ≫ ω b)`, and it is
`HomSpace z.1 a' O` tensor the span of the data words `dat b`. -/
theorem exists_wordSector_relative_coordinates (z : Center C) (hz : z.2.IsUnitary) (a' X X' : C)
    [ExactPairing z.1 a'] [IsStandard z.1 a'] [ExactPairing X X'] [IsStandard X X']
    {Q : Type*} {T : TrialObjects C Q} {n R : ℕ} {V : Type*} [Fintype V] [DecidableEq V]
    {v : ∀ p : SectorLetter Q n R V, T.obj p.1 ⟶ X} (hv : IsObjectCopies v) {O : C} {S : Type*}
    [Finite S] (dat : S → Fin (n * R) → Option V) (hdat : dat.Injective)
    (lam : S → Fin (n * R) → SectorLetter Q n R V) (hlam : lam.Injective)
    (ω : S → (O ⟶ tensorPow X (n * R)))
    (hω : ∀ b, ∃ E : wordObj (n * R) (fun i ↦ T.obj (lam b i).1) ≅ O, E.IsUnitary ∧
      objectWord (n * R) (fun i ↦ v (lam b i)) = E.hom ≫ ω b) (j : ℕ)
    (w : Fin (n * R) → ClockLetter Q (n * R))
    (hw : ∀ μ : Fin (n * R) → SectorLetter Q n R V,
      (∀ r, (μ r).1 = w ((finRotate (n * R) ^ j) r)) ↔ ∃ b, μ = lam b) :
    ∃ B : wordSector z a' X v w →ₗᵢ[ℂ]
        HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ (Fin (n * R) → Option V),
      LinearMap.range B.toLinearMap = LinearMap.range ((Submodule.span ℂ (Set.range fun b ↦
        EuclideanSpace.single (dat b) (1 : ℂ))).subtype.lTensor (HomSpace z.1 a' O)) ∧
      (∀ (b : S) (m : z.1 ⟶ O), ∃ x : wordSector z a' X v w,
        (x : RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ j) (m ≫ ω b) ∧
        B x = (m : HomSpace z.1 a' O) ⊗ₜ[ℂ] EuclideanSpace.single (dat b) 1) ∧
      Submodule.span ℂ {x : wordSector z a' X v w | ∃ (b : S) (m : z.1 ⟶ O),
        (x : RingSpace z a' X (n * R)) = (ringRotation z X X' (n * R) ^ j) (m ≫ ω b)} = ⊤ := by
  classical
  have := Fintype.ofFinite S
  have hcop := isObjectCopies_relative lam ω hω hv hlam
  have hspan := wordSector_eq_span_relative lam ω hω z hz a' X' j w hw
  obtain ⟨Φ, hΦ, hr⟩ := hcop.exists_homSpace_linearIsometry (a := z.1) (a' := a')
  obtain ⟨W, hW⟩ := exists_isometry_ringRotation_pow z hz a' X X' (n * R) j
  let Φ' : HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ S →ₗᵢ[ℂ] RingSpace z a' X (n * R) :=
    W.toLinearIsometry.comp Φ
  have hΦ' (b : S) (m : z.1 ⟶ O) : Φ' ((m : HomSpace z.1 a' O) ⊗ₜ[ℂ] EuclideanSpace.single b 1) =
      (ringRotation z X X' (n * R) ^ j) (m ≫ ω b) := by
    refine (hW _).trans (congrArg _ ((hΦ m _).trans ?_))
    simp
    rfl
  have htop := span_tmul_single_eq_top (E := HomSpace z.1 a' O) (S := S)
  have hr' : LinearMap.range Φ'.toLinearMap = wordSector z a' X v w := by
    rw [hspan, LinearMap.range_eq_map, ← htop, Submodule.map_span]
    congr 1
    ext ψ
    constructor
    · rintro ⟨_, ⟨b, m, rfl⟩, rfl⟩
      exact ⟨b, m, hΦ' b m⟩
    · rintro ⟨b, m, rfl⟩
      exact ⟨_, ⟨b, m, rfl⟩, hΦ' b m⟩
  let Λ : HomSpace z.1 a' O ⊗[ℂ] EuclideanSpace ℂ S ≃ₗᵢ[ℂ] wordSector z a' X v w :=
    Φ'.equivRange.trans (LinearIsometryEquiv.ofEq _ _ hr')
  have hΛ (b : S) (m : z.1 ⟶ O) :
      (Λ ((m : HomSpace z.1 a' O) ⊗ₜ[ℂ] EuclideanSpace.single b 1) : RingSpace z a' X (n * R)) =
        (ringRotation z X X' (n * R) ^ j) (m ≫ ω b) := hΦ' b m
  obtain ⟨ι, hι⟩ := exists_linearIsometry_single dat hdat
  refine ⟨(ι.lTensor (HomSpace z.1 a' O)).comp Λ.symm.toLinearIsometry, ?_, fun b m ↦ ?_, ?_⟩
  · exact (LinearMap.range_comp_of_range_eq_top _
      (LinearMap.range_eq_top.2 Λ.symm.surjective)).trans
      (range_lTensor_of_range_eq (E := HomSpace z.1 a' O) _ (range_eq_span_single hι))
  · refine ⟨Λ (m ⊗ₜ[ℂ] EuclideanSpace.single b 1), hΛ b m, ?_⟩
    change ι.lTensor (HomSpace z.1 a' O) (Λ.symm (Λ _)) = _
    rw [Λ.symm_apply_apply]
    exact congrArg (m ⊗ₜ[ℂ] ·) (hι b)
  · have e : LinearMap.range Λ.toLinearEquiv.toLinearMap = ⊤ :=
      LinearMap.range_eq_top.2 Λ.surjective
    rw [eq_top_iff, ← e, LinearMap.range_eq_map, ← htop, Submodule.map_span, Submodule.span_le]
    rintro _ ⟨_, ⟨b, m, rfl⟩, rfl⟩
    exact Submodule.subset_span ⟨b, m, hΛ b m⟩

end Center

end CategoryTheory
