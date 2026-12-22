/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.LocalisedEndomorphism
public import CftAnyons.Defs.SplitProperty
public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.DecoupledRepresentation.Gluing
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.SpatialSplit
import CftAnyons.Results.Nets.SplitArcAlgebras

/-!
# The canonical endomorphism of the two-interval inclusion as a representation of the net

Let `I` and `C` be bounded arcs with a gap between them, `E` a normal conditional expectation of
their dual algebra onto the algebra of the two arcs, `m` a one-element basis for `E`, and `W` a
unitary that splits the two arcs. On `A(I)` the map `x ↦ W E(m* x m) W*` and on the bounded arcs
that miss `I` the amplification `y ↦ y ⊗ 1` are the restrictions of one locally normal
representation of the net on the bounded arcs. It is unitarily equivalent to a transportable
endomorphism localised in any given bounded arc.

The core is `IsTriple.exists_transfer`: a unitary conjugation takes the two maps to the map of a
larger first arc with another second arc, and it does not move `y ⊗ 1` off the larger arc.
-/

@[expose] public section

open Set

namespace CftAnyons

open scoped HilbertTensor

namespace CircleNet

/-- Placeholder for `module: two-interval-growth.growth` until that module is on `main`. -/
private theorem expectation_eqOn_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    {A : CircleNet H} (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) (hs : A.HasSpatialSplit)
    {I C J D : ProperArc} (hJ : J.IsBounded) (hD : D.IsBounded) (hIJ : I ≤ J) (hCD : C ≤ D)
    (hd : Disjoint (closure (J : Set (OnePoint ℝ))) (closure (D : Set (OnePoint ℝ))))
    {E E' : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H}
    (hE : IsNormalExpectation (A.twoArcAlgebra I C) (A.twoArcDual I C) E)
    (hm : IsExpectationBasis (A.twoArcDual I C) E m)
    (hE' : IsNormalExpectation (A.twoArcAlgebra J D) (A.twoArcDual J D) E') :
    A.twoArcDual I C ≤ A.twoArcDual J D ∧ EqOn E' E (A.twoArcDual I C) ∧
      IsExpectationBasis (A.twoArcDual J D) E' m := by
  sorry

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H}

/-! ### Triples and their transfer -/

/-- A triple for the arcs `P`, `Q`: a normal conditional expectation of the dual algebra onto the
algebra of the two arcs, a one-element basis for it, and a unitary that splits the two arcs. -/
private structure IsTriple (A : CircleNet H) (P Q : ProperArc) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (m : H →L[ℂ] H) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) : Prop where
  exp : IsNormalExpectation (A.twoArcAlgebra P Q) (A.twoArcDual P Q) E
  basis : IsExpectationBasis (A.twoArcDual P Q) E m
  split : ∀ x ∈ A.algebras P, ∀ y ∈ A.algebras Q,
    W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y

/-- The properties of the net that the proof uses. -/
private structure IsRegular (A : CircleNet H) : Prop where
  dual : A.IsHaagDual
  add : A.IsStronglyAdditive
  inner : A.IsInnerContinuous
  split : A.HasSpatialSplit
  exists_triple {p q r s : ℝ} (hpq : p < q) (hqr : q < r) (hrs : r < s) :
    ∃ E m W, IsTriple A (.ofIoo p q hpq) (.ofIoo r s hrs) E m W

/-- The map `x ↦ W E(m* x m) W*` of a triple is a locally normal representation on the first
arc. -/
private theorem IsTriple.rep {P Q : ProperArc} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H}
    {W : H ≃ₗᵢ[ℂ] H ⊗̂ H} (T : IsTriple A P Q E m W) :
    A.IsLocallyNormalRep {P} fun x ↦ W.conjStarAlgEquiv (E (star m * x * m)) := by
  obtain ⟨-, hone, hadd, hsmul, hmul, hstar, hnormal⟩ := T.exp.canonical_hom T.basis
  have hle := algebras_le_twoArcDual A P Q
  refine IsLocallyNormalRep.conj_equiv (π := fun x ↦ E (star m * x * m))
    ⟨hone, ?_, ?_, ?_, ?_, ?_⟩ W <;> rintro _ rfl
  · exact fun a ha b hb ↦ hadd a (hle ha) b (hle hb)
  · exact fun z a ha ↦ hsmul z a (hle ha)
  · exact fun a ha b hb ↦ hmul a (hle ha) b (hle hb)
  · exact fun a ha ↦ hstar a (hle ha)
  · exact hnormal.mono hle

/-- A unitary change of the basis conjugates the canonical endomorphism. -/
private theorem expectation_conj_mul {N M : VonNeumannAlgebra H} {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation N M E) {m u x : H →L[ℂ] H} (hm : m ∈ M) (hu : u ∈ N) (hx : x ∈ M) :
    E (star (m * u) * x * (m * u)) = star u * E (star m * x * m) * u := by
  rw [← hE.bimodule _ (star_mem hu) _ (mul_mem (mul_mem (star_mem hm) hx) hm) _ hu]
  simp only [star_mul, mul_assoc]

/-- Transfer, for given auxiliary triples. -/
private theorem IsTriple.exists_transfer_aux (hA : IsRegular A) {P J Q D Q₃ : ProperArc}
    (hP : P.IsBounded) (hJ : J.IsBounded) (hD : D.IsBounded) (hQ₃ : Q₃.IsBounded) (hPJ : P ≤ J)
    (hQ : Q ≤ Q₃) (hDQ : D ≤ Q₃)
    (hd : Disjoint (closure (J : Set (OnePoint ℝ))) (closure (D : Set (OnePoint ℝ))))
    (hd₃ : Disjoint (closure (P : Set (OnePoint ℝ))) (closure (Q₃ : Set (OnePoint ℝ))))
    {E E₁ E₂ E₃ : (H →L[ℂ] H) → (H →L[ℂ] H)} {m m₁ m₂ m₃ : H →L[ℂ] H}
    {W W₁ W₂ W₃ : H ≃ₗᵢ[ℂ] H ⊗̂ H} (T : IsTriple A P Q E m W) (T₁ : IsTriple A J D E₁ m₁ W₁)
    (T₂ : IsTriple A P D E₂ m₂ W₂) (T₃ : IsTriple A P Q₃ E₃ m₃ W₃) :
    ∃ U : H ⊗̂ H ≃ₗᵢ[ℂ] H ⊗̂ H,
      (∀ x ∈ A.algebras P, U.conjStarAlgEquiv (W.conjStarAlgEquiv (E (star m * x * m))) =
        W₁.conjStarAlgEquiv (E₁ (star m₁ * x * m₁))) ∧
      (∀ K' ≤ J, Disjoint (K' : Set (OnePoint ℝ)) P → ∀ y ∈ A.algebras K',
        U.conjStarAlgEquiv (HilbertTensor.map y 1) =
          W₁.conjStarAlgEquiv (E₁ (star m₁ * y * m₁))) ∧
      ∀ K' : ProperArc, Disjoint (K' : Set (OnePoint ℝ)) J → ∀ y ∈ A.algebras K',
        U.conjStarAlgEquiv (HilbertTensor.map y 1) = HilbertTensor.map y 1 := by
  -- the three extensions of the expectations
  obtain ⟨ha₁, ha₂, ha₃⟩ := expectation_eqOn_of_le hA.dual hA.add hA.inner hA.split hP hQ₃ le_rfl hQ
    hd₃ T.exp T.basis T₃.exp
  obtain ⟨hb₁, hb₂, hb₃⟩ := expectation_eqOn_of_le hA.dual hA.add hA.inner hA.split hP hQ₃ le_rfl
    hDQ hd₃ T₂.exp T₂.basis T₃.exp
  obtain ⟨hc₁, hc₂, hc₃⟩ := expectation_eqOn_of_le hA.dual hA.add hA.inner hA.split hJ hD hPJ le_rfl
    hd T₂.exp T₂.basis T₁.exp
  obtain ⟨v, hv, hvu, rfl⟩ := T₃.exp.exists_unitary_of_bases hb₃ ha₃
  obtain ⟨u, hu, huu, rfl⟩ := T₁.exp.exists_unitary_of_bases hc₃ T₁.basis
  let v' : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨v, hvu⟩
  let u' : H ≃ₗᵢ[ℂ] H := Unitary.linearIsometryEquiv ⟨star u, Unitary.star_mem huu⟩
  let U : H ⊗̂ H ≃ₗᵢ[ℂ] H ⊗̂ H :=
    (W₃.symm.trans (v'.trans W₃)).trans (W₁.symm.trans (u'.trans W₁))
  have hU (S : H ⊗̂ H →L[ℂ] H ⊗̂ H) : U.conjStarAlgEquiv S = W₁.conjStarAlgEquiv
      (star u * W₁.conjStarAlgEquiv.symm
        (W₃.conjStarAlgEquiv (v * W₃.conjStarAlgEquiv.symm S * star v)) * u) := by
    have h : U.conjStarAlgEquiv S = W₁.conjStarAlgEquiv
      (star u * W₁.conjStarAlgEquiv.symm
        (W₃.conjStarAlgEquiv (v * W₃.conjStarAlgEquiv.symm S * star v)) * star (star u)) := rfl
    rw [h, star_star]
  have hvv := Unitary.mul_star_self_of_mem hvu
  have huu' := Unitary.star_mul_self_of_mem huu
  -- the first unitary does not move the amplification off `P`
  have hoff {K' : ProperArc} (hK : Disjoint (K' : Set (OnePoint ℝ)) P) {y : H →L[ℂ] H}
      (hy : y ∈ A.algebras K') : U.conjStarAlgEquiv (HilbertTensor.map y 1) = W₁.conjStarAlgEquiv
        (star u * W₁.conjStarAlgEquiv.symm (HilbertTensor.map y 1) * u) := by
    rw [hU, (commute_splitConj_symm T₃.split hK hy hv).eq, mul_assoc _ v, hvv, mul_one,
      StarAlgEquiv.apply_symm_apply]
  refine ⟨U, fun x hx ↦ ?_, fun K' hK hKP y hy ↦ ?_, fun K' hK y hy ↦ ?_⟩
  · have hmem₂ : star m₂ * x * m₂ ∈ A.twoArcDual P D := mul_mem (mul_mem (star_mem T₂.basis.mem)
      (algebras_le_twoArcDual A P D hx)) T₂.basis.mem
    have hmem : star (m₂ * v) * x * (m₂ * v) ∈ A.twoArcDual P Q := mul_mem (mul_mem
      (star_mem T.basis.mem) (algebras_le_twoArcDual A P Q hx)) T.basis.mem
    have hg := T₂.exp.mem _ hmem₂
    have h₁ : E (star (m₂ * v) * x * (m₂ * v)) = star v * E₂ (star m₂ * x * m₂) * v := by
      rw [← ha₂ hmem, expectation_conj_mul T₃.exp hb₃.mem hv (algebras_le_twoArcDual A P Q₃ hx),
        hb₂ hmem₂]
    have h₂ : E₁ (star (m₂ * u) * x * (m₂ * u)) = star u * E₂ (star m₂ * x * m₂) * u := by
      rw [expectation_conj_mul T₁.exp hc₃.mem hu
        (algebras_le_twoArcDual A J D (A.algebras.monotone hPJ hx)), hc₂ hmem₂]
    have h₃ : W₃.conjStarAlgEquiv (E₂ (star m₂ * x * m₂)) =
        W₁.conjStarAlgEquiv (E₂ (star m₂ * x * m₂)) :=
      (eqOn_splitConj_of_le le_rfl hDQ T₂.split T₃.split hg).symm.trans
        (eqOn_splitConj_of_le hPJ le_rfl T₂.split T₁.split hg)
    rw [eqOn_splitConj_of_le le_rfl hQ T.split T₃.split (T.exp.mem _ hmem), hU,
      StarAlgEquiv.symm_apply_apply, h₁, h₂]
    have h₄ (g : H →L[ℂ] H) : v * (star v * g * v) * star v = g := by
      rw [mul_assoc, mul_assoc _ v, hvv, mul_one, ← mul_assoc, hvv, one_mul]
    rw [h₄, h₃, StarAlgEquiv.symm_apply_apply]
  · have hyJ := A.algebras.monotone hK hy
    have hyD := algebras_le_twoArcDual A J D hyJ
    have hKD : Disjoint (K' : Set (OnePoint ℝ)) D :=
      (hd.mono subset_closure subset_closure).mono_left hK
    have hK' : K'.IsBounded := fun h ↦ hJ (closure_mono hK h)
    -- `m₂` lies in the dual algebra of `P` and `D`, so it commutes with `y`
    have hcomm := mem_twoArcDual_iff.1 T₂.basis.mem K' hK' hKP hKD y hy
    have h₁ : E₁ (star m₂ * y * m₂) = y := by
      have h := T₁.exp.bimodule 1 (one_mem _) _ (mul_mem (star_mem hc₃.mem) hc₃.mem) y
        (A.left_le_twoArcAlgebra J D hyJ)
      rwa [one_mul, one_mul, hc₃.unit, one_mul, mul_assoc, ← hcomm.eq, ← mul_assoc] at h
    rw [hoff hKP hy, expectation_conj_mul T₁.exp hc₃.mem hu hyD, h₁, ← splitConj_left T₁.split hyJ,
      StarAlgEquiv.symm_apply_apply]
  · rw [hoff (hK.mono_right hPJ) hy, mul_assoc,
      ← (commute_splitConj_symm T₁.split hK hy hu).eq, ← mul_assoc, huu', one_mul,
      StarAlgEquiv.apply_symm_apply]

/-- Transfer. Let `(E, m, W)` be a triple for `P`, `Q` and `(E₁, m₁, W₁)` one for `J`, `D`, where
`P ⊆ J` and `Q`, `D` lie to the right of `P` and `J`. One unitary takes `x ↦ W E(m* x m) W*` on
`A(P)` and `y ↦ y ⊗ 1` on the arcs in `J` that miss `P` to the representation of the second triple,
and it commutes with `y ⊗ 1` for the arcs that miss `J`. -/
private theorem IsTriple.exists_transfer (hA : IsRegular A) {p₁ q₁ r₁ s₁ p q r s : ℝ}
    {h₁ : p₁ < q₁} (h₁₂ : q₁ < r₁) {h₂ : r₁ < s₁} {h₃ : p < q} (h₃₄ : q < r) {h₄ : r < s}
    (hPJ : ProperArc.ofIoo p₁ q₁ h₁ ≤ .ofIoo p q h₃)
    {E E₁ : (H →L[ℂ] H) → (H →L[ℂ] H)} {m m₁ : H →L[ℂ] H} {W W₁ : H ≃ₗᵢ[ℂ] H ⊗̂ H}
    (T : IsTriple A (.ofIoo p₁ q₁ h₁) (.ofIoo r₁ s₁ h₂) E m W)
    (T₁ : IsTriple A (.ofIoo p q h₃) (.ofIoo r s h₄) E₁ m₁ W₁) :
    ∃ U : H ⊗̂ H ≃ₗᵢ[ℂ] H ⊗̂ H,
      (∀ x ∈ A.algebras (.ofIoo p₁ q₁ h₁),
        U.conjStarAlgEquiv (W.conjStarAlgEquiv (E (star m * x * m))) =
          W₁.conjStarAlgEquiv (E₁ (star m₁ * x * m₁))) ∧
      (∀ K' ≤ ProperArc.ofIoo p q h₃,
        Disjoint (K' : Set (OnePoint ℝ)) (ProperArc.ofIoo p₁ q₁ h₁) → ∀ y ∈ A.algebras K',
          U.conjStarAlgEquiv (HilbertTensor.map y 1) =
            W₁.conjStarAlgEquiv (E₁ (star m₁ * y * m₁))) ∧
      ∀ K' : ProperArc, Disjoint (K' : Set (OnePoint ℝ)) (ProperArc.ofIoo p q h₃) →
        ∀ y ∈ A.algebras K',
          U.conjStarAlgEquiv (HilbertTensor.map y 1) = HilbertTensor.map y 1 := by
  have hq₁ : q₁ < r := (ProperArc.ofIoo_le_ofIoo_iff.1 hPJ).2.trans_lt h₃₄
  have hQ₃ : min r₁ r < max s₁ s := (min_le_left _ _).trans_lt (h₂.trans_le (le_max_left _ _))
  obtain ⟨E₂, m₂, W₂, T₂⟩ := hA.exists_triple h₁ hq₁ h₄
  obtain ⟨E₃, m₃, W₃, T₃⟩ := hA.exists_triple h₁ (lt_min h₁₂ hq₁) hQ₃
  exact T.exists_transfer_aux hA (ProperArc.isBounded_ofIoo _ _ _)
    (ProperArc.isBounded_ofIoo _ _ _) (ProperArc.isBounded_ofIoo _ _ _)
    (ProperArc.isBounded_ofIoo _ _ _) hPJ
    (ProperArc.ofIoo_le_ofIoo_iff.2 ⟨min_le_left _ _, le_max_left _ _⟩)
    (ProperArc.ofIoo_le_ofIoo_iff.2 ⟨min_le_right _ _, le_max_right _ _⟩)
    (ProperArc.disjoint_closure_ofIoo h₃ h₃₄ h₄)
    (ProperArc.disjoint_closure_ofIoo h₁ (lt_min h₁₂ hq₁) hQ₃) T₁ T₂ T₃

/-! ### The representation -/

/-- The two values that determine the representation: `x ↦ W E(m* x m) W*` on `A(I)` and
`y ↦ y ⊗ 1` on the bounded arcs that miss `I`. -/
private structure IsDecoupled (A : CircleNet H) (I : ProperArc) (E : (H →L[ℂ] H) → (H →L[ℂ] H))
    (m : H →L[ℂ] H) (W : H ≃ₗᵢ[ℂ] H ⊗̂ H) (π : (H →L[ℂ] H) → (H ⊗̂ H →L[ℂ] H ⊗̂ H)) : Prop where
  rep : A.IsLocallyNormalRep {J | J.IsBounded} π
  inside : ∀ x ∈ A.algebras I, π x = W.conjStarAlgEquiv (E (star m * x * m))
  outside : ∀ K : ProperArc, K.IsBounded → Disjoint (K : Set (OnePoint ℝ)) I →
    ∀ y ∈ A.algebras K, π y = HilbertTensor.map y 1

section Triple

variable {a b c d : ℝ} {hab : a < b} {hcd : c < d} {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H}
  {W : H ≃ₗᵢ[ℂ] H ⊗̂ H}

private theorem IsTriple.exists_isDecoupled (hA : IsRegular A) (hbc : b < c)
    (T : IsTriple A (.ofIoo a b hab) (.ofIoo c d hcd) E m W) :
    ∃ π, IsDecoupled A (.ofIoo a b hab) E m W π := by
  obtain ⟨π, hπ, hi, ho⟩ := hA.add.exists_glued (ProperArc.isBounded_ofIoo a b hab)
    (φ := fun x ↦ W.conjStarAlgEquiv (E (star m * x * m)))
    (ψ := fun y ↦ HilbertTensor.map y (1 : H →L[ℂ] H)) fun J hJ hIJ ↦ by
      obtain ⟨p, q, hpq, rfl⟩ := hJ.eq_ofIoo
      obtain ⟨E₁, m₁, W₁, T₁⟩ := hA.exists_triple hpq (lt_add_one q) (lt_add_one (q + 1))
      obtain ⟨U, h₁, h₂, -⟩ := T.exists_transfer hA hbc (lt_add_one q) hIJ T₁
      refine ⟨_, T₁.rep.conj_equiv U.symm, fun x hx ↦ ?_, fun K' hK hd y hy ↦ ?_⟩
      · exact (congrArg U.conjStarAlgEquiv.symm (h₁ x hx)).symm.trans
          (U.conjStarAlgEquiv.symm_apply_apply _)
      · exact (congrArg U.conjStarAlgEquiv.symm (h₂ K' hK hd y hy)).symm.trans
          (U.conjStarAlgEquiv.symm_apply_apply _)
  exact ⟨π, hπ, hi, ho⟩

/-! ### Localisation -/

variable {π : (H →L[ℂ] H) → (H ⊗̂ H →L[ℂ] H ⊗̂ H)}

/-- Off a given bounded arc `L` the representation is a unitary conjugation. -/
private theorem IsDecoupled.exists_equiv (hA : IsRegular A) (hbc : b < c)
    (T : IsTriple A (.ofIoo a b hab) (.ofIoo c d hcd) E m W)
    (hπ : IsDecoupled A (.ofIoo a b hab) E m W π) {L : ProperArc} (hL : L.IsBounded) :
    ∃ Z : H ≃ₗᵢ[ℂ] H ⊗̂ H, ∀ K' : ProperArc, K'.IsBounded →
      Disjoint (K' : Set (OnePoint ℝ)) L → EqOn π Z.conjStarAlgEquiv (A.algebras K') := by
  have hI := ProperArc.isBounded_ofIoo a b hab
  obtain ⟨J, hJ, hIJ, hLJ⟩ := ProperArc.exists_bounded_superarc hI hL
  obtain ⟨p, q, hpq, rfl⟩ := hJ.eq_ofIoo
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := hL.eq_ofIoo
  obtain ⟨E₁, m₁, W₁, T₁⟩ := hA.exists_triple hpq (lt_add_one q) (lt_add_one (q + 1))
  have hb₁ : b₁ < q + 1 := (ProperArc.ofIoo_le_ofIoo_iff.1 hLJ).2.trans_lt (lt_add_one q)
  obtain ⟨E₂, m₂, W₂, T₂⟩ := hA.exists_triple hab₁ hb₁ (lt_add_one (q + 1))
  obtain ⟨U₁, ha₁, hb₁', hc₁⟩ := T.exists_transfer hA hbc (lt_add_one q) hIJ T₁
  obtain ⟨U₂, -, hb₂, hc₂⟩ := T₂.exists_transfer hA hb₁ (lt_add_one q) hLJ T₁
  obtain ⟨Z₀, hZ₀⟩ := hA.split.exists_amplification hL
  -- `U₁` takes `π` to the representation of the triple for the common superarc
  have hθ : EqOn (fun x ↦ U₁.conjStarAlgEquiv (π x))
      (fun x ↦ W₁.conjStarAlgEquiv (E₁ (star m₁ * x * m₁))) (A.algebras (.ofIoo p q hpq)) := by
    refine hA.add.eqOn_of_inside_outside hI
      ((hπ.rep.mono (singleton_subset_iff.2 hJ)).conj_equiv U₁) T₁.rep
      (fun K' _ hKI x hx ↦ ?_) fun K' hK hd y hy ↦ ?_
    · have hx' := A.algebras.monotone hKI hx
      simp only [hπ.inside x hx', ha₁ x hx']
    · simp only [hπ.outside K' (fun h ↦ hJ (closure_mono hK h)) hd y hy, hb₁' K' hK hd y hy]
  let Z := Z₀.trans (U₂.trans U₁.symm)
  have hZ (x : H →L[ℂ] H) : Z.conjStarAlgEquiv x =
      U₁.conjStarAlgEquiv.symm (U₂.conjStarAlgEquiv (Z₀.conjStarAlgEquiv x)) := rfl
  refine ⟨Z, fun K' hK hd ↦ hA.add.eqOn_of_inside_outside hJ
    (hπ.rep.mono (singleton_subset_iff.2 hK))
    ((isLocallyNormalRep_id A {K'}).conj_equiv Z) (fun K₁ hK₁ hKJ y hy ↦ ?_)
    fun K₁ hK₁ hKJ y hy ↦ ?_⟩
  · have hd₁ := hd.mono_left (ProperArc.coe_mono hK₁)
    have h := hθ (A.algebras.monotone hKJ hy)
    simp only at h
    change π y = Z.conjStarAlgEquiv y
    rw [hZ, hZ₀ K₁ hd₁ y hy, hb₂ K₁ hKJ hd₁ y hy, ← h, StarAlgEquiv.symm_apply_apply]
  · rw [hZ, hZ₀ K₁ (hd.mono_left (ProperArc.coe_mono hK₁)) y hy, hc₂ K₁ hKJ y hy,
      hπ.outside K₁ (fun h ↦ hK (closure_mono hK₁ h)) (hKJ.mono_right hIJ) y hy,
      ← hc₁ K₁ hKJ y hy, StarAlgEquiv.symm_apply_apply, hc₁ K₁ hKJ y hy]

/-- The representation is unitarily equivalent to an endomorphism localised in a given bounded
arc `L`. -/
private theorem IsDecoupled.exists_isLocalisedIn (hA : IsRegular A) (hbc : b < c)
    (T : IsTriple A (.ofIoo a b hab) (.ofIoo c d hcd) E m W)
    (hπ : IsDecoupled A (.ofIoo a b hab) E m W π) {L : ProperArc} (hL : L.IsBounded) :
    ∃ Z : H ≃ₗᵢ[ℂ] H ⊗̂ H, A.IsLocalisedIn (fun x ↦ Z.conjStarAlgEquiv.symm (π x)) L := by
  obtain ⟨Z, hZ⟩ := hπ.exists_equiv hA hbc T hL
  have hrep := hπ.rep.conj_equiv Z.symm
  have hloc (K' : ProperArc) (hK : K'.IsBounded) (hd : Disjoint (K' : Set (OnePoint ℝ)) L) :
      ∀ y ∈ A.algebras K', Z.conjStarAlgEquiv.symm (π y) = y := fun y hy ↦ by
    rw [hZ K' hK hd hy, StarAlgEquiv.symm_apply_apply]
  refine ⟨Z, hL, hrep, hloc, fun J hJ hLJ x hx ↦ mem_algebras_of_commute hA.dual hA.add hA.inner hJ
    fun K' hK hd y hy ↦ ?_⟩
  obtain ⟨M, hM, hJM, hKM⟩ := ProperArc.exists_bounded_superarc hJ hK
  have hx' := A.algebras.monotone hJM hx
  have hy' := A.algebras.monotone hKM hy
  have h₁ := hrep.map_mul M hM y hy' x hx'
  have h₂ := hrep.map_mul M hM x hx' y hy'
  have hy₀ := hloc K' hK (hd.mono_right hLJ) y hy
  change Z.conjStarAlgEquiv.symm (π (y * x)) =
    Z.conjStarAlgEquiv.symm (π y) * Z.conjStarAlgEquiv.symm (π x) at h₁
  change Z.conjStarAlgEquiv.symm (π (x * y)) =
    Z.conjStarAlgEquiv.symm (π x) * Z.conjStarAlgEquiv.symm (π y) at h₂
  rw [hy₀] at h₁ h₂
  rw [← h₁, ← h₂, (A.locality hd y hy x hx).eq]

end Triple

/-! ### The outputs -/

namespace HasFiniteTwoIntervalIndex

/-- The net of the theorem has the properties that the proof uses. In particular two bounded arcs
with a gap have a triple. -/
private theorem isRegular [TopologicalSpace.SeparableSpace H] (hi : A.HasFiniteTwoIntervalIndex)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) : IsRegular A where
  dual := hH
  add := hadd
  inner := hadd.isInnerContinuous hR
  split := hs.hasSpatialSplit A hR hadd hH
  exists_triple hpq hqr hrs := by
    have hd := ProperArc.disjoint_closure_ofIoo hpq hqr hrs
    obtain ⟨E, hE, c, hc, hb⟩ :=
      hi _ _ (ProperArc.isBounded_ofIoo _ _ hpq) (ProperArc.isBounded_ofIoo _ _ hrs) hd
    obtain ⟨s, hsP, hss, -⟩ := hs.exists_isometries A hA (.ofIoo _ _ hpq)
    obtain ⟨m, hm⟩ := hE.exists_basis hc hb (fun n ↦ A.left_le_twoArcAlgebra _ _ (hsP n)) hss
    obtain ⟨W, hW⟩ := hs.hasSpatialSplit A hR hadd hH _ _ hd
    exact ⟨E, m, W, hE, hm, hW⟩

/-- Let `m` be a one-element basis for a normal conditional expectation `E` of the dual algebra of
two bounded arcs `I = (a, b)` and `C = (c, d)`, `b < c`, onto their algebra, and let `W` split the
two arcs. There is a locally normal representation of the net on the bounded arcs that is
`x ↦ W E(m* x m) W*` on `A(I)` and `y ↦ y ⊗ 1` on every bounded arc that misses `I`.
`module: decoupled-representation.representation` -/
theorem exists_decoupledRep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} (hi : A.HasFiniteTwoIntervalIndex)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H} (W : H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (hE : IsNormalExpectation (A.twoArcAlgebra (.ofIoo a b hab) (.ofIoo c d hcd))
      (A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd)) E)
    (hm : IsExpectationBasis (A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd)) E m)
    (hW : ∀ x ∈ A.algebras (.ofIoo a b hab), ∀ y ∈ A.algebras (.ofIoo c d hcd),
      W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y) :
    ∃ π : (H →L[ℂ] H) → (H ⊗̂ H →L[ℂ] H ⊗̂ H), A.IsLocallyNormalRep {J | J.IsBounded} π ∧
      (∀ x ∈ A.algebras (.ofIoo a b hab), π x = W.conjStarAlgEquiv (E (star m * x * m))) ∧
      ∀ K : ProperArc, K.IsBounded → Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a b hab) →
        ∀ y ∈ A.algebras K, π y = HilbertTensor.map y 1 := by
  obtain ⟨π, hπ⟩ := IsTriple.exists_isDecoupled (hi.isRegular hR hH hadd hs hA) hbc ⟨hE, hm, hW⟩
  exact ⟨π, hπ.rep, hπ.inside, hπ.outside⟩

/-- For every bounded arc `L` the representation of `exists_decoupledRep` is unitarily equivalent
to a transportable endomorphism localised in `L`. `module: decoupled-representation.localised` -/
theorem exists_localised {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H]
    {A : CircleNet H} (hi : A.HasFiniteTwoIntervalIndex)
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1)
    {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H} (W : H ≃ₗᵢ[ℂ] H ⊗̂ H)
    (hE : IsNormalExpectation (A.twoArcAlgebra (.ofIoo a b hab) (.ofIoo c d hcd))
      (A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd)) E)
    (hm : IsExpectationBasis (A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd)) E m)
    (hW : ∀ x ∈ A.algebras (.ofIoo a b hab), ∀ y ∈ A.algebras (.ofIoo c d hcd),
      W.conjStarAlgEquiv (x * y) = HilbertTensor.map x y)
    {L : ProperArc} (hL : L.IsBounded) :
    ∃ (η : (H →L[ℂ] H) → (H →L[ℂ] H)) (Z : H ≃ₗᵢ[ℂ] H ⊗̂ H),
      A.IsLocalisedIn η L ∧ A.IsTransportable η ∧
      (∀ x ∈ A.algebras (.ofIoo a b hab),
        Z.conjStarAlgEquiv (η x) = W.conjStarAlgEquiv (E (star m * x * m))) ∧
      ∀ K : ProperArc, K.IsBounded → Disjoint (K : Set (OnePoint ℝ)) (ProperArc.ofIoo a b hab) →
        ∀ y ∈ A.algebras K, Z.conjStarAlgEquiv (η y) = HilbertTensor.map y 1 := by
  have hreg := hi.isRegular hR hH hadd hs hA
  have T : IsTriple A _ _ E m W := ⟨hE, hm, hW⟩
  obtain ⟨π, hπ⟩ := T.exists_isDecoupled hreg hbc
  obtain ⟨Z, hZ⟩ := hπ.exists_isLocalisedIn hreg hbc T hL
  refine ⟨_, Z, hZ, fun L₁ hL₁ ↦ ?_, fun x hx ↦ ?_, fun K hK hd y hy ↦ ?_⟩
  · obtain ⟨Z₁, hZ₁⟩ := hπ.exists_isLocalisedIn hreg hbc T hL₁
    refine ⟨_, _, hZ₁, (Unitary.linearIsometryEquiv.symm (Z.trans Z₁.symm)).2, fun J _ x _ ↦ ?_⟩
    ext ξ
    simp
  · rw [StarAlgEquiv.apply_symm_apply, hπ.inside x hx]
  · rw [StarAlgEquiv.apply_symm_apply, hπ.outside K hK hd y hy]

end HasFiniteTwoIntervalIndex

end CircleNet

end CftAnyons
