/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.TwoCopyTransition
public import CftAnyons.Defs.TwoIntervalIndex
import CftAnyons.ForMathlib.CompressionCommute
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.ArcLifts
import CftAnyons.Results.Nets.CircleNetConsequences
import CftAnyons.Results.Nets.ExpectationBasis
import CftAnyons.Results.Nets.LineIntervalDuality
import CftAnyons.Results.Nets.TensorCommutation
import CftAnyons.Results.Nets.TwoIntervalGrowth.BasisExtension

/-!
# Growth of the two-interval inclusions

In a Haag dual, strongly additive and spatially split net an element of the algebra of two arcs
`P`, `Q` lies in the algebra of two smaller arcs `P₁`, `Q₁` as soon as it commutes with the algebras
of the arcs in `P` off `P₁` and in `Q` off `Q₁`. The two-interval inclusions are irreducible. So the
normal expectation for a pair of bounded arcs extends the one for each smaller pair, and a
one-element basis for the smaller pair is a basis for the larger one.
-/

@[expose] public section

open ContinuousLinearMap Set OnePoint

namespace CftAnyons

/-! ### Arcs -/

namespace ProperArc

/-- An arc that misses the two end points of `P` lies in `P` or misses `P`. -/
private theorem exists_finite_cut (P : ProperArc) :
    ∃ F : Set (OnePoint ℝ), F.Finite ∧ ∀ K : ProperArc, Disjoint (K : Set (OnePoint ℝ)) F →
      K ≤ P ∨ Disjoint (K : Set (OnePoint ℝ)) P := by
  obtain ⟨a, b, hab, hb, rfl⟩ := P.exists_eq_ofTurnIoo
  set P := ofTurnIoo a b hab hb with hP
  refine ⟨circleTurnPoint '' {a, b}, (toFinite _).image _, fun K hK ↦ ?_⟩
  have hsub : (K : Set (OnePoint ℝ)) ⊆ P ∪ (closure (P : Set (OnePoint ℝ)))ᶜ := by
    intro p hp
    by_cases h : p ∈ closure (P : Set (OnePoint ℝ))
    · rw [hP, closure_ofTurnIoo] at h
      obtain ⟨t, ht, rfl⟩ := h
      have hta : t ≠ a := fun h ↦ disjoint_left.1 hK hp ⟨a, by simp, by rw [h]⟩
      have htb : t ≠ b := fun h ↦ disjoint_left.1 hK hp ⟨b, by simp, by rw [h]⟩
      left
      rw [hP, coe_ofTurnIoo]
      exact mem_image_of_mem _ ⟨lt_of_le_of_ne ht.1 hta.symm, lt_of_le_of_ne ht.2 htb⟩
    · exact Or.inr h
  refine (K.isConnected.isPreconnected.subset_or_subset P.isOpen isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) hsub).imp id fun h ↦ ?_
  exact (disjoint_compl_left.mono_right subset_closure).mono_left h

private theorem le_compl_iff {K P : ProperArc} :
    K ≤ P.compl ↔ Disjoint (K : Set (OnePoint ℝ)) P := by
  refine ⟨fun h ↦ P.disjoint_compl.symm.mono_left h, fun h ↦ ?_⟩
  change (K : Set (OnePoint ℝ)) ⊆ P.compl
  rw [coe_compl]
  exact interior_maximal h.subset_compl_right K.isOpen

private theorem ofIoo_le_ofIoo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    ofIoo a b hab ≤ ofIoo c d hcd ↔ c ≤ a ∧ b ≤ d := by
  change (ofIoo a b hab : Set (OnePoint ℝ)) ⊆ ofIoo c d hcd ↔ _
  rw [coe_ofIoo, coe_ofIoo, image_subset_image_iff OnePoint.coe_injective, Ioo_subset_Ioo_iff hab]

private theorem disjoint_ofIoo {a b c d : ℝ} (hab : a < b) (hcd : c < d) :
    Disjoint (ofIoo a b hab : Set (OnePoint ℝ)) (ofIoo c d hcd) ↔ b ≤ c ∨ d ≤ a := by
  rw [coe_ofIoo, coe_ofIoo, disjoint_image_iff OnePoint.coe_injective, Ioo_disjoint_Ioo,
    min_le_iff, le_max_iff, le_max_iff]
  constructor
  · rintro ((h | h) | (h | h))
    exacts [absurd h hab.not_ge, Or.inl h, Or.inr h, absurd h hcd.not_ge]
  · rintro (h | h)
    exacts [Or.inl (Or.inr h), Or.inr (Or.inl h)]

private theorem IsBounded.mono {K L : ProperArc} (hL : L.IsBounded) (h : K ≤ L) : K.IsBounded :=
  fun hK ↦ hL (closure_mono h hK)

end ProperArc

namespace CircleNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {A : CircleNet H}

/-! ### Localisation -/

private theorem mem_twoArcAlgebra_iff {I J : ProperArc} {x : H →L[ℂ] H} :
    x ∈ A.twoArcAlgebra I J ↔ ∀ z, (∀ a ∈ A.algebras I, Commute a z) →
      (∀ b ∈ A.algebras J, Commute b z) → Commute z x := by
  rw [← SetLike.mem_coe, coe_twoArcAlgebra, mem_centralizer_iff]
  refine ⟨fun h z ha hb ↦ h z (mem_centralizer_iff.2 ?_), fun h z hz ↦ ?_⟩
  · rintro a (h | h)
    exacts [ha a h, hb a h]
  · exact h z (fun a ha ↦ hz a (Or.inl ha)) fun b hb ↦ hz b (Or.inr hb)

/-- The algebra of an arc lies in a commutant if the algebras of the smaller arcs off finitely many
points do. -/
private theorem algebras_subset_centralizer (hadd : A.IsStronglyAdditive) (L : ProperArc)
    {F : Set (OnePoint ℝ)} (hF : F.Finite) {T : Set (H →L[ℂ] H)}
    (h : ∀ K : ProperArc, K ≤ L → Disjoint (K : Set (OnePoint ℝ)) F →
      (A.algebras K : Set (H →L[ℂ] H)) ⊆ T.centralizer) :
    (A.algebras L : Set (H →L[ℂ] H)) ⊆ T.centralizer := by
  rw [hadd.generated_off_finite L hF, ← centralizer_centralizer_centralizer T]
  exact centralizer_subset (centralizer_subset (iUnion_subset fun K ↦ h K.1 K.2.1 K.2.2))

/-- If the algebras of the arcs that miss `P` and of the arcs in `P` that miss `P₁` lie in a
commutant, then so does the commutant of the algebra of `P₁`. -/
private theorem commutant_subset_centralizer (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    {P P₁ : ProperArc} {T : Set (H →L[ℂ] H)}
    (h₁ : ∀ K : ProperArc, Disjoint (K : Set (OnePoint ℝ)) P →
      (A.algebras K : Set (H →L[ℂ] H)) ⊆ T.centralizer)
    (h₂ : ∀ K : ProperArc, K ≤ P → Disjoint (K : Set (OnePoint ℝ)) P₁ →
      (A.algebras K : Set (H →L[ℂ] H)) ⊆ T.centralizer) :
    ((A.algebras P₁).commutant : Set (H →L[ℂ] H)) ⊆ T.centralizer := by
  obtain ⟨F, hF, hcut⟩ := P.exists_finite_cut
  rw [← hH P₁]
  refine algebras_subset_centralizer hadd _ hF fun K hK hKF ↦ ?_
  exact (hcut K hKF).elim (fun h ↦ h₂ K h (ProperArc.le_compl_iff.1 hK)) (h₁ K)

/-- An element of the algebra of two arcs `P`, `Q` with disjoint closures that commutes with the
algebras of the arcs in `P` off `P₁` and of the arcs in `Q` off `Q₁` lies in the algebra of `P₁` and
`Q₁`. `module: two-interval-growth.localise` -/
theorem mem_twoArcAlgebra_of_commute {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSpatialSplit) {P P₁ Q Q₁ : ProperArc} (hP : P₁ ≤ P)
    (hQ : Q₁ ≤ Q) (hd : Disjoint (closure (P : Set (OnePoint ℝ))) (closure (Q : Set (OnePoint ℝ))))
    {x : H →L[ℂ] H} (hx : x ∈ A.twoArcAlgebra P Q)
    (hcP : ∀ K : ProperArc, K ≤ P → Disjoint (K : Set (OnePoint ℝ)) P₁ →
      ∀ a ∈ A.algebras K, Commute a x)
    (hcQ : ∀ K : ProperArc, K ≤ Q → Disjoint (K : Set (OnePoint ℝ)) Q₁ →
      ∀ a ∈ A.algebras K, Commute a x) :
    x ∈ A.twoArcAlgebra P₁ Q₁ := by
  obtain ⟨φ, hW⟩ : ∃ φ : (H →L[ℂ] H) ≃⋆ₐ[ℂ] (H ⊗̂ H →L[ℂ] H ⊗̂ H), ∀ a ∈ A.algebras P,
      ∀ b ∈ A.algebras Q, φ (a * b) = HilbertTensor.map a b :=
    let ⟨W, h⟩ := hs P Q hd
    ⟨W.conjStarAlgEquiv, h⟩
  have hφP {a : H →L[ℂ] H} (ha : a ∈ A.algebras P) : φ a = HilbertTensor.map a 1 := by
    simpa using hW a ha 1 (one_mem _)
  have hφQ {b : H →L[ℂ] H} (hb : b ∈ A.algebras Q) : φ b = HilbertTensor.map 1 b := by
    simpa using hW 1 (one_mem _) b hb
  -- an operator that commutes with the images of `A(P)` and `A(Q)` commutes with the image of `x`
  have hcomm {C : H ⊗̂ H →L[ℂ] H ⊗̂ H}
      (h₁ : ∀ a ∈ A.algebras P, Commute (HilbertTensor.map a 1) C)
      (h₂ : ∀ b ∈ A.algebras Q, Commute (HilbertTensor.map 1 b) C) : Commute C (φ x) := by
    obtain ⟨z, rfl⟩ := EquivLike.surjective φ C
    exact (mem_twoArcAlgebra_iff.1 hx z
      (fun a ha ↦ .of_map (EquivLike.injective φ) (by rw [hφP ha]; exact h₁ a ha))
      (fun b hb ↦ .of_map (EquivLike.injective φ) (by rw [hφQ hb]; exact h₂ b hb))).map φ
  have hcross (a b : H →L[ℂ] H) : Commute (HilbertTensor.map a 1) (HilbertTensor.map 1 b) :=
    HilbertTensor.ext_tmul fun ξ η ↦ by simp
  -- the slices of `φ x` in the first and in the second factor
  have hleft : ∀ c ∈ (A.algebras P₁).commutant, Commute (HilbertTensor.map c 1) (φ x) := by
    obtain ⟨T, hT⟩ := exists_mem_centralizer_iff_commute
      (l := (HilbertTensor.tmul (E := H) (F := H)).flip) (Φ := fun c ↦ HilbertTensor.map c 1)
      (by
        convert! HilbertTensor.dense_span_tmul (E := H) (F := H) using 4
        exact funext fun _ ↦ propext exists_comm)
      (fun c η ↦ by ext; simp) (fun c ↦ by simp) (φ x)
    refine fun c hc ↦ (hT c).1 (commutant_subset_centralizer hH hadd (P := P)
      (fun K hK c hc ↦ (hT c).2 (hcomm (fun a ha ↦ ?_) fun b _ ↦ (hcross c b).symm))
      (fun K hKP hK c hc ↦ (hT c).2 ?_) hc)
    · have h := (A.locality hK c hc a ha).symm.eq
      exact HilbertTensor.ext_tmul fun ξ η ↦ by simpa using congr(HilbertTensor.tmul ($h ξ) η)
    · exact hφP (A.algebras.monotone hKP hc) ▸ (hcP K hKP hK c hc).map φ
  have hright : ∀ c ∈ (A.algebras Q₁).commutant, Commute (HilbertTensor.map 1 c) (φ x) := by
    obtain ⟨T, hT⟩ := exists_mem_centralizer_iff_commute
      (l := HilbertTensor.tmul (E := H) (F := H)) (Φ := fun c ↦ HilbertTensor.map 1 c)
      (HilbertTensor.dense_span_tmul (E := H) (F := H))
      (fun c η ↦ by ext; simp) (fun c ↦ by simp) (φ x)
    refine fun c hc ↦ (hT c).1 (commutant_subset_centralizer hH hadd (P := Q)
      (fun K hK c hc ↦ (hT c).2 (hcomm (fun a _ ↦ hcross a c) fun b hb ↦ ?_))
      (fun K hKQ hK c hc ↦ (hT c).2 ?_) hc)
    · have h := (A.locality hK c hc b hb).symm.eq
      exact HilbertTensor.ext_tmul fun ξ η ↦ by simpa using congr(HilbertTensor.tmul ξ ($h η))
    · exact hφQ (A.algebras.monotone hKQ hc) ▸ (hcQ K hKQ hK c hc).map φ
  -- the commutation theorem
  have hmem : φ x ∈ vonNeumannTensor (A.algebras P₁) (A.algebras Q₁) := by
    rw [← (A.algebras P₁).commutant_commutant, ← (A.algebras Q₁).commutant_commutant,
      ← commutant_vonNeumannTensor, VonNeumannAlgebra.mem_commutant_iff]
    exact fun g hg ↦ (mem_vonNeumannTensor_iff.1 hg (φ x) hleft hright).symm.eq
  refine mem_twoArcAlgebra_iff.2 fun z hz₁ hz₂ ↦ ?_
  exact .of_map (EquivLike.injective φ) <| mem_vonNeumannTensor_iff.1 hmem (φ z)
    (fun a ha ↦ hφP (A.algebras.monotone hP ha) ▸ (hz₁ a ha).map φ)
    (fun b hb ↦ hφQ (A.algebras.monotone hQ hb) ▸ (hz₂ b hb).map φ)

/-! ### Irreducibility -/

/-- The inclusion of the algebra of two arcs in their dual algebra is irreducible: only the scalars
of the dual algebra commute with the algebra of the two arcs.
`module: two-interval-growth.irreducible` -/
theorem eq_smul_one_of_mem_twoArcDual {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) (hs : A.HasSpatialSplit)
    {I₁ I₂ : ProperArc} {x : H →L[ℂ] H} (hx : x ∈ A.twoArcDual I₁ I₂)
    (hc : ∀ b ∈ A.twoArcAlgebra I₁ I₂, Commute x b) : ∃ z : ℂ, x = z • 1 := by
  obtain ⟨F₁, hF₁, hcut₁⟩ := I₁.exists_finite_cut
  obtain ⟨F₂, hF₂, hcut₂⟩ := I₂.exists_finite_cut
  have hx' : x ∈ Set.centralizer (⋃ (c : ℝ) (d : ℝ) (hcd : c < d),
      (A.algebras (ProperArc.ofIoo c d hcd) : Set (H →L[ℂ] H))) := by
    refine mem_centralizer_iff.2 fun a ha ↦ ?_
    simp only [mem_iUnion] at ha
    obtain ⟨p, q, hpq, ha⟩ := ha
    refine (algebras_subset_centralizer hadd _ (hF₁.union hF₂) (T := {x})
      (fun K hK hKF ↦ ?_) ha x rfl).symm
    rintro a ha _ rfl
    rw [disjoint_union_right] at hKF
    rcases hcut₁ K hKF.1 with h₁ | h₁
    · exact hc a (A.left_le_twoArcAlgebra I₁ I₂ (A.algebras.monotone h₁ ha))
    rcases hcut₂ K hKF.2 with h₂ | h₂
    · exact hc a (A.right_le_twoArcAlgebra I₁ I₂ (A.algebras.monotone h₂ ha))
    exact (mem_twoArcDual_iff.1 hx K ((ProperArc.isBounded_ofIoo p q hpq).mono hK) h₁ h₂ a
      ha).symm
  obtain ⟨z, hz⟩ := A.line_irreducible (hs.isIrreducible hH) hadd hin hx'
  exact ⟨z, hz.symm⟩

/-! ### Growth -/

/-- For four real points the dual algebra of the two outer intervals is the commutant of the
algebras of the two gaps, one of which contains the point at infinity. -/
private theorem mem_twoArcDual_ofIoo_iff (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) {a b c d : ℝ} (hab : a < b) (hbc : b < c) (hcd : c < d)
    {x : H →L[ℂ] H} :
    x ∈ A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd) ↔
      (∀ z ∈ A.algebras (.ofIoo b c hbc), Commute z x) ∧
        ∀ z ∈ A.algebras (ProperArc.ofIoo a d (hab.trans (hbc.trans hcd))).compl, Commute z x := by
  have had := hab.trans (hbc.trans hcd)
  refine ⟨fun hx ↦ ⟨?_, fun z hz ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ mem_twoArcDual_iff.2 fun K hK hK₁ hK₂ ↦ ?_⟩
  · exact mem_twoArcDual_iff.1 hx _ (ProperArc.isBounded_ofIoo b c hbc)
      ((ProperArc.disjoint_ofIoo _ _).2 (Or.inr le_rfl))
      ((ProperArc.disjoint_ofIoo _ _).2 (Or.inl le_rfl))
  · rw [hH, ← SetLike.mem_coe, VonNeumannAlgebra.coe_commutant,
      A.commutant_ofIoo_eq_line hH hadd hin a d had] at hz
    refine (hz x (mem_centralizer_iff.2 fun g hg ↦ ?_)).symm
    simp only [mem_iUnion] at hg
    obtain ⟨p, q, hpq, hd, hg⟩ := hg
    have h : q ≤ a ∨ d ≤ p := by
      refine (ProperArc.disjoint_ofIoo hpq had).1 ?_
      rwa [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo, disjoint_image_iff OnePoint.coe_injective]
    exact mem_twoArcDual_iff.1 hx _ (ProperArc.isBounded_ofIoo p q hpq)
      ((ProperArc.disjoint_ofIoo _ _).2 (h.imp id fun h ↦ (hbc.trans hcd).le.trans h))
      ((ProperArc.disjoint_ofIoo _ _).2 (h.imp (fun h ↦ h.trans (hab.trans hbc).le) id)) g hg
  · obtain ⟨p, q, hpq, rfl⟩ := hK.eq_ofIoo
    rw [ProperArc.disjoint_ofIoo] at hK₁ hK₂
    by_cases h : q ≤ a ∨ d ≤ p
    · exact fun z hz ↦ h₂ z (A.algebras.monotone
        (ProperArc.le_compl_iff.2 ((ProperArc.disjoint_ofIoo hpq had).2 h)) hz)
    · rw [not_or] at h
      exact fun z hz ↦ h₁ z (A.algebras.monotone ((ProperArc.ofIoo_le_ofIoo hpq hbc).2
        ⟨hK₁.resolve_left h.1, hK₂.resolve_right h.2⟩) hz)

private theorem twoArcDual_comm (I C : ProperArc) : A.twoArcDual I C = A.twoArcDual C I :=
  VonNeumannAlgebra.ext fun x ↦ by
    simp only [mem_twoArcDual_iff]
    exact ⟨fun h K hK h₁ h₂ ↦ h K hK h₂ h₁, fun h K hK h₁ h₂ ↦ h K hK h₂ h₁⟩

/-- The arcs in the strips that the larger pair `J`, `D` adds to the smaller pair `I`, `C`. -/
private abbrev strips (I C J D : ProperArc) : Set ProperArc :=
  {K | K ≤ J ∧ Disjoint (K : Set (OnePoint ℝ)) I ∨ K ≤ D ∧ Disjoint (K : Set (OnePoint ℝ)) C}

/-- The dual algebra of the larger pair is generated by that of the smaller pair and by the algebras
of the strips, for `J` to the left of `D`. -/
private theorem commute_twoArcDual_of_lt (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) (hs : A.HasSpatialSplit) {a b c d a₁ b₁ c₁ d₁ : ℝ}
    (hab : a < b) (hcd : c < d) (hab₁ : a₁ < b₁) (hcd₁ : c₁ < d₁) (haa : a₁ ≤ a) (hbb : b ≤ b₁)
    (hcc : c₁ ≤ c) (hdd : d ≤ d₁) (hbc : b₁ < c₁) {y : H →L[ℂ] H}
    (hy : ∀ z ∈ A.twoArcDual (.ofIoo a b hab) (.ofIoo c d hcd), Commute z y)
    (hR : ∀ K ∈ strips (.ofIoo a b hab) (.ofIoo c d hcd) (.ofIoo a₁ b₁ hab₁) (.ofIoo c₁ d₁ hcd₁),
      ∀ k ∈ A.algebras K, Commute k y) {x : H →L[ℂ] H}
    (hx : x ∈ A.twoArcDual (.ofIoo a₁ b₁ hab₁) (.ofIoo c₁ d₁ hcd₁)) : Commute x y := by
  have hbc₀ : b < c := by linarith
  have had : a < d := by linarith
  have had₁ : a₁ < d₁ := by linarith
  let G := (ProperArc.ofIoo a d had).compl
  let G₁ := (ProperArc.ofIoo a₁ d₁ had₁).compl
  have hG : G₁ ≤ G := ProperArc.le_compl_iff.2 <|
    (ProperArc.disjoint_compl _).symm.mono_right ((ProperArc.ofIoo_le_ofIoo had had₁).2 ⟨haa, hdd⟩)
  have hmem : y ∈ A.twoArcAlgebra (.ofIoo b c hbc₀) G := mem_twoArcAlgebra_iff.2 fun z h₁ h₂ ↦
    hy z ((mem_twoArcDual_ofIoo_iff hH hadd hin hab hbc₀ hcd).2 ⟨h₁, h₂⟩)
  have hclos : Disjoint (closure (ProperArc.ofIoo b c hbc₀ : Set (OnePoint ℝ)))
      (closure (G : Set (OnePoint ℝ))) := by
    have h₁ : closure (ProperArc.ofIoo b c hbc₀ : Set (OnePoint ℝ)) ⊆ ProperArc.ofIoo a d had := by
      rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo]
      refine ((isCompact_Icc.image OnePoint.continuous_coe).isClosed.closure_subset_iff.2
        (image_mono Ioo_subset_Icc_self)).trans (image_mono ?_)
      exact fun t ht ↦ ⟨hab.trans_le ht.1, ht.2.trans_lt hcd⟩
    have h₂ : closure (G : Set (OnePoint ℝ)) ⊆ (ProperArc.ofIoo a d had : Set (OnePoint ℝ))ᶜ :=
      closure_minimal (ProperArc.disjoint_compl _).symm.subset_compl_right
        (ProperArc.isOpen _).isClosed_compl
    exact disjoint_compl_right.mono h₁ h₂
  have hloc : y ∈ A.twoArcAlgebra (.ofIoo b₁ c₁ hbc) G₁ := by
    refine mem_twoArcAlgebra_of_commute hH hadd hs
      ((ProperArc.ofIoo_le_ofIoo hbc hbc₀).2 ⟨hbb, hcc⟩) hG hclos hmem (fun K hK hd ↦ hR K ?_)
      (fun K hK hd ↦ hR K ?_)
    · obtain ⟨p, q, hpq, rfl⟩ := ((ProperArc.isBounded_ofIoo b c hbc₀).mono hK).eq_ofIoo
      simp only [mem_ofPred_eq, ProperArc.ofIoo_le_ofIoo, ProperArc.disjoint_ofIoo] at hK hd ⊢
      rcases hd with h | h
      · exact Or.inl ⟨⟨by linarith, h⟩, Or.inr hK.1⟩
      · exact Or.inr ⟨⟨h, by linarith⟩, Or.inl hK.2⟩
    · have hK₁ : K ≤ ProperArc.ofIoo a₁ d₁ had₁ := by
        rw [← ProperArc.compl_compl (ProperArc.ofIoo a₁ d₁ had₁)]
        exact ProperArc.le_compl_iff.2 hd
      obtain ⟨p, q, hpq, rfl⟩ := ((ProperArc.isBounded_ofIoo a₁ d₁ had₁).mono hK₁).eq_ofIoo
      rw [ProperArc.le_compl_iff] at hK
      simp only [mem_ofPred_eq, ProperArc.ofIoo_le_ofIoo, ProperArc.disjoint_ofIoo] at hK hK₁ ⊢
      rcases hK with h | h
      · exact Or.inl ⟨⟨hK₁.1, by linarith⟩, Or.inl h⟩
      · exact Or.inr ⟨⟨by linarith, hK₁.2⟩, Or.inr h⟩
  obtain ⟨h₁, h₂⟩ := (mem_twoArcDual_ofIoo_iff hH hadd hin hab₁ hbc hcd₁).1 hx
  exact mem_twoArcAlgebra_iff.1 hloc x h₁ h₂

/-- The dual algebra of the larger pair is generated by that of the smaller pair and by the algebras
of the strips. -/
private theorem commute_twoArcDual (hH : A.IsHaagDual) (hadd : A.IsStronglyAdditive)
    (hin : A.IsInnerContinuous) (hs : A.HasSpatialSplit) {I C J D : ProperArc} (hJ : J.IsBounded)
    (hD : D.IsBounded) (hIJ : I ≤ J) (hCD : C ≤ D)
    (hd : Disjoint (closure (J : Set (OnePoint ℝ))) (closure (D : Set (OnePoint ℝ))))
    {y : H →L[ℂ] H} (hy : ∀ z ∈ A.twoArcDual I C, Commute z y)
    (hR : ∀ K ∈ strips I C J D, ∀ k ∈ A.algebras K, Commute k y) {x : H →L[ℂ] H}
    (hx : x ∈ A.twoArcDual J D) : Commute x y := by
  obtain ⟨a, b, hab, rfl⟩ := (hJ.mono hIJ).eq_ofIoo
  obtain ⟨c, d, hcd, rfl⟩ := (hD.mono hCD).eq_ofIoo
  obtain ⟨a₁, b₁, hab₁, rfl⟩ := hJ.eq_ofIoo
  obtain ⟨c₁, d₁, hcd₁, rfl⟩ := hD.eq_ofIoo
  have hI := (ProperArc.ofIoo_le_ofIoo _ _).1 hIJ
  have hC := (ProperArc.ofIoo_le_ofIoo _ _).1 hCD
  have hclos {p q : ℝ} (hpq : p < q) {t : ℝ} (ht : t ∈ Icc p q) :
      (t : OnePoint ℝ) ∈ closure (ProperArc.ofIoo p q hpq : Set (OnePoint ℝ)) := by
    rw [ProperArc.coe_ofIoo]
    rw [← closure_Ioo hpq.ne] at ht
    exact image_closure_subset_closure_image OnePoint.continuous_coe (mem_image_of_mem _ ht)
  have hsep : b₁ < c₁ ∨ d₁ < a₁ := by
    by_contra! h
    refine disjoint_left.1 hd (hclos hab₁ (t := max a₁ c₁) ⟨le_max_left _ _, ?_⟩)
      (hclos hcd₁ ⟨le_max_right _ _, ?_⟩)
    exacts [max_le hab₁.le h.1, max_le h.2 hcd₁.le]
  rcases hsep with h | h
  · exact commute_twoArcDual_of_lt hH hadd hin hs hab hcd hab₁ hcd₁ hI.1 hI.2 hC.1 hC.2 h hy hR hx
  · rw [twoArcDual_comm] at hy hx
    exact commute_twoArcDual_of_lt hH hadd hin hs hcd hab hcd₁ hab₁ hC.1 hC.2 hI.1 hI.2 h hy
      (fun K hK ↦ hR K hK.symm) hx

/-- Let `I ⊆ J` and `C ⊆ D` be arcs, `J` and `D` bounded with disjoint closures. The normal
expectation `E'` of the larger two-interval inclusion extends the expectation `E` of the smaller
one, and a one-element basis for `E` is one for `E'`. `module: two-interval-growth.growth` -/
theorem expectation_eqOn_of_le {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {A : CircleNet H} (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hin : A.IsInnerContinuous) (hs : A.HasSpatialSplit)
    {I C J D : ProperArc} (hJ : J.IsBounded) (hD : D.IsBounded) (hIJ : I ≤ J) (hCD : C ≤ D)
    (hd : Disjoint (closure (J : Set (OnePoint ℝ))) (closure (D : Set (OnePoint ℝ))))
    {E E' : (H →L[ℂ] H) → (H →L[ℂ] H)} {m : H →L[ℂ] H}
    (hE : IsNormalExpectation (A.twoArcAlgebra I C) (A.twoArcDual I C) E)
    (hm : IsExpectationBasis (A.twoArcDual I C) E m)
    (hE' : IsNormalExpectation (A.twoArcAlgebra J D) (A.twoArcDual J D) E') :
    A.twoArcDual I C ≤ A.twoArcDual J D ∧ EqOn E' E (A.twoArcDual I C) ∧
      IsExpectationBasis (A.twoArcDual J D) E' m := by
  have hdual : A.twoArcDual I C ≤ A.twoArcDual J D := fun x hx ↦ mem_twoArcDual_iff.2
    fun K hK h₁ h₂ ↦ mem_twoArcDual_iff.1 hx K hK (h₁.mono_right hIJ) (h₂.mono_right hCD)
  have halg : A.twoArcAlgebra I C ≤ A.twoArcAlgebra J D := fun x hx ↦ mem_twoArcAlgebra_iff.2
    fun z h₁ h₂ ↦ mem_twoArcAlgebra_iff.1 hx z (fun a ha ↦ h₁ a (A.algebras.monotone hIJ ha))
      fun b hb ↦ h₂ b (A.algebras.monotone hCD hb)
  have hJD : Disjoint (J : Set (OnePoint ℝ)) D := hd.mono subset_closure subset_closure
  -- the algebras of the strips lie in the larger algebra and commute with the smaller dual
  have hstrip {K : ProperArc} (hK : K ∈ strips I C J D) :
      (A.algebras K ≤ A.twoArcAlgebra J D) ∧
        ∀ k ∈ A.algebras K, ∀ z ∈ A.twoArcDual I C, Commute k z := by
    rcases hK with ⟨hK, h⟩ | ⟨hK, h⟩
    · exact ⟨(A.algebras.monotone hK).trans (A.left_le_twoArcAlgebra J D), fun k hk z hz ↦
        mem_twoArcDual_iff.1 hz K (hJ.mono hK) h (hJD.mono hK hCD) k hk⟩
    · exact ⟨(A.algebras.monotone hK).trans (A.right_le_twoArcAlgebra J D), fun k hk z hz ↦
        mem_twoArcDual_iff.1 hz K (hD.mono hK) (hJD.symm.mono hK hIJ) h k hk⟩
  have hcomm {x : H →L[ℂ] H} (hx : x ∈ A.twoArcDual I C) {K : ProperArc}
      (hK : K ∈ strips I C J D) {k : H →L[ℂ] H} (hk : k ∈ A.algebras K) : Commute k (E' x) := by
    have hkN := (hstrip hK).1 hk
    have h₁ := hE'.bimodule k hkN x (hdual hx) 1 (one_mem _)
    have h₂ := hE'.bimodule 1 (one_mem _) x (hdual hx) k hkN
    rw [mul_one, mul_one] at h₁
    rw [one_mul, one_mul] at h₂
    rw [commute_iff_eq, ← h₁, ← h₂, ((hstrip hK).2 k hk x hx).eq]
  have hres : IsNormalExpectation (A.twoArcAlgebra I C) (A.twoArcDual I C) E' :=
    { le := hE.le
      mem := fun x hx ↦ mem_twoArcAlgebra_of_commute hH hadd hs hIJ hCD hd
        (hE'.mem x (hdual hx)) (fun K hK h k hk ↦ hcomm hx (Or.inl ⟨hK, h⟩) hk)
        fun K hK h k hk ↦ hcomm hx (Or.inr ⟨hK, h⟩) hk
      map_add := fun x hx y hy ↦ hE'.map_add x (hdual hx) y (hdual hy)
      map_smul := fun z x hx ↦ hE'.map_smul z x (hdual hx)
      map_star := fun x hx ↦ hE'.map_star x (hdual hx)
      nonneg := fun x hx ↦ hE'.nonneg x (hdual hx)
      of_mem := fun b hb ↦ hE'.of_mem b (halg hb)
      bimodule := fun b hb x hx c hc ↦ hE'.bimodule b (halg hb) x (hdual hx) c (halg hc)
      normal := hE'.normal.mono hdual }
  have heq : EqOn E' E (A.twoArcDual I C) :=
    hE.eqOn_of_basis hm (fun x hx h ↦ eq_smul_one_of_mem_twoArcDual hH hadd hin hs hx h) hres
  refine ⟨hdual, heq,
    hm.of_eqOn (S := ⋃ K ∈ strips I C J D, A.algebras K) hE' hdual heq ?_ ?_ ?_ ?_⟩
  · exact iUnion₂_subset fun K hK ↦ (hstrip hK).1
  · simp only [mem_iUnion]
    rintro k ⟨K, hK, hk⟩
    exact ⟨K, hK, star_mem hk⟩
  · simp only [mem_iUnion]
    rintro k ⟨K, hK, hk⟩
    exact (hstrip hK).2 k hk
  · exact fun y hy hS x hx ↦ commute_twoArcDual hH hadd hin hs hJ hD hIJ hCD hd hy
      (fun K hK k hk ↦ hS k (mem_iUnion₂.2 ⟨K, hK, hk⟩)) hx

end CircleNet

end CftAnyons
