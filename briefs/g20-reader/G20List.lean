import G20Main
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Results.Nets.SectorLocalisation
import CftAnyons.Results.Nets.IntertwinerSlices
import CftAnyons.Results.Nets.ArcGeneration
import CftAnyons.Results.Nets.CircleNetConsequences
open ContinuousLinearMap Set
namespace CftAnyons
section defs
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {K K₁ K₂ : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
  [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]

/-- new definition `irreducible-net-representation`: a locally normal family on all proper arcs, on a
nonzero space, with trivial commutant. No covariance, no positivity, no separability, no localisation. -/
structure CircleNet.IsIrreducibleRep (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) :
    Prop where
  nontrivial : Nontrivial K
  family : A.IsLocallyNormalFamily univ π
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1

/-- new definition `equivalent-net-representations` -/
def CircleNet.AreEquivalent (A : CircleNet H) (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁))
    (π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)) : Prop :=
  ∃ V : K₁ ≃ₗᵢ[ℂ] K₂, ∀ I : ProperArc, ∀ a ∈ A.algebras I, ∀ ξ, V (π₁ I a ξ) = π₂ I a (V ξ)

/-- new definition `duality-defect`: `π` violates Haag duality at the arc `I`. -/
def CircleNet.HasDualityDefect (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (I : ProperArc) : Prop :=
  ∃ x : K →L[ℂ] K, (∀ a ∈ A.algebras I.compl, Commute x (π I.compl a)) ∧ ∀ a ∈ A.algebras I, x ≠ π I a
end defs


namespace CircleNet
/-- 3.3: from the bounded arcs to all proper arcs. Uses INNER CONTINUITY and strong additivity. -/
theorem intertwines_all {H K₁ K₂ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R)
    (hadd : A.IsStronglyAdditive) {π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)}
    {π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)} (h₁ : A.IsLocallyNormalFamily univ π₁)
    (h₂ : A.IsLocallyNormalFamily univ π₂) {T : K₁ →L[ℂ] K₂}
    (hT : ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, T ∘L π₁ J a = π₂ J a ∘L T) (I : ProperArc) :
    ∀ a ∈ A.algebras I, T ∘L π₁ I a = π₂ I a ∘L T := by
  have hK (K : ProperArc) (hinf : OnePoint.infty ∉ (K : Set (OnePoint ℝ))) :
      ∀ a ∈ A.algebras K, T ∘L π₁ K a = π₂ K a ∘L T := by
    refine (h₁.rep K trivial).intertwines_of_generating (h₂.rep K trivial) (G := {J | J.CompactlyInside K})
      (fun J hJ ↦ subset_closure.trans hJ) (hadd.isInnerContinuous hR K) fun J hJ a ha ↦ ?_
    have hle : J ≤ K := subset_closure.trans hJ
    rw [← h₁.compatible J trivial K trivial hle a ha, ← h₂.compatible J trivial K trivial hle a ha]
    exact hT J (fun h ↦ hinf (hJ h)) a ha
  refine (h₁.rep I trivial).intertwines_of_generating (h₂.rep I trivial)
    (G := {K | K ≤ I ∧ Disjoint (K : Set (OnePoint ℝ)) {OnePoint.infty}}) (fun K hK ↦ hK.1) ?_
    fun K hK' a ha ↦ ?_
  · rw [hadd.generated_off_finite I (finite_singleton OnePoint.infty), iUnion_subtype]; rfl
  · rw [← h₁.compatible K trivial I trivial hK'.1 a ha, ← h₂.compatible K trivial I trivial hK'.1 a ha]
    exact hK K (disjoint_singleton_right.1 hK'.2) a ha

end CircleNet

/-- module 3 with a defect, from local equivalence `hloc` (module 1). The rest is the statement of the brief. -/
theorem card_sectors_add_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1)
    {I₁ I₂ : ProperArc} (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x)
    {ι : Type*} {K : ι → Type*} [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)]
    [∀ i, CompleteSpace (K i)] {π : ∀ i, ProperArc → (H →L[ℂ] H) → (K i →L[ℂ] K i)}
    (hπ : ∀ i, A.IsIrreducibleRep (π i)) (hne : ∀ i k, A.AreEquivalent (π i) (π k) → i = k)
    (hloc : ∀ i (J : ProperArc), ∃ V : K i ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π i J a ξ) = a (V ξ)) :
    (Finite ι ∧ Nat.card ι * c ≤ 1) ∧
      ((∃ i, A.HasDualityDefect (π i) I₂) → Finite ι ∧ (Nat.card ι + 1) * c ≤ 1) := by
  choose ρ V hρ hρT hV using fun i ↦ (hπ i).family.exists_localised hH hadd (hloc i) I₁ h₁
  have hV' i (J : ProperArc) (hJ : J.IsBounded) (a) (ha : a ∈ A.algebras J) (η : H) :
      (V i).symm (ρ i a η) = π i J a ((V i).symm η) := by
    rw [LinearIsometryEquiv.symm_apply_eq, hV i J hJ a ha, LinearIsometryEquiv.apply_symm_apply]
  have hirr i : ∀ T : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, Commute T (ρ i a)) →
      ∃ z : ℂ, T = z • 1 := by
    intro T hT
    let S : K i →L[ℂ] K i := ((V i).symm : H →L[ℂ] K i) ∘L T ∘L (V i : K i →L[ℂ] H)
    have hS (ξ) : S ξ = (V i).symm (T (V i ξ)) := rfl
    obtain ⟨z, hz⟩ := (hπ i).irreducible S fun I a ha ↦
      CircleNet.intertwines_all hR hadd (hπ i).family (hπ i).family (T := S) (fun J hJ a ha ↦ by
        ext ξ
        have hc : T (ρ i a (V i ξ)) = ρ i a (T (V i ξ)) := DFunLike.congr_fun (hT J hJ a ha).eq _
        change S (π i J a ξ) = π i J a (S ξ)
        rw [hS, hS, hV i J hJ a ha, hc, hV' i J hJ a ha]) I a ha
    refine ⟨z, ContinuousLinearMap.ext fun η ↦ (V i).symm.injective ?_⟩
    have h := DFunLike.congr_fun hz ((V i).symm η)
    rw [hS, LinearIsometryEquiv.apply_symm_apply] at h
    simpa using h
  have hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j) := by
    intro i j hij
    refine CircleNet.areDisjoint_of_irreducible (hρ i).rep (hρ j).rep (hirr i) (hirr j) ?_
    rintro ⟨W, hW⟩
    refine hij (hne i j ⟨((V i).trans W).trans (V j).symm, fun I a ha ξ ↦ ?_⟩)
    let S : K i →L[ℂ] K j := (((V i).trans W).trans (V j).symm : K i ≃ₗᵢ[ℂ] K j)
    have hS (ξ) : S ξ = (V j).symm (W (V i ξ)) := rfl
    refine DFunLike.congr_fun (CircleNet.intertwines_all hR hadd (hπ i).family (hπ j).family (T := S)
      (fun J hJ a ha ↦ ?_) I a ha) ξ
    ext ξ
    change S (π i J a ξ) = π j J a (S ξ)
    rw [hS, hS, hV i J hJ a ha, hW J hJ a ha, hV' j J hJ a ha]
  refine ⟨CircleNet.finite_and_card_mul_le_one hR hH hadd hs h₁ h₂ h₁₂ hE hc hb hρT hd, ?_⟩
  rintro ⟨i₀, x, hx, hxn⟩
  refine CircleNet.card_add_one_mul_le_one hR hH hadd hs hA h₁ h₂ h₁₂ hE hc hb hρT hd i₀ (hirr i₀)
    ⟨(V i₀ : K i₀ →L[ℂ] H) ∘L x ∘L ((V i₀).symm : H →L[ℂ] K i₀), fun J hJ hJ₂ a ha ↦ ?_, fun a ha h ↦ ?_⟩
  · have hle := ProperArc.le_compl_of_disjoint hJ₂
    have hcx := hx a (A.algebras.monotone hle ha)
    rw [← (hπ i₀).family.compatible J trivial _ trivial hle a ha] at hcx
    refine ContinuousLinearMap.ext fun η ↦ ?_
    have h' : x (π i₀ J a ((V i₀).symm η)) = π i₀ J a (x ((V i₀).symm η)) := DFunLike.congr_fun hcx.eq _
    change V i₀ (x ((V i₀).symm (ρ i₀ a η))) = ρ i₀ a (V i₀ (x ((V i₀).symm η)))
    rw [hV' i₀ J hJ a ha, h', hV i₀ J hJ a ha]
  · refine hxn a ha (ContinuousLinearMap.ext fun ξ ↦ (V i₀).injective ?_)
    have h' : V i₀ (x ((V i₀).symm (V i₀ ξ))) = ρ i₀ a (V i₀ ξ) := DFunLike.congr_fun h (V i₀ ξ)
    rw [LinearIsometryEquiv.symm_apply_apply] at h'
    rw [h', hV i₀ I₂ h₂ a ha]

end CftAnyons
#print axioms CftAnyons.CircleNet.intertwines_all
#print axioms CftAnyons.card_sectors_add_one
