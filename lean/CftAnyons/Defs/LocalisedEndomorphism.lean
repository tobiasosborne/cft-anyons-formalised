/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BoundedArc
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.NormalMap
import Mathlib.Analysis.CStarAlgebra.ContinuousLinearMap
import Mathlib.Analysis.CStarAlgebra.Spectrum

/-! # Locally normal representations and localised endomorphisms of a circle net -/

@[expose] public section

open Set Filter OnePoint Topology

namespace CftAnyons
namespace CircleNet

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `π` is a locally normal representation of the net `A` on the arcs of `S`: on each `A(I)`,
`I ∈ S`, it is a unital `*`-homomorphism into `B(K)` that is continuous for the strong operator
topologies on bounded subsets. A single map models the compatible local representations on
directed families such as the bounded arcs. Do not use this predicate for the family of all
proper arcs. `db: locally-normal-representation` -/
structure IsLocallyNormalRep (A : CircleNet H) (S : Set ProperArc)
    (π : (H →L[ℂ] H) → (K →L[ℂ] K)) : Prop where
  /-- The representation is unital. `db: locally-normal-representation` -/
  map_one : π 1 = 1
  /-- The representation preserves addition on each local algebra in the family.
  `db: locally-normal-representation` -/
  map_add : ∀ I ∈ S, ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras I, π (a + b) = π a + π b
  /-- The representation preserves complex scalar multiplication on each local algebra.
  `db: locally-normal-representation` -/
  map_smul : ∀ I ∈ S, ∀ (z : ℂ), ∀ a ∈ A.algebras I, π (z • a) = z • π a
  /-- The representation preserves multiplication on each local algebra in the family.
  `db: locally-normal-representation` -/
  map_mul : ∀ I ∈ S, ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras I, π (a * b) = π a * π b
  /-- The representation preserves adjoints on each local algebra in the family.
  `db: locally-normal-representation` -/
  map_star : ∀ I ∈ S, ∀ a ∈ A.algebras I, π (star a) = star (π a)
  /-- The representation is normal on each local algebra in the family.
  `db: locally-normal-representation` -/
  normal : ∀ I ∈ S, IsNormalOn (A.algebras I : Set (H →L[ℂ] H)) π

/-- `ρ` is a localised endomorphism of the line restriction of `A`, localised in the bounded arc
`I`: a locally normal representation of the line restriction on the vacuum space that is the
identity on the algebras of bounded arcs disjoint from `I` and maps the algebra of every bounded
arc containing `I` into itself. `db: localised-endomorphism` -/
structure IsLocalisedIn (A : CircleNet H) (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) (I : ProperArc) :
    Prop where
  /-- The localisation arc is bounded. `db: localised-endomorphism` -/
  bounded : I.IsBounded
  /-- The map represents the line restriction on the vacuum space. `db: localised-endomorphism` -/
  rep : A.IsLocallyNormalRep {J | J.IsBounded} ρ
  /-- The map fixes the algebra of every bounded arc disjoint from the localisation.
  `db: localised-endomorphism` -/
  localised : ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
    ∀ a ∈ A.algebras J, ρ a = a
  /-- The map preserves the algebra of every bounded superarc of the localisation.
  `db: localised-endomorphism` -/
  endo : ∀ J : ProperArc, J.IsBounded → I ≤ J → ∀ a ∈ A.algebras J, ρ a ∈ A.algebras J

/-- `ρ` is transportable: for every bounded arc `L` there are an endomorphism `ρ'` localised in
`L` and a unitary `u` with `u ρ(a) = ρ'(a) u` on the line restriction.
`db: transportable-endomorphism` -/
def IsTransportable (A : CircleNet H) (ρ : (H →L[ℂ] H) → (H →L[ℂ] H)) : Prop :=
  ∀ L : ProperArc, L.IsBounded → ∃ (ρ' : (H →L[ℂ] H) → (H →L[ℂ] H)) (u : H →L[ℂ] H),
    A.IsLocalisedIn ρ' L ∧ u ∈ unitary (H →L[ℂ] H) ∧
      ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, u * ρ a = ρ' a * u

/-- The identity is locally normal on every family of arcs.
`db: locally-normal-representation` -/
theorem isLocallyNormalRep_id (A : CircleNet H) (S : Set ProperArc) :
    A.IsLocallyNormalRep S id where
  map_one := rfl
  map_add := by intros; rfl
  map_smul := by intros; rfl
  map_mul := by intros; rfl
  map_star := by intros; rfl
  normal := fun _ _ ↦ IsNormalOn.id _

/-- The identity is localised in every bounded arc. `db: localised-endomorphism` -/
theorem isLocalisedIn_id (A : CircleNet H) (I : ProperArc) (hI : I.IsBounded) :
    A.IsLocalisedIn id I where
  bounded := hI
  rep := isLocallyNormalRep_id A _
  localised := fun _ _ _ _ _ ↦ rfl
  endo := fun _ _ _ _ ha ↦ ha

/-- The identity is transportable using the identity unitary.
`db: transportable-endomorphism` -/
theorem isTransportable_id (A : CircleNet H) : A.IsTransportable id := by
  intro L hL
  exact ⟨id, 1, isLocalisedIn_id A L hL, one_mem _, by intros; simp⟩

/-- The value of a transportable endomorphism on a bounded arc is a unitary conjugate, by one
unitary for the arc. `db: transportable-endomorphism` -/
theorem IsTransportable.exists_unitary_of_bounded {A : CircleNet H} {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (h : A.IsTransportable ρ) (a b : ℝ) (hab : a < b) :
    ∃ u ∈ unitary (H →L[ℂ] H), ∀ T ∈ A.algebras (ProperArc.ofIoo a b hab),
      u * ρ T * star u = T := by
  have hL : b + 1 < b + 2 := by linarith
  obtain ⟨ρ', u, hρ', hu, hi⟩ := h (.ofIoo (b + 1) (b + 2) hL) (ProperArc.isBounded_ofIoo _ _ _)
  refine ⟨u, hu, fun T hT ↦ ?_⟩
  have hd : Disjoint (ProperArc.ofIoo a b hab : Set (OnePoint ℝ))
      (ProperArc.ofIoo (b + 1) (b + 2) hL) := by
    rw [ProperArc.coe_ofIoo, ProperArc.coe_ofIoo,
      disjoint_image_iff OnePoint.coe_injective, Set.disjoint_left]
    exact fun y hy hy' ↦ by linarith [hy.2, hy'.1]
  rw [hi _ (ProperArc.isBounded_ofIoo a b hab) T hT,
    hρ'.localised _ (ProperArc.isBounded_ofIoo a b hab) hd T hT, mul_assoc,
    Unitary.mul_star_self_of_mem hu, mul_one]

/-- A localised map preserves the union of the bounded local algebras.
`db: localised-endomorphism` -/
theorem localised_mapsTo (A : CircleNet H)
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I : ProperArc} (hρ : A.IsLocalisedIn ρ I) :
    Set.MapsTo ρ
      (⋃ J : ProperArc, ⋃ _ : J.IsBounded, (A.algebras J : Set (H →L[ℂ] H)))
      (⋃ J : ProperArc, ⋃ _ : J.IsBounded, (A.algebras J : Set (H →L[ℂ] H))) := by
  intro a ha
  simp only [Set.mem_iUnion] at ha ⊢
  obtain ⟨J, hJ, ha⟩ := ha
  obtain ⟨L, hL, hIL, hJL⟩ := ProperArc.exists_bounded_superarc hρ.bounded hJ
  exact ⟨L, hL, hρ.endo L hL hIL a (A.algebras.monotone hJL ha)⟩

/-- A locally normal representation restricts to any smaller family of arcs.
`db: locally-normal-representation` -/
theorem IsLocallyNormalRep.mono {A : CircleNet H} {S T : Set ProperArc}
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalRep T π) (hST : S ⊆ T) :
    A.IsLocallyNormalRep S π where
  map_one := hπ.map_one
  map_add := fun _ hI ↦ hπ.map_add _ (hST hI)
  map_smul := fun _ hI ↦ hπ.map_smul _ (hST hI)
  map_mul := fun _ hI ↦ hπ.map_mul _ (hST hI)
  map_star := fun _ hI ↦ hπ.map_star _ (hST hI)
  normal := fun _ hI ↦ hπ.normal _ (hST hI)

/-- A representation carries bounded strong convergence in one local algebra to strong
convergence. `db: locally-normal-representation` -/
theorem locallyNormal_tendsto_apply
    {α : Type*} {l : Filter α} {A : CircleNet H} {U : Set ProperArc}
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalRep U π)
    {I : ProperArc} (hI : I ∈ U) {r : ℝ} {a : α → H →L[ℂ] H} {b : H →L[ℂ] H}
    (ha : ∀ᶠ i in l, a i ∈ A.algebras I ∧ ‖a i‖ ≤ r)
    (hb : b ∈ A.algebras I ∧ ‖b‖ ≤ r)
    (h : ∀ ξ : H, Tendsto (fun i ↦ a i ξ) l (𝓝 (b ξ))) (ξ : K) :
    Tendsto (fun i ↦ π (a i) ξ) l (𝓝 (π b ξ)) :=
  (hπ.normal I hI).tendsto_apply ha hb h ξ

/-- A localised endomorphism is localised in every bounded superarc.
`db: localised-endomorphism` -/
theorem IsLocalisedIn.mono {A : CircleNet H}
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I J : ProperArc}
    (hρ : A.IsLocalisedIn ρ I) (hIJ : I ≤ J) (hJ : J.IsBounded) :
    A.IsLocalisedIn ρ J where
  bounded := hJ
  rep := hρ.rep
  localised := fun K hK hd ↦ hρ.localised K hK (hd.mono_right hIJ)
  endo := fun K hK hJK ↦ hρ.endo K hK (hIJ.trans hJK)

private theorem norm_apply_le {A : CircleNet H} {S : Set ProperArc}
    {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalRep S π)
    {J : ProperArc} (hJ : J ∈ S) {a : H →L[ℂ] H} (ha : a ∈ A.algebras J) : ‖π a‖ ≤ ‖a‖ := by
  let M := (A.algebras J).toStarSubalgebra
  have hclosed : IsClosed (M : Set (H →L[ℂ] H)) := by
    change IsClosed (A.algebras J : Set (H →L[ℂ] H))
    rw [← (A.algebras J).centralizer_centralizer]
    exact Set.isClosed_centralizer _
  let _ : CStarAlgebra M := StarSubalgebra.cstarAlgebra M (h_closed := hclosed)
  let f : M →⋆ₐ[ℂ] (K →L[ℂ] K) :=
    { toFun := fun x ↦ π x
      map_one' := hπ.map_one
      map_zero' := by simpa using hπ.map_smul J hJ 0 1 (one_mem _)
      map_add' := fun x y ↦ hπ.map_add J hJ x x.property y y.property
      map_mul' := fun x y ↦ hπ.map_mul J hJ x x.property y y.property
      commutes' := fun z ↦ by
        change π (z • 1) = algebraMap ℂ (K →L[ℂ] K) z
        rw [hπ.map_smul J hJ z 1 (one_mem _), hπ.map_one, Algebra.algebraMap_eq_smul_one]
      map_star' := fun x ↦ hπ.map_star J hJ x x.property }
  exact NonUnitalStarAlgHom.norm_apply_le f (⟨a, ha⟩ : M)

private theorem comp_rep {A : CircleNet H}
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} {L : ProperArc}
    (hρ : A.IsLocalisedIn ρ L) (hσ : A.IsLocalisedIn σ L) :
    A.IsLocallyNormalRep {J | J.IsBounded} (ρ ∘ σ) := by
  have hull (J : ProperArc) (hJ : J.IsBounded) :
      ∃ U : ProperArc, U.IsBounded ∧ L ≤ U ∧ J ≤ U :=
    ProperArc.exists_bounded_superarc hρ.bounded hJ
  refine ⟨by simp only [Function.comp_apply, hσ.rep.map_one, hρ.rep.map_one], ?_, ?_, ?_, ?_, ?_⟩
  · intro J hJ a ha b hb
    obtain ⟨U, hU, hLU, hJU⟩ := hull J hJ
    have ha' := hσ.endo U hU hLU a (A.algebras.monotone hJU ha)
    have hb' := hσ.endo U hU hLU b (A.algebras.monotone hJU hb)
    simp only [Function.comp_apply, hσ.rep.map_add J hJ a ha b hb,
      hρ.rep.map_add U hU _ ha' _ hb']
  · intro J hJ z a ha
    obtain ⟨U, hU, hLU, hJU⟩ := hull J hJ
    have ha' := hσ.endo U hU hLU a (A.algebras.monotone hJU ha)
    simp only [Function.comp_apply, hσ.rep.map_smul J hJ z a ha, hρ.rep.map_smul U hU z _ ha']
  · intro J hJ a ha b hb
    obtain ⟨U, hU, hLU, hJU⟩ := hull J hJ
    have ha' := hσ.endo U hU hLU a (A.algebras.monotone hJU ha)
    have hb' := hσ.endo U hU hLU b (A.algebras.monotone hJU hb)
    simp only [Function.comp_apply, hσ.rep.map_mul J hJ a ha b hb,
      hρ.rep.map_mul U hU _ ha' _ hb']
  · intro J hJ a ha
    obtain ⟨U, hU, hLU, hJU⟩ := hull J hJ
    have ha' := hσ.endo U hU hLU a (A.algebras.monotone hJU ha)
    simp only [Function.comp_apply, hσ.rep.map_star J hJ a ha, hρ.rep.map_star U hU _ ha']
  · intro J hJ
    obtain ⟨U, hU, hLU, hJU⟩ := hull J hJ
    refine ((hρ.rep.normal U hU).comp (hσ.rep.normal U hU) ?_).mono (A.algebras.monotone hJU)
    exact fun r ↦ ⟨r, fun a ha har ↦
      ⟨hσ.endo U hU hLU a ha, (norm_apply_le hσ.rep hU ha).trans har⟩⟩

/-- The composite of two localised endomorphisms is localised in every bounded arc containing
both localisations. `db: localised-endomorphism` -/
theorem IsLocalisedIn.comp {A : CircleNet H}
    {ρ σ : (H →L[ℂ] H) → (H →L[ℂ] H)} {I J L : ProperArc}
    (hρ : A.IsLocalisedIn ρ I) (hσ : A.IsLocalisedIn σ J)
    (hIL : I ≤ L) (hJL : J ≤ L) (hL : L.IsBounded) :
    A.IsLocalisedIn (ρ ∘ σ) L := by
  have hρ' := hρ.mono hIL hL
  have hσ' := hσ.mono hJL hL
  refine ⟨hL, comp_rep hρ' hσ', ?_, ?_⟩
  · intro U hU hd a ha
    simp only [Function.comp_apply, hσ'.localised U hU hd a ha, hρ'.localised U hU hd a ha]
  · exact fun U hU hLU a ha ↦ hρ'.endo U hU hLU _ (hσ'.endo U hU hLU a ha)

end CircleNet
end CftAnyons
