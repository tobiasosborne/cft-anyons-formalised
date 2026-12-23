/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.CorrelationLengthBound
import CftAnyons.Results.Nets.ProductCorrelations

/-!
# The depth of circuits for lattice states that converge to a vacuum

Under the hypotheses of `CftAnyons.Results.Limits.CorrelationLengthBound`, states that are made by
circuits from states without correlations between disjoint arcs need a depth of the order of the
size of the ring.
-/

@[expose] public section

open Filter Set Topology ContinuousLinearMap
open scoped InnerProductSpace

namespace CftAnyons

/-- One layer of a circuit moves an operator by at most the length of a gate on each side. -/
private theorem star_layer_mul_mul_mem {𝔄 : Type*} [NormedRing 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {loc : ProperArc → StarSubalgebra ℂ 𝔄} (hmono : Monotone loc)
    (hcomm : ∀ ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc I, ∀ y ∈ loc J, Commute x y) {w : ℝ} {E : List (ProperArc × 𝔄)}
    (hE : E.Pairwise fun g g' ↦ Disjoint (g.1 : Set (OnePoint ℝ)) g'.1)
    (hg : ∀ g ∈ E, g.2 ∈ unitary 𝔄 ∧ g.2 ∈ loc g.1 ∧
      ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a ≤ w ∧ g.1 = ProperArc.ofTurnIoo a b hab hb)
    {a b : ℝ} (hab : a < b) (hb : b < a + 1) (hw : 0 ≤ w) (hb' : b + w < a - w + 1) {x : 𝔄}
    (hx : x ∈ loc (ProperArc.ofTurnIoo a b hab hb)) :
    star (E.map Prod.snd).prod * x * (E.map Prod.snd).prod ∈
      loc (ProperArc.ofTurnIoo (a - w) (b + w) (by linarith) hb') := by
  have hL : ProperArc.ofTurnIoo a b hab hb ≤
      ProperArc.ofTurnIoo (a - w) (b + w) (by linarith) hb' :=
    image_mono (Ioo_subset_Ioo (by linarith) (by linarith))
  -- the gates that miss the arc of `x` can be moved to the left and cancel
  obtain ⟨u, v, he, hu, hux, -, hv⟩ : ∃ u v : 𝔄, (E.map Prod.snd).prod = u * v ∧ star u * u = 1 ∧
      Commute u x ∧ (∀ z, (∀ g ∈ E, Commute g.2 z) → Commute u z) ∧
        v ∈ loc (ProperArc.ofTurnIoo (a - w) (b + w) (by linarith) hb') := by
    induction E with
    | nil => exact ⟨1, 1, by simp, by simp, Commute.one_left x, fun z _ ↦ Commute.one_left z,
        one_mem _⟩
    | cons g E ih =>
      rw [List.pairwise_cons] at hE
      obtain ⟨u, v, he, hu, hux, huz, hv⟩ := ih hE.2 fun g' hg' ↦ hg g' (List.mem_cons_of_mem _ hg')
      obtain ⟨hgu, hgI, c, d, hcd, hd, hcdw, hgcd⟩ := hg g List.mem_cons_self
      rw [List.map_cons, List.prod_cons, he]
      by_cases hd' : Disjoint (g.1 : Set (OnePoint ℝ)) (ProperArc.ofTurnIoo a b hab hb)
      · refine ⟨g.2 * u, v, (mul_assoc _ _ _).symm, ?_, (hcomm hd' _ hgI _ hx).mul_left hux,
          fun z hz ↦ (hz g List.mem_cons_self).mul_left
            (huz z fun g' hg' ↦ hz g' (List.mem_cons_of_mem _ hg')), hv⟩
        rw [star_mul, mul_assoc, ← mul_assoc (star g.2), Unitary.star_mul_self_of_mem hgu, one_mul,
          hu]
      · have hug : Commute u g.2 := huz _ fun g' hg' ↦
          hcomm (hE.1 g' hg').symm _ (hg g' (List.mem_cons_of_mem _ hg')).2.1 _ hgI
        refine ⟨u, g.2 * v, by rw [← mul_assoc, ← mul_assoc, hug.eq], hu, hux,
          fun z hz ↦ huz z fun g' hg' ↦ hz g' (List.mem_cons_of_mem _ hg'), mul_mem ?_ hv⟩
        rw [hgcd] at hgI hd'
        exact hmono (ProperArc.ofTurnIoo_le_of_not_disjoint hab hb hcd hd hcdw _ hb'
          fun h ↦ hd' h.symm) hgI
  have hx' : star (u * v) * x * (u * v) = star v * x * v := by
    calc _ = star v * (star u * (x * u)) * v := by simp only [star_mul, mul_assoc]
      _ = _ := by rw [← hux.eq, ← mul_assoc (star u), hu, one_mul]
  rw [he, hx']
  exact mul_mem (mul_mem (star_mem hv) (hmono hL hx)) hv

/-- The light cone of several layers. -/
private theorem star_layers_mul_mul_mem {𝔄 : Type*} [NormedRing 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {loc : ProperArc → StarSubalgebra ℂ 𝔄} (hmono : Monotone loc)
    (hcomm : ∀ ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc I, ∀ y ∈ loc J, Commute x y) {w : ℝ} (hw : 0 ≤ w)
    (layers : List (List (ProperArc × 𝔄)))
    (hE : ∀ E ∈ layers, E.Pairwise fun g g' ↦ Disjoint (g.1 : Set (OnePoint ℝ)) g'.1)
    (hg : ∀ E ∈ layers, ∀ g ∈ E, g.2 ∈ unitary 𝔄 ∧ g.2 ∈ loc g.1 ∧
      ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a ≤ w ∧ g.1 = ProperArc.ofTurnIoo a b hab hb)
    {a b a' b' : ℝ} (hab : a < b) (hb : b < a + 1) (hab' : a' < b') (hb' : b' < a' + 1)
    (ha : a' ≤ a - layers.length * w) (hbb : b + layers.length * w ≤ b') {x : 𝔄}
    (hx : x ∈ loc (ProperArc.ofTurnIoo a b hab hb)) :
    star (layers.map fun E ↦ (E.map Prod.snd).prod).prod * x *
      (layers.map fun E ↦ (E.map Prod.snd).prod).prod ∈
        loc (ProperArc.ofTurnIoo a' b' hab' hb') := by
  induction layers generalizing a b x with
  | nil =>
    simp only [List.length_nil, Nat.cast_zero, zero_mul, sub_zero, add_zero] at ha hbb
    simpa using hmono (show ProperArc.ofTurnIoo a b hab hb ≤ ProperArc.ofTurnIoo a' b' hab' hb' from
      image_mono (Ioo_subset_Ioo ha hbb)) hx
  | cons E L ih =>
    rw [List.length_cons, Nat.cast_succ, add_mul, one_mul] at ha hbb
    have h0 : 0 ≤ (L.length : ℝ) * w := by positivity
    have h1 := star_layer_mul_mul_mem hmono hcomm (hE E List.mem_cons_self)
      (hg E List.mem_cons_self) hab hb hw (by linarith) hx
    have h2 := ih (fun E' h ↦ hE E' (List.mem_cons_of_mem _ h))
      (fun E' h ↦ hg E' (List.mem_cons_of_mem _ h)) _ _ (by linarith) (by linarith) h1
    simpa only [List.map_cons, List.prod_cons, star_mul, mul_assoc] using h2

/-- A circuit is unitary. -/
private theorem IsArcCircuit.mem_unitary {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] {loc : ProperArc → Set 𝔄}
    {D : ℕ} {w : ℝ} {W : 𝔄} (hW : IsArcCircuit loc D w W) : W ∈ unitary 𝔄 := by
  obtain ⟨layers, -, -, hg, rfl⟩ := hW
  refine list_prod_mem fun V hV ↦ ?_
  obtain ⟨E, hE, rfl⟩ := List.mem_map.1 hV
  refine list_prod_mem fun g hg' ↦ ?_
  obtain ⟨g, hgE, rfl⟩ := List.mem_map.1 hg'
  exact (hg E hE g hgE).1

/-- The light cone of a circuit: every layer moves an operator by at most the length of a gate on
each side. `module: circuit-depth-bound.light_cone` -/
theorem IsArcCircuit.star_mul_mul_mem {𝔄 : Type*} [NormedRing 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄]
    [StarModule ℂ 𝔄] {loc : ProperArc → StarSubalgebra ℂ 𝔄} (hmono : Monotone loc)
    (hcomm : ∀ ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc I, ∀ y ∈ loc J, Commute x y)
    {D : ℕ} {w : ℝ} {W : 𝔄} (hW : IsArcCircuit (fun I ↦ (loc I : Set 𝔄)) D w W) (hw : 0 ≤ w)
    {a b : ℝ} (hab : a < b) (hb : b < a + 1) (hab' : a - D * w < b + D * w)
    (hb' : b + D * w < a - D * w + 1) {x : 𝔄} (hx : x ∈ loc (ProperArc.ofTurnIoo a b hab hb)) :
    star W * x * W ∈ loc (ProperArc.ofTurnIoo (a - D * w) (b + D * w) hab' hb') := by
  obtain ⟨layers, hlen, hE, hg, rfl⟩ := hW
  have h : (layers.length : ℝ) * w ≤ D * w :=
    mul_le_mul_of_nonneg_right (Nat.cast_le.2 hlen) hw
  exact star_layers_mul_mul_mem hmono hcomm hw layers hE hg hab hb hab' hb' (by linarith)
    (by linarith) hx

/-- States that converge to the vacuum of a net with bounded local representatives and are made from
states without correlations by circuits need a depth of the order of the size of the ring.
`module: circuit-depth-bound.depth` -/
theorem HasVacuumRepresentatives.eventually_circuitDepth_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {κ : Type*} {l : Filter κ}
    {𝔄 : κ → Type*} [∀ k, NormedRing (𝔄 k)] [∀ k, StarRing (𝔄 k)] [∀ k, Algebra ℂ (𝔄 k)]
    [∀ k, StarModule ℂ (𝔄 k)] {loc : ∀ k, ProperArc → StarSubalgebra ℂ (𝔄 k)}
    (hmono : ∀ k, Monotone (loc k))
    (hcomm : ∀ k ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
      ∀ x ∈ loc k I, ∀ y ∈ loc k J, Commute x y)
    {ω : ∀ k, 𝔄 k → ℂ} {A : CircleNet H}
    (hω : HasVacuumRepresentatives l (fun k I ↦ (loc k I : Set (𝔄 k))) ω A)
    {I J : ProperArc} {δ δ' : ℝ} (hδ' : δ < δ') (hIJ : I.IsSeparatedBy J δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hJ : ∃ b ∈ A.algebras J, ∀ z : ℂ, b ≠ z • 1) (M : κ → ℕ) :
    ∀ᶠ k in l, ∀ (D : ℕ) (ρ : ℝ) (W : 𝔄 k) (ϖ : 𝔄 k → ℂ), 0 ≤ ρ →
      IsArcCircuit (fun I ↦ (loc k I : Set (𝔄 k))) D (ρ / M k) W →
      IsArcProductState (fun I ↦ (loc k I : Set (𝔄 k))) ϖ → (∀ x, ω k x = ϖ (star W * x * W)) →
      δ * M k ≤ 2 * ρ * D := by
  rcases le_or_gt δ 0 with hδ | hδ
  · refine .of_forall fun k D ρ W ϖ hρ _ _ _ ↦ ?_
    exact (mul_nonpos_of_nonpos_of_nonneg hδ (Nat.cast_nonneg _)).trans (by positivity)
  obtain ⟨I', J', hI, hJ', a, b, c, d, hab, hb, hcd, hd, hbc, hda, rfl, rfl⟩ :=
    hIJ.exists_superarcs hδ.le hδ'
  obtain ⟨p, hp, q, hq, hpq⟩ :=
    A.exists_covariance_ne_zero (hIJ.disjoint (hδ.trans hδ').le) hcyc hJ
  obtain ⟨x, y, B, hB, hx, hy, hxy⟩ := hω hI hJ' p hp q hq
  filter_upwards [hB, (hxy.sub (hx.mul hy)).eventually_ne (sub_ne_zero.2 hpq)] with k
    ⟨hxI, hyJ, _, _⟩ hk D ρ W ϖ hρ hW hϖ hωϖ
  by_contra! hlt
  have hM : (0 : ℝ) < M k :=
    pos_of_mul_pos_right ((by positivity : 0 ≤ 2 * ρ * D).trans_lt hlt) hδ.le
  -- the light cones of the two arcs are still disjoint
  have hs : 2 * (D * (ρ / M k)) < δ := by
    rw [show 2 * (D * (ρ / M k)) = 2 * ρ * D / M k by ring, div_lt_iff₀ hM]
    exact hlt
  have hs0 : 0 ≤ D * (ρ / M k) := by positivity
  have h1 := hW.star_mul_mul_mem (hmono k) (hcomm k) (by positivity) hab hb (by linarith)
    (by linarith) hxI
  have h2 := hW.star_mul_mul_mem (hmono k) (hcomm k) (by positivity) hcd hd (by linarith)
    (by linarith) hyJ
  have h3 := hϖ (ProperArc.disjoint_ofTurnIoo _ _ _ _ (by linarith) (by linarith)) _ h1 _ h2
  have hWW : W * star W = 1 := Unitary.mul_star_self_of_mem hW.mem_unitary
  refine hk (sub_eq_zero.2 ?_)
  rw [hωϖ, hωϖ, hωϖ, ← h3]
  congr 1
  calc _ = star W * x k * (1 * (y k * W)) := by simp only [one_mul, mul_assoc]
    _ = _ := by rw [← hWW]; simp only [mul_assoc]

open CategoryTheory CategoryTheory.Center MonoidalCategory ExactPairing in
/-- The rings of L94: the ground states of the lattice model of a net are not made by circuits of
bounded depth. `module: circuit-depth-bound.rings` -/
theorem _root_.CategoryTheory.Center.LatticeVacuumModel.circuitDepth_ge
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {C : Type*} [Category* C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [DaggerCategory C]
    [IsUnitaryFusionCategory C] {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {A : CircleNet H}
    {Rot : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H} {T : FiniteSpinTower A Rot X}
    {W : LatticeSchedule Y T.n T.d T.c} (𝓛 : LatticeVacuumModel Y Y' T W)
    (hrep : 𝓛.loc.Represents A) (hsurj : ∀ k, Function.Surjective (𝓛.obs.π k)) {G : Type*}
    [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
    {j : ∀ k, NeutralRing C Y (W.size k) →ₗᵢ[ℂ] G} {J : H →ₗᵢ[ℂ] G}
    {σ : ∀ k, StageAlgebra C Y (W.size k) →⋆ₐ[ℂ] (G →L[ℂ] G)}
    (Q : IsVacuumScalingLimit 𝓛.loc 𝓛.h A X j J σ) (hdyn : NetDynamics A.vacuum Rot X)
    {I I' : ProperArc} {δ δ' : ℝ} (hδ' : δ < δ') (hI : I.IsSeparatedBy I' δ')
    (hcyc : Dense ((fun a : H →L[ℂ] H ↦ a A.vacuum) '' (A.algebras I : Set (H →L[ℂ] H))))
    (hI' : ∃ b ∈ A.algebras I', ∀ z : ℂ, b ≠ z • 1)
    (ψ : ∀ k, NeutralRing C Y (W.size k)) (E : ℕ → ℝ) (hψ : ∀ k, ‖ψ k‖ = 1)
    (hE : ∀ k, stageProjection Y _ (𝓛.h k) (ψ k) = (E k : ℂ) • ψ k)
    (hE' : ∀ k, (E k : ℂ) • 1 ≤ stageProjection Y _ (𝓛.h k)) :
    ∀ᶠ k in atTop, ∀ (D : ℕ) (ρ : ℝ) (V : StageAlgebra C Y (W.size k))
      (ϖ : StageAlgebra C Y (W.size k) → ℂ), 0 ≤ ρ →
      IsArcCircuit (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C Y (W.size k)))) D
        (ρ / W.size k) V →
      IsArcProductState (fun I ↦ (𝓛.loc.arc k I : Set (StageAlgebra C Y (W.size k)))) ϖ →
      (∀ x, ⟪ψ k, stageProjection Y _ x (ψ k)⟫_ℂ = ϖ (star V * x * V)) →
      δ * W.size k ≤ 2 * ρ * D :=
  (Q.hasVacuumRepresentatives_ground hrep 𝓛.isSelfAdjoint hdyn hsurj ψ E hψ
    hE hE').eventually_circuitDepth_ge 𝓛.loc.arc_mono 𝓛.loc.commute hδ' hI hcyc hI' W.size

end CftAnyons
