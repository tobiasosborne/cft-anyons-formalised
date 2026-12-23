/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.ShortArc
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# States of rings of sites, their correlations and circuits

The local observables of a ring of `M` sites are given by a family `loc` that assigns to every
proper arc of the circle the operators supported on the sites in it. Site and arc are compared in
turns, one site being `1 / M` of a turn. A state is any function on the observables.

## Main definitions

* `CftAnyons.ProperArc.IsSeparatedBy`: both gaps between two arcs have at least a given length.
* `CftAnyons.HasCorrelationDecay`: the correlations of a state decay with a given length.
* `CftAnyons.HasVacuumRepresentatives`: lattice states converge to the vacuum of a net along bounded
  local representatives.
* `CftAnyons.IsArcCircuit`: circuits of unitaries on short arcs.
-/

@[expose] public section

open Filter Set Topology
open scoped InnerProductSpace

namespace CftAnyons

/-- Both gaps of the circle between the arcs `I` and `J` are at least `r` turns long.
`db: separated-arcs` -/
def ProperArc.IsSeparatedBy (I J : ProperArc) (r : ℝ) : Prop :=
  ∃ (a b c d : ℝ) (hab : a < b) (hb : b < a + 1) (hcd : c < d) (hd : d < c + 1),
    b + r ≤ c ∧ d + r ≤ a + 1 ∧ I = ProperArc.ofTurnIoo a b hab hb ∧
      J = ProperArc.ofTurnIoo c d hcd hd

namespace ProperArc

/-- Arcs with gaps between them are disjoint. `db: separated-arcs` -/
theorem IsSeparatedBy.disjoint {I J : ProperArc} {r : ℝ} (h : I.IsSeparatedBy J r) (hr : 0 ≤ r) :
    Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) := by
  obtain ⟨a, b, c, d, hab, hb, hcd, hd, hbc, hda, rfl, rfl⟩ := h
  exact disjoint_ofTurnIoo hab hb hcd hd (by linarith) (by linarith)

/-- The arc over an interval lies compactly inside the arc over an interval that is longer on both
sides. `db: turn-arc` -/
theorem ofTurnIoo_compactlyInside {a b a' b' : ℝ} (hab : a < b) (hb : b < a + 1) (hab' : a' < b')
    (hb' : b' < a' + 1) (ha : a' < a) (hbb : b < b') :
    (ofTurnIoo a b hab hb).CompactlyInside (ofTurnIoo a' b' hab' hb') := by
  rw [CompactlyInside, closure_ofTurnIoo, coe_ofTurnIoo]
  exact image_mono fun t ht ↦ ⟨ha.trans_le ht.1, ht.2.trans_lt hbb⟩

/-- Separated arcs lie compactly inside arcs with slightly smaller gaps. `db: separated-arcs` -/
theorem IsSeparatedBy.exists_superarcs {I J : ProperArc} {δ δ' : ℝ} (h : I.IsSeparatedBy J δ')
    (hδ : 0 ≤ δ) (hδ' : δ < δ') :
    ∃ I' J' : ProperArc, I.CompactlyInside I' ∧ J.CompactlyInside J' ∧ I'.IsSeparatedBy J' δ := by
  obtain ⟨a, b, c, d, hab, hb, hcd, hd, hbc, hda, rfl, rfl⟩ := h
  have hη : 0 < (δ' - δ) / 2 := by linarith
  exact ⟨ofTurnIoo (a - (δ' - δ) / 2) (b + (δ' - δ) / 2) (by linarith) (by linarith),
    ofTurnIoo (c - (δ' - δ) / 2) (d + (δ' - δ) / 2) (by linarith) (by linarith),
    ofTurnIoo_compactlyInside _ _ _ _ (by linarith) (by linarith),
    ofTurnIoo_compactlyInside _ _ _ _ (by linarith) (by linarith),
    _, _, _, _, _, _, _, _, by linarith, by linarith, rfl, rfl⟩

/-- An arc of at most `w` turns that meets a second arc lies in the second arc made longer by `w` on
both sides. `db: turn-arc` -/
theorem ofTurnIoo_le_of_not_disjoint {a b c d w : ℝ} (hab : a < b) (hb : b < a + 1) (hcd : c < d)
    (hd : d < c + 1) (hw : d - c ≤ w) (hab' : a - w < b + w) (hb' : b + w < a - w + 1)
    (hm : ¬Disjoint (ofTurnIoo a b hab hb : Set (OnePoint ℝ)) (ofTurnIoo c d hcd hd)) :
    ofTurnIoo c d hcd hd ≤ ofTurnIoo (a - w) (b + w) hab' hb' := by
  obtain ⟨p, ⟨s, hs, rfl⟩, ⟨t, ht, he⟩⟩ := not_disjoint_iff.1 hm
  obtain ⟨k, rfl⟩ := exists_int_of_circleTurnPoint_eq he.symm
  rintro _ ⟨u, hu, rfl⟩
  exact ⟨u + k, ⟨by linarith [hu.1, ht.2, hs.1], by linarith [hu.2, ht.1, hs.2]⟩,
    circleTurnPoint_add_int u k⟩

end ProperArc

/-- The correlations of the state `ω` of a ring of `M` sites decay with the length `ξ`, in units of
sites: operators on arcs with both gaps at least `r` turns, that is `M r` sites, have a covariance
of at most `C (1 + M) ^ p e^{-M r / ξ}` times their norms. The usual bound with `(1 + a + b) ^ p`
for operators on `a` and `b` sites, `C, p ≥ 0`, implies this one, because the two arcs together have
at most `M` sites. `C` and `p` are any real numbers. `db: correlation-decay` -/
def HasCorrelationDecay {𝔄 : Type*} [Norm 𝔄] [Mul 𝔄] (loc : ProperArc → Set 𝔄) (ω : 𝔄 → ℂ)
    (M : ℕ) (C p ξ : ℝ) : Prop :=
  ∀ ⦃I J : ProperArc⦄ ⦃r : ℝ⦄, 0 ≤ r → I.IsSeparatedBy J r → ∀ x ∈ loc I, ∀ y ∈ loc J,
    ‖ω (x * y) - ω x * ω y‖ ≤
      C * (1 + (M : ℝ)) ^ p * Real.exp (-(M * r / ξ)) * (‖x‖ * ‖y‖)

/-- The states `ω k` converge along the filter `l` to the vacuum of the net `A` with bounded local
representatives: operators `a` and `b` of the net in arcs `I` and `J` have representatives in every
pair of larger arcs, bounded in norm, such that the expectations of both and of their product
converge to those of `a`, `b` and `a b` in the vacuum. No connecting maps between the rings are
needed. `db: vacuum-representatives` -/
def HasVacuumRepresentatives {κ : Type*} (l : Filter κ) {𝔄 : κ → Type*} [∀ k, Norm (𝔄 k)]
    [∀ k, Mul (𝔄 k)] (loc : ∀ k, ProperArc → Set (𝔄 k)) (ω : ∀ k, 𝔄 k → ℂ) {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] (A : CircleNet H) : Prop :=
  ∀ ⦃I I' J J' : ProperArc⦄, I.CompactlyInside I' → J.CompactlyInside J' →
    ∀ a ∈ A.algebras I, ∀ b ∈ A.algebras J, ∃ (x y : ∀ k, 𝔄 k) (B : ℝ),
      (∀ᶠ k in l, x k ∈ loc k I' ∧ y k ∈ loc k J' ∧ ‖x k‖ ≤ B ∧ ‖y k‖ ≤ B) ∧
      Tendsto (fun k ↦ ω k (x k)) l (𝓝 ⟪A.vacuum, a A.vacuum⟫_ℂ) ∧
      Tendsto (fun k ↦ ω k (y k)) l (𝓝 ⟪A.vacuum, b A.vacuum⟫_ℂ) ∧
      Tendsto (fun k ↦ ω k (x k * y k)) l (𝓝 ⟪A.vacuum, a (b A.vacuum)⟫_ℂ)

/-- `W` is the product of at most `D` layers. A layer is a product of unitaries on pairwise disjoint
arcs, each at most `w` turns long. On a ring of `M` sites gates on `ρ` sites have `w = ρ / M`.
`db: arc-circuit` -/
def IsArcCircuit {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] (loc : ProperArc → Set 𝔄) (D : ℕ) (w : ℝ)
    (W : 𝔄) : Prop :=
  ∃ layers : List (List (ProperArc × 𝔄)), layers.length ≤ D ∧
    (∀ E ∈ layers, E.Pairwise fun g g' ↦ Disjoint (g.1 : Set (OnePoint ℝ)) g'.1) ∧
    (∀ E ∈ layers, ∀ g ∈ E, g.2 ∈ unitary 𝔄 ∧ g.2 ∈ loc g.1 ∧
      ∃ (a b : ℝ) (hab : a < b) (hb : b < a + 1), b - a ≤ w ∧
        g.1 = ProperArc.ofTurnIoo a b hab hb) ∧
    W = (layers.map fun E ↦ (E.map Prod.snd).prod).prod

/-- The state `ω` has no correlations between disjoint arcs, as a product state.
`db: arc-product-state` -/
def IsArcProductState {𝔄 : Type*} [Mul 𝔄] (loc : ProperArc → Set 𝔄) (ω : 𝔄 → ℂ) : Prop :=
  ∀ ⦃I J : ProperArc⦄, Disjoint (I : Set (OnePoint ℝ)) (J : Set (OnePoint ℝ)) →
    ∀ x ∈ loc I, ∀ y ∈ loc J, ω (x * y) = ω x * ω y

end CftAnyons
