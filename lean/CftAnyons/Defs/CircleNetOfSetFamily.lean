/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CircleNet

/-!
# The net on the circle of an isotone local family of algebras

A family of von Neumann algebras on all subsets of a space `X`, for example the limit algebras of a
lattice model, becomes a net on the circle through a map from `X` to the circle.

## Main definitions

* `CftAnyons.CircleNet.ofSetFamily`: the algebra of an arc is the algebra of its inverse image.
-/

@[expose] public section

namespace CftAnyons

namespace CircleNet

variable {X H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The net on the circle of an isotone local family `𝓜` of von Neumann algebras on the subsets of
`X`, a map `p` from `X` to the circle and a unit vector `Ω`. The algebra of a proper arc `I` is
`𝓜 (p ⁻¹' I)` and the vacuum is `Ω`. The hypotheses on `𝓜` are the isotony and the locality that
`exists_lattice_limit_net` proves for the limit of a lattice model.

What it does not say. The vector is any unit vector: it need not be invariant, unique, cyclic or
separating. No covariance, no Haag duality and no inner continuity is claimed. The map `p` is
arbitrary, not even continuous, and an arc that `p` misses has the algebra of the empty set. The
algebras may be scalars for all arcs that avoid one point.
`db: circle-net-of-set-family` -/
def ofSetFamily (𝓜 : Set X → VonNeumannAlgebra H) (hmono : Monotone 𝓜)
    (hlocal : ∀ U V, Disjoint U V → ∀ b ∈ 𝓜 U, ∀ c ∈ 𝓜 V, Commute b c)
    (p : X → OnePoint ℝ) (Ω : H) (hΩ : ‖Ω‖ = 1) : CircleNet H where
  algebras := ⟨fun I ↦ 𝓜 (p ⁻¹' (I : Set (OnePoint ℝ))), fun _ _ h ↦ hmono (Set.preimage_mono h)⟩
  locality h := hlocal _ _ (h.preimage p)
  vacuum := Ω
  vacuum_norm := hΩ

variable {𝓜 : Set X → VonNeumannAlgebra H} {hmono : Monotone 𝓜}
  {hlocal : ∀ U V, Disjoint U V → ∀ b ∈ 𝓜 U, ∀ c ∈ 𝓜 V, Commute b c}
  {p : X → OnePoint ℝ} {Ω : H} {hΩ : ‖Ω‖ = 1}

/-- The algebra of an arc is that of its inverse image. `db: circle-net-of-set-family` -/
@[simp]
theorem ofSetFamily_algebras (I : ProperArc) :
    (ofSetFamily 𝓜 hmono hlocal p Ω hΩ).algebras I = 𝓜 (p ⁻¹' (I : Set (OnePoint ℝ))) :=
  rfl

/-- The vacuum is the given vector. `db: circle-net-of-set-family` -/
@[simp]
theorem ofSetFamily_vacuum : (ofSetFamily 𝓜 hmono hlocal p Ω hΩ).vacuum = Ω :=
  rfl

end CircleNet

end CftAnyons
