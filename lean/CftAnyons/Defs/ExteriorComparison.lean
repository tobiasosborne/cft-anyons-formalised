/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.CellArc
public import CftAnyons.Defs.FiniteSpinTower
public import CftAnyons.Defs.ShortArc

/-!
# The exterior comparison of a code with the code of the vacuum

Two codes of representations of a net on the same word spaces are compared by operators on the bins
outside an arc. The limits of such operators that intertwine the algebra of the arc must reach a
dense subspace from the vacuum.

## Main definitions

* `CftAnyons.IsExteriorLimit`: limits of exterior operators between two codes.
* `CftAnyons.CircleNet.HasExteriorComparison`: the exterior comparison of two codes.
* `CftAnyons.FiniteSpinTower.HasExteriorComparison`: the same for the spins of a finite spin tower.
-/

@[expose] public section

open scoped InnerProductSpace Topology
open Filter

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `W : H → K` is a limit of exterior operators between two codes: there are contractions `O k` on
the word spaces, for large `k` supported on the bins of an arc compactly inside the complement of
`I`, whose matrix elements between the two codes converge to those of `W`.
The convergence is only weak, and the arc of bins may depend on `k`. `db: exterior-limit` -/
def IsExteriorLimit {n : ℕ → ℕ} [∀ k, NeZero (n k)] {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T₀ : ∀ k, H →L[ℂ] E k)
    (T : ∀ k, K →L[ℂ] E k) (I : ProperArc) (W : H →L[ℂ] K) : Prop :=
  ∃ O : ∀ k, E k →L[ℂ] E k, (∀ k, ‖O k‖ ≤ 1) ∧
    (∀ᶠ k in atTop, ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r) (hrn : r < n k),
      (cellArc (n k) r j hr hrn).CompactlyInside I.compl ∧
        IsBinSupportedOn (b k) (cyclicArc (n k) r j : Set (ZMod (n k))) (O k)) ∧
    ∀ ξ η, Tendsto (fun k ↦ ⟪T k η, O k (T₀ k ξ)⟫_ℂ) atTop (𝓝 ⟪η, W ξ⟫_ℂ)

/-- The code `T` of the representation `π` is compared with the code `T₀` of the vacuum
representation from the exterior of every arc shorter than `ℓ`: the ranges of the limits of exterior
operators that intertwine the algebra of the arc span a dense subspace.
This bounds the local operators common to the two codes from above, which `SectorVectorCode` does
not. `db: exterior-comparison` -/
def CircleNet.HasExteriorComparison (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    {n : ℕ → ℕ} [∀ k, NeZero (n k)] {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T₀ : ∀ k, H →L[ℂ] E k)
    (T : ∀ k, K →L[ℂ] E k) (ℓ : ℝ) : Prop :=
  ∀ I : ProperArc, I.IsShorterThan ℓ →
    Dense (Submodule.span ℂ {ζ : K | ∃ (W : H →L[ℂ] K) (ξ : H), IsExteriorLimit b T₀ T I W ∧
      (∀ a ∈ A.algebras I, π I a ∘L W = W ∘L a) ∧ W ξ = ζ} : Set K)

/-- The exterior comparison on a finite spin tower `F` of the net: the encodings `T` of the
representation `π` into the spin words of `F` are compared with the encodings of the vacuum that
belong to `F`. One tower serves a whole list of representations. `db: tower-exterior-comparison` -/
def FiniteSpinTower.HasExteriorComparison {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (F : FiniteSpinTower A R X) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)) (ℓ : ℝ) : Prop :=
  A.HasExteriorComparison π (fun k ↦ spinWordBasis (F.n k) (F.d k)) F.T T ℓ

end CftAnyons
