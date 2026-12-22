import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.ShortArc
import CftAnyons.Defs.BinWords
import CftAnyons.Defs.CellArcCompact

/-! Draft of the exterior comparison of a code with the code of the vacuum, for the clause on the joint
interval algebras of `briefs/l68.md` (condition 1 of the advisor, 2026-12-22). Not library code. -/

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- `W : H → K` is a limit of exterior operators between two codes: there are contractions `O k` on
the word spaces, for large `k` supported on the bins of an arc compactly inside the complement of
`I`, whose matrix elements between the two codes converge to those of `W`. -/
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
operators that intertwine the algebra of the arc span a dense subspace. -/
def CircleNet.HasExteriorComparison (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    {n : ℕ → ℕ} [∀ k, NeZero (n k)] {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T₀ : ∀ k, H →L[ℂ] E k)
    (T : ∀ k, K →L[ℂ] E k) (ℓ : ℝ) : Prop :=
  ∀ I : ProperArc, I.IsShorterThan ℓ →
    Dense (Submodule.span ℂ {ζ : K | ∃ (W : H →L[ℂ] K) (ξ : H), IsExteriorLimit b T₀ T I W ∧
      (∀ a ∈ A.algebras I, π I a ∘L W = W ∘L a) ∧ W ξ = ζ} : Set K)

/-- Example: the vacuum code is compared with itself on every arc, by the identity. -/
theorem CircleNet.hasExteriorComparison_vacuum (A : CircleNet H)
    {n : ℕ → ℕ} [∀ k, NeZero (n k)] (hn : Tendsto n atTop atTop) {β : ℕ → Type*} {E : ℕ → Type*}
    [∀ k, NormedAddCommGroup (E k)] [∀ k, InnerProductSpace ℂ (E k)] [∀ k, CompleteSpace (E k)]
    (b : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ (E k)) (T : ∀ k, H →L[ℂ] E k)
    (hT : ∀ ξ η, Tendsto (fun k ↦ ⟪T k η, T k ξ⟫_ℂ) atTop (𝓝 ⟪η, ξ⟫_ℂ)) (ℓ : ℝ) :
    A.HasExteriorComparison (fun _ a ↦ a) b T T ℓ := by
  intro I _
  have h : (Submodule.span ℂ {ζ : H | ∃ (W : H →L[ℂ] H) (ξ : H), IsExteriorLimit b T T I W ∧
      (∀ a ∈ A.algebras I, a ∘L W = W ∘L a) ∧ W ξ = ζ}) = ⊤ := by
    refine Submodule.eq_top_iff'.2 fun ξ ↦ Submodule.subset_span ⟨1, ξ, ?_, fun a _ ↦ rfl, rfl⟩
    refine ⟨fun _ ↦ 1, fun _ ↦ norm_id_le, ?_, fun ξ η ↦ hT ξ η⟩
    filter_upwards [exists_cellArc_compactlyInside I.compl hn] with k hk
    obtain ⟨j, r, hr, hrn, h⟩ := hk
    exact ⟨j, r, hr, hrn, h, IsBinSupportedOn.one⟩
  rw [h]
  exact dense_univ

/-- The form in which the tranche of the net delivers it: one tower for the whole list, with the
comparison for that tower. -/
def FiniteSpinTower.HasExteriorComparison {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (F : FiniteSpinTower A R X) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)) (ℓ : ℝ) : Prop :=
  A.HasExteriorComparison π (fun k ↦ spinWordBasis (F.n k) (F.d k)) F.T T ℓ

end CftAnyons
