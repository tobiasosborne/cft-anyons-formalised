import CftAnyons.Defs.CompleteSectorList
import CftAnyons.Defs.DualityDefect
import CftAnyons.Defs.MajoranaMultipletSpace
import CftAnyons.Defs.RamondAction
import CftAnyons.Results.Fusion.CyclicPunctures
import CftAnyons.Results.Fusion.RamondSectorsRealised
import CftAnyons.Results.Nets.DisjointEndomorphismBound
import CftAnyons.Results.Nets.MobiusSectorsRealised

/-! Statements of G20 (audits/2026-12-23-complete-sector-list-plan.md). No proofs: every `sorry` is open.
The definitions `CircleNet.IsIrreducibleRep`, `CircleNet.AreEquivalent`, `CircleNet.HasDualityDefect` and
`CircleNet.IsCompleteSectorList` are in the library (db/definitions/sector-lists.toml). -/

open ContinuousLinearMap Set
namespace CftAnyons
open mobiusCover
universe w
local notation "ℓ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ^" ι => PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2

/-! ### Module 1: `locally-vacuum-representation` (separable, factor, equivalent) -/

theorem CircleNet.IsIrreducibleRep.separableSpace {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] {A : CircleNet H}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsIrreducibleRep π) :
    TopologicalSpace.SeparableSpace K := sorry

theorem IsTypeIFactor.exists_equiv {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] [TopologicalSpace.SeparableSpace K] [Nontrivial K]
    {F : VonNeumannAlgebra H} (hF : IsTypeIFactor F) {π : (H →L[ℂ] H) → (K →L[ℂ] K)} (h₁ : π 1 = 1)
    (hadd : ∀ a ∈ F, ∀ b ∈ F, π (a + b) = π a + π b) (hsmul : ∀ z : ℂ, ∀ a ∈ F, π (z • a) = z • π a)
    (hmul : ∀ a ∈ F, ∀ b ∈ F, π (a * b) = π a * π b) (hstar : ∀ a ∈ F, π (star a) = star (π a))
    (hn : IsNormalOn F π) {s : ℕ → H →L[ℂ] H} (hs : ∀ m n, star (s m) * s n = if m = n then 1 else 0)
    (hsF : ∀ n, ∀ a ∈ F, Commute (s n) a) {t : ℕ → K →L[ℂ] K}
    (ht : ∀ m n, star (t m) * t n = if m = n then 1 else 0) (htF : ∀ n, ∀ a ∈ F, Commute (t n) (π a)) :
    ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ F, ∀ ξ, V (π a ξ) = a (V ξ) := sorry

theorem CircleNet.IsLocallyNormalFamily.exists_equiv_vacuum {H K : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] [TopologicalSpace.SeparableSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [TopologicalSpace.SeparableSpace K] [Nontrivial K] {A : CircleNet H} (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (hπ : A.IsLocallyNormalFamily univ π) (J : ProperArc) :
    ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ) := sorry

/-! ### Added outputs, approved by the advisor: `intertwiner-slices.second` and
`disjoint-endomorphism-bound.orthogonal`. They reach main only together with their Lean proofs. -/

theorem CircleNet.IsLocalisedIn.mem_of_commute {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {A : CircleNet H} (hadd : A.IsStronglyAdditive)
    (hs : A.HasSpatialSplit) {I₁ I₂ : ProperArc}
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {ρ : (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : A.IsLocalisedIn ρ I₁)
    (hirr : ∀ T : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, Commute T (ρ a)) →
      ∃ z : ℂ, T = z • 1) {T : H →L[ℂ] H} (hT : T ∈ A.twoArcAlgebra I₁ I₂)
    (hTi : ∀ a ∈ A.algebras I₁, Commute T (ρ a)) : T ∈ A.algebras I₂ := sorry

theorem CircleNet.exists_orthogonal_transporters {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {ι : Type*}
    {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : ∀ i, A.IsTransportable (ρ i))
    (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) :
    ∃ (σ τ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)) (u v : ι → unitary (H →L[ℂ] H)),
      (∀ i, A.IsLocalisedIn (σ i) I₁ ∧ A.IsLocalisedIn (τ i) I₂ ∧ (v i : H →L[ℂ] H) ∈ A.twoArcDual I₁ I₂ ∧
        ∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J,
          (u i : H →L[ℂ] H) * ρ i a = σ i a * (u i : H →L[ℂ] H) ∧
            (v i : H →L[ℂ] H) * σ i a = τ i a * (v i : H →L[ℂ] H)) ∧
      ∀ i j, i ≠ j → ∀ b ∈ A.algebras I₂, E (star (v i : H →L[ℂ] H) * b * (v j : H →L[ℂ] H)) = 0 := sorry

/-! ### Module 2: `defect-endomorphism-bound` (index, main) -/

theorem IsNormalExpectation.smul_sum_mul_star_le_one {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H] {N M : VonNeumannAlgebra H}
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)} (hE : IsNormalExpectation N M E) {c : ℝ}
    (hb : ∀ x ∈ M, 0 ≤ x → c • x ≤ E x) {ι : Type*} [Fintype ι] {u s : ι → H →L[ℂ] H}
    (hu : ∀ i, u i ∈ M) (hE₀ : ∀ i j, i ≠ j → E (star (u i) * u j) = 0)
    (hE₁ : ∀ i, E (star (u i) * u i) ≤ 1) (hs : ∀ i, s i ∈ N) (hss : ∀ i, star (s i) * s i = 1)
    (hss' : ∀ i j, i ≠ j → star (s i) * s j = 0) : c • ∑ i, u i * star (u i) ≤ 1 := sorry

theorem CircleNet.card_add_one_mul_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*}
    {ρ : ι → (H →L[ℂ] H) → (H →L[ℂ] H)} (hρ : ∀ i, A.IsTransportable (ρ i))
    (hd : Pairwise fun i j ↦ A.AreDisjoint (ρ i) (ρ j)) (i₀ : ι)
    (hirr : ∀ T : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → ∀ a ∈ A.algebras J, Commute T (ρ i₀ a)) →
      ∃ z : ℂ, T = z • 1)
    (hx : ∃ x : H →L[ℂ] H, (∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I₂ →
      ∀ a ∈ A.algebras J, Commute x (ρ i₀ a)) ∧ ∀ a ∈ A.algebras I₂, x ≠ ρ i₀ a) :
    Finite ι ∧ (Nat.card ι + 1) * c ≤ 1 := sorry

/-! ### Module 3: `sector-list-bound` (count, count_defect, complete) -/

theorem CircleNet.card_sectors_mul_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    {π : ∀ i, ProperArc → (H →L[ℂ] H) → (K i →L[ℂ] K i)} (hπ : ∀ i, A.IsIrreducibleRep (π i))
    (hne : ∀ i k, A.AreEquivalent (π i) (π k) → i = k) : Finite ι ∧ Nat.card ι * c ≤ 1 := sorry

theorem CircleNet.card_sectors_add_one_mul_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    {π : ∀ i, ProperArc → (H →L[ℂ] H) → (K i →L[ℂ] K i)} (hπ : ∀ i, A.IsIrreducibleRep (π i))
    (hne : ∀ i k, A.AreEquivalent (π i) (π k) → i = k)
    (hx : ∃ i, A.HasDualityDefect (π i) I₂) : Finite ι ∧ (Nat.card ι + 1) * c ≤ 1 := sorry

theorem CircleNet.exists_areEquivalent {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] [TopologicalSpace.SeparableSpace H] {A : CircleNet H}
    {R : ℝ → unitary (H →L[ℂ] H)} (hR : A.IsRotationCovariant R) (hH : A.IsHaagDual)
    (hadd : A.IsStronglyAdditive) (hs : A.HasSplitProperty)
    (hA : ∀ I : ProperArc, ∃ a ∈ A.algebras I, ∀ z : ℂ, a ≠ z • 1) {I₁ I₂ : ProperArc}
    (h₁ : I₁.IsBounded) (h₂ : I₂.IsBounded)
    (h₁₂ : Disjoint (closure (I₁ : Set (OnePoint ℝ))) (closure (I₂ : Set (OnePoint ℝ))))
    {E : (H →L[ℂ] H) → (H →L[ℂ] H)}
    (hE : IsNormalExpectation (A.twoArcAlgebra I₁ I₂) (A.twoArcDual I₁ I₂) E) {c : ℝ} (hc : 0 < c)
    (hb : ∀ x ∈ A.twoArcDual I₁ I₂, 0 ≤ x → c • x ≤ E x) {ι : Type*} {K : ι → Type*}
    [∀ i, NormedAddCommGroup (K i)] [∀ i, InnerProductSpace ℂ (K i)] [∀ i, CompleteSpace (K i)]
    {π : ∀ i, ProperArc → (H →L[ℂ] H) → (K i →L[ℂ] K i)} (hπ : ∀ i, A.IsIrreducibleRep (π i))
    (hne : ∀ i k, A.AreEquivalent (π i) (π k) → i = k)
    (hcard : 1 < (Nat.card ι + 1) * c ∨
      (∃ i, A.HasDualityDefect (π i) I₂) ∧ 1 < (Nat.card ι + 2) * c)
    {L : Type*} [NormedAddCommGroup L] [InnerProductSpace ℂ L] [CompleteSpace L]
    {σ : ProperArc → (H →L[ℂ] H) → (L →L[ℂ] L)} (hσ : A.IsIrreducibleRep σ) :
    ∃ i, A.AreEquivalent σ (π i) := sorry

/-! ### Module 4: `periodic-duality-defect` (algebra, defect, one) -/

theorem IsFockRep.exists_missing_mode {h F K : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : K →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {Y Y' : Set h} (hY : ∀ y ∈ Y, ∀ y' ∈ Y', (inner ℂ y y').re = 0) {d : h} (hd : ‖d‖ = 1)
    (hdY : ∀ y ∈ Y ∪ Y', (inner ℂ d y).re = 0) (h₁ : ∃ y ∈ Y, ‖y‖ = 1) (h₂ : ∃ y ∈ Y', ‖y‖ = 1) :
    ∃ x x' : K →L[ℂ] K,
      (∀ y₁ ∈ Y', ∀ y₂ ∈ Y', ∀ q : K →L[ℂ] K, (∀ ξ, j (q ξ) = c y₁ (c y₂ (j ξ))) → Commute x q) ∧
      (∀ y₁ ∈ Y, ∀ y₂ ∈ Y, ∀ q : K →L[ℂ] K, (∀ ξ, j (q ξ) = c y₁ (c y₂ (j ξ))) → Commute x' q) ∧
      x * x' = -(x' * x) ∧ x * x' ≠ 0 := sorry

theorem CircleNet.hasDualityDefect_of_missing_mode {h F H h₂ F₂ K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂) {j₂ : K →ₗᵢ[ℂ] F₂}
    (hj₂ : IsEvenPart c₂ Ω₂ j₂) {A : CircleNet H} {I : ProperArc} {M M' : Set h}
    (hA : A.algebras I = evenAlgebra c j M) (hA' : A.algebras I.compl = evenAlgebra c j M')
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ))
    {B : h → h₂} (hB : ∀ x ∈ M, ∀ x' ∈ M', (inner ℂ (B x) (B x')).re = 0)
    (hπ : ∀ x ∈ M, ∀ x' ∈ M, ∀ ξ, j₂ (π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L
      j.toContinuousLinearMap) ξ) = c₂ (B x) (c₂ (B x') (j₂ ξ)))
    (hπ' : ∀ x ∈ M', ∀ x' ∈ M', ∀ ξ, j₂ (π I.compl (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L
      j.toContinuousLinearMap) ξ) = c₂ (B x) (c₂ (B x') (j₂ ξ)))
    {d : h₂} (hd : ‖d‖ = 1) (hdB : ∀ x ∈ M ∪ M', (inner ℂ d (B x)).re = 0)
    (h₁ : ∃ x ∈ M, ‖B x‖ = 1) (h₂ : ∃ x ∈ M', ‖B x‖ = 1) : A.HasDualityDefect π I := sorry

theorem CircleNet.hasDualityDefect_ramond {F H F₂ K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F}
    (hj : IsEvenPart c Ω j) {c₂ : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}
    (hc₂ : IsFockRep c₂ Ω₂) {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hloc : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ))
    (hπ : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ y y', IsRamondCut a x y → IsRamondCut a x' y' → ∀ ξ,
          j₂ (π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) ξ) =
            c₂ y (c₂ y' (j₂ ξ))) (I : ProperArc) : A.HasDualityDefect π I := sorry

/-! ### Module 5: `majorana-sector-list` (one fermion) -/

/-- Every net with the even algebras of one real free fermion has exactly three irreducible locally normal
representations: the vacuum, the odd part `π₁` and the periodic sector `π₂`. -/
theorem CircleNet.exists_areEquivalent_majorana {F H K₁ F₂ K₂ : Type w}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K₂] [InnerProductSpace ℂ K₂] [CompleteSpace K₂]
    {c : ℓ →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {j₁ : K₁ →ₗᵢ[ℂ] F} (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {c₂ : ℓ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂) {j₂ : K₂ →ₗᵢ[ℂ] F₂}
    (hj₂ : IsEvenPart c₂ Ω₂ j₂) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) :
    ∃ (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) (π₂ : ProperArc → (H →L[ℂ] H) → (K₂ →L[ℂ] K₂)),
      let q : ℓ → ℓ → (H →L[ℂ] H) := fun x x' ↦
        adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap
      A.IsIrreducibleRep (fun _ a ↦ a) ∧ A.IsIrreducibleRep π₁ ∧ A.IsIrreducibleRep π₂ ∧
      (∀ I : ProperArc, ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ ξ, j₁ (π₁ I (q x x') ξ) = c x (c x' (j₁ ξ))) ∧
      (∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ x ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x' ∈ majoranaSpace (I : Set (OnePoint ℝ)),
          ∀ y y', IsRamondCut a x y → IsRamondCut a x' y' → ∀ ξ, j₂ (π₂ I (q x x') ξ) = c₂ y (c₂ y' (j₂ ξ))) ∧
      ¬A.AreEquivalent π₁ (fun _ a ↦ a) ∧ ¬A.AreEquivalent π₂ (fun _ a ↦ a) ∧ ¬A.AreEquivalent π₂ π₁ ∧
      ∀ {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
        (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)), A.IsIrreducibleRep π →
          A.AreEquivalent π (fun _ a ↦ a) ∨ A.AreEquivalent π π₁ ∨ A.AreEquivalent π π₂ := sorry

open CategoryTheory CategoryTheory.Center GradedHilb CategoryTheory.ExactPairing in
/-- `ramond-sectors-realised.example` with a complete list. -/
theorem exists_completeSectorList_majorana :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : Fin 2 → SectorData H)
      (V : ∀ i, mobiusCover →* unitary ((S i).K →L[ℂ] (S i).K))
      (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Fin 2 → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
      (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (c : ℓ →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F), IsFockRep c Ω ∧ IsEvenPart c Ω j ∧
          j A.vacuum = Ω ∧
          ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ)))) ∧
      (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
        HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
      (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
      (∀ i, A.IsMobiusSector (S i).π (V i) ∧ HasTraceClassHeat (V i) ∧
        HasConformalWeight (V i) (![1 / 2, 1 / 16] i) ∧ (S i).spin = ![1 / 2, 1 / 16] i ∧
        (∀ x, (S i).U x = V i (rot x)) ∧
        ∀ x : ℝ, ((S i).U x : (S i).K →L[ℂ] (S i).K) = stripUnitary (S i).X (2 * Real.pi * x)) ∧
      A.toCircleNet.IsCompleteSectorList (SectorData.withVacuum Rot X₀ S) ∧
      IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      IsTwistMatching (fun o : Option (Fin 2) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 ![1 / 2, 1 / 16]) ∧
      SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ := sorry

/-! ### Module 6: `multiplet-sector-list` (needs G17, stage 2) -/

/-- copied from briefs/g17-stage2-statements.lean, definition of G17 -/
structure IsRamondFrame {ι : Type*} [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (B : (ℓ^ ι) →L[ℝ] h) : Prop where
  norm_map : ∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → ‖B y‖ = ‖y‖
  map_I_smul : ∀ y : ℓ^ ι, (∀ i, y i 0 = 0) → B (Complex.I • y) = Complex.I • B y
  defect : ∀ u v : h, (∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → (inner ℂ (B y) u).re = 0 ∧ (inner ℂ (B y) v).re = 0) →
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s • u + t • v = 0

/-- `n` fermions, for every `n ≥ 1`: the vacuum, the odd part, and two periodic sectors for even `n`, one for
odd `n`, are all irreducible locally normal representations. -/
theorem CircleNet.isCompleteSectorList_multiplet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H : Type w} {h₂ F₂ : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    {c : (ℓ^ ι) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {B : (ℓ^ ι) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂) {Q : F₂ →L[ℂ] F₂}
    (hQ : Q Ω₂ = Ω₂) (hQc : ∀ f, Q * c₂ f = -(c₂ f * Q)) {A : CircleNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I))
    (Rot : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H)
    (S : Option {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)} → SectorData H)
    (hS : ∀ o, A.IsIrreducibleRep (S o).π)
    (h₁ : ∃ j₁ : (S none).K →ₗᵢ[ℂ] F,
      LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ ∧
      ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ ξ,
        j₁ ((S none).π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) ξ) =
          c x (c x' (j₁ ξ)))
    (h₂ : ∀ σ, ∃ j₂ : (S (some σ)).K →ₗᵢ[ℂ] F₂, (∀ ξ, ξ ∈ Set.range j₂ ↔ Q ξ = σ.1 • ξ) ∧
      ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
          (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
            j₂ ((S (some σ)).π I
              (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) ξ) =
                c₂ (B y) (c₂ (B y') (j₂ ξ))) :
    A.IsCompleteSectorList (SectorData.withVacuum Rot X₀ S) := sorry

/-- The headline for every `n ≥ 1`: a net of the even part of `n` real free fermions exists, with a complete
list of its irreducible locally normal representations. The weights are `0`, `1/2` and `n/16`, the last one twice
for even `n` and once for odd `n`. -/
theorem exists_completeSectorList_multiplet (n : ℕ) (hn : 0 < n) :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : Option {σ : ℤˣ // σ = 1 ∨ Even n} → SectorData H)
      (V : ∀ o, mobiusCover →* unitary ((S o).K →L[ℂ] (S o).K)),
      let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
      let h : Option {σ : ℤˣ // σ = 1 ∨ Even n} → ℝ := fun o ↦ o.elim (1 / 2) fun _ ↦ n / 16
      (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (c : (ℓ^ (Fin n)) →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F), IsFockRep c Ω ∧ IsEvenPart c Ω j ∧
          j A.vacuum = Ω ∧
          ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace (Fin n) I)) ∧
      (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
        HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
      (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
      (∀ o, A.IsMobiusSector (S o).π (V o) ∧ HasTraceClassHeat (V o) ∧ HasConformalWeight (V o) (h o) ∧
        (S o).spin = h o ∧ (∀ x, (S o).U x = V o (rot x)) ∧
        ∀ x : ℝ, ((S o).U x : (S o).K →L[ℂ] (S o).K) = stripUnitary (S o).X (2 * Real.pi * x)) ∧
      A.toCircleNet.IsCompleteSectorList (SectorData.withVacuum Rot X₀ S) := sorry

end CftAnyons

/-! ### Module 7: `graded-centre-simples` -/

namespace CategoryTheory.Center
open CategoryTheory CftAnyons GradedHilb ExactPairing ContinuousLinearMap CftAnyons.mobiusCover MonoidalCategory

/-- Over the graded Hilbert spaces of a finite commutative group the pairs of an element and a character are
all simple objects of the unitary centre, each once. -/
theorem existsUnique_character_of_simple {G : Type*} [CommGroup G] [Finite G]
    (z : G × (G →* Circle) → Puncture (GradedHilb G))
    (hz : ∀ p, ∃ b : HalfBraiding (point p.1), (z p).obj.obj = ⟨point p.1, b⟩ ∧
      ∀ (X : GradedHilb G) (x : (point p.1 ⊗ X).ι) (y : (X ⊗ point p.1).ι),
        mat (b.β X).hom x y = if x.2 = y.1 then (p.2 (X.deg x.2) : ℂ) else 0) :
    (∀ p, Simple (z p).obj) ∧
      ∀ Z : (Center.isUnitary (GradedHilb G)).FullSubcategory, Simple Z → ∃! p, Nonempty (Z ≅ (z p).obj) := sorry

/-! ### Module 8: `centre-matched-sectors` -/

/-- The even part of `16 m` real free fermions: the list of sectors is complete, and it is matched one to one
with all simple objects of the unitary centre, with equal twists. The twists alone do not fix the match. -/
theorem exists_completeSectorList_centre (m : ℕ) (hm : 0 < m) :
    ∃ (u : UnitSite (GradedHilb (Multiplicative (ZMod 2))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 2)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Fin 3 → Puncture (GradedHilb (Multiplicative (ZMod 2))))
      (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H) (S : Fin 3 → SectorData H)
      (V : ∀ i, mobiusCover →* unitary ((S i).K →L[ℂ] (S i).K)),
      let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
      let z : Option (Fin 3) → Puncture (GradedHilb (Multiplicative (ZMod 2))) := fun o ↦ o.elim Puncture.unit ζ
      -- the net
      (∃ (F : Type) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F) (_ : CompleteSpace F)
        (c : (PiLp 2 fun _ : Fin (16 * m) ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)) (Ω : F) (j : H →ₗᵢ[ℂ] F),
          IsFockRep c Ω ∧ IsEvenPart c Ω j ∧ j A.vacuum = Ω ∧
          ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace (Fin (16 * m)) I)) ∧
      (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
        HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
      (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
      -- the sectors, and that they are all
      (∀ i, A.IsMobiusSector (S i).π (V i) ∧ HasTraceClassHeat (V i) ∧
        HasConformalWeight (V i) (![1 / 2, (m : ℝ), (m : ℝ)] i) ∧ (S i).spin = ![1 / 2, (m : ℝ), (m : ℝ)] i ∧
        (∀ x, (S i).U x = V i (rot x)) ∧
        ∀ x : ℝ, ((S i).U x : (S i).K →L[ℂ] (S i).K) = stripUnitary (S i).X (2 * Real.pi * x)) ∧
      A.toCircleNet.IsCompleteSectorList (SectorData.withVacuum Rot X₀ S) ∧
      -- the punctures, and that they are all simple objects of the unitary centre
      (∀ o, Simple (z o).obj) ∧
      (∀ Z : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 2)))).FullSubcategory, Simple Z →
        ∃! o, Nonempty (Z ≅ (z o).obj)) ∧
      IsTwistMatching z (fun o ↦ o.elim 0 ![1 / 2, (m : ℝ), (m : ℝ)]) ∧
      -- one sequence of lattice models for the whole list
      IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀ S ζ := sorry

end CategoryTheory.Center
