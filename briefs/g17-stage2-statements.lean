import CftAnyons.Defs.FermionicLocalisation
import CftAnyons.Defs.EvenAlgebra
import CftAnyons.Defs.FockRepresentation
import CftAnyons.Defs.MobiusSector
import CftAnyons.Defs.MajoranaMultipletSpace
import CftAnyons.Defs.RamondVector
import CftAnyons.Defs.RamondAction
import CftAnyons.Defs.LocalMobiusNet
import CftAnyons.Results.Nets.MobiusSectorsRealised
import CftAnyons.Results.Fusion.CyclicPunctures

open ContinuousLinearMap
namespace CftAnyons
open mobiusCover
universe w
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
local notation "ℓ" => lp (fun _ : ℕ ↦ ℂ) 2
local notation "ℓ^" ι => PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2

/-- new definition: `B` puts the vectors of the real periodic functions of several fermions into a complex
Hilbert space, complex linear away from the mean values, and leaves out at most one real direction.
Only the restriction of `B` to vectors with real mean values has a meaning: nothing is said about its values
on the imaginary parts of the mean values. -/
structure IsRamondFrame {ι : Type*} [Fintype ι] {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    (B : (ℓ^ ι) →L[ℝ] h) : Prop where
  norm_map : ∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → ‖B y‖ = ‖y‖
  map_I_smul : ∀ y : ℓ^ ι, (∀ i, y i 0 = 0) → B (Complex.I • y) = Complex.I • B y
  defect : ∀ u v : h, (∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → (inner ℂ (B y) u).re = 0 ∧ (inner ℂ (B y) v).re = 0) →
    ∃ s t : ℝ, (s ≠ 0 ∨ t ≠ 0) ∧ s • u + t • v = 0

section frame
variable {ι : Type} [Fintype ι]

theorem exists_isRamondFrame (ι : Type) [Fintype ι] [Nonempty ι] :
    ∃ (κ : Type) (B : (ℓ^ ι) →L[ℝ] lp (fun _ : κ ↦ ℂ) 2), IsRamondFrame B := sorry

theorem IsRamondFrame.even_card_iff {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B) :
    Even (Fintype.card ι) ↔ ∀ v, ∃ y : ℓ^ ι, (∀ i, (y i 0).im = 0) ∧ B y = v := sorry

/-- For an odd number of fermions one real direction is left out. -/
theorem IsRamondFrame.exists_missing {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B) (hι : ¬ Even (Fintype.card ι)) :
    ∃ d : h, ‖d‖ = 1 ∧ (∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → (inner ℂ (B y) d).re = 0) ∧
      ∀ v : h, ∃ (y : ℓ^ ι) (t : ℝ), (∀ i, (y i 0).im = 0) ∧ v = B y + t • d := sorry

/-- A frame extends to a real isometry of the whole one-particle space, with `card ι / 2` further modes. -/
theorem IsRamondFrame.exists_isometry {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B) :
    ∃ R : (ℓ^ ι) ≃ₗᵢ[ℝ] WithLp 2 (EuclideanSpace ℂ (Fin (Fintype.card ι / 2)) × h),
      (∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → R y = WithLp.toLp 2 (0, B y)) ∧
      (∀ (κ : Type) (e : HilbertBasis κ ℂ (ℓ^ ι)),
        Summable fun k ↦ ‖R (e k) + Complex.I • R (Complex.I • e k)‖ ^ 2) ∧
      ∀ (w : EuclideanSpace ℂ (Fin (Fintype.card ι / 2))) (v : h),
        (∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → (inner ℂ (B y) v).re = 0) →
          ∀ i, ∃ t : ℝ, (R.symm (WithLp.toLp 2 (w, v))) i = lp.single 2 0 (t * Complex.I) := sorry

/-- The covering group acts on the Fock space of `n` copies of the one-particle space. -/
theorem IsFockRep.exists_ramond_representation_multiplet {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    [CompleteSpace F] {c : (ℓ^ ι) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    ∃ V : mobiusCover →* unitary (F →L[ℂ] F),
      (∀ ξ : F, Continuous fun g ↦ (V g : F →L[ℂ] F) ξ) ∧
      (∀ (g : mobiusCover) (r : ℓ →L[ℝ] ℓ), IsRamondAction g r →
        ∀ y y' : ℓ^ ι, (∀ i, y' i = r (y i)) → (V g : F →L[ℂ] F) * c y = c y' * (V g : F →L[ℂ] F)) ∧
      (∀ P : F →L[ℂ] F, P Ω = Ω → (∀ y, P * c y = -(c y * P)) → ∀ g, Commute P (V g : F →L[ℂ] F)) ∧
      ∀ x : ℝ, (V (rot x) : F →L[ℂ] F) Ω =
        Complex.exp (2 * Real.pi * (Fintype.card ι / 16) * x * Complex.I) • Ω := sorry

theorem IsFockRep.exists_rotation_basis {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {κ : Type*} (e : HilbertBasis κ ℂ h) (ε : κ → ℝ)
    {D : ℝ → h →L[ℂ] h} (hD : ∀ x k, D x (e k) = Complex.exp (2 * Real.pi * ε k * x * Complex.I) • e k)
    {A : ℝ → unitary (F →L[ℂ] F)}
    (hA : ∀ x f, (A x : F →L[ℂ] F) * c f = c (D x f) * (A x : F →L[ℂ] F)) :
    ∃ (z : ℝ → ℂ) (b : HilbertBasis (Finset κ) ℂ F), b ∅ = Ω ∧
      (∀ {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (j : H →ₗᵢ[ℂ] F), IsEvenPart c Ω j → ∀ S : Finset κ,
          (Even S.card → b S ∈ Set.range j) ∧
          (¬ Even S.card → b S ∈ (LinearMap.range j.toLinearMap)ᗮ)) ∧
      ∀ x S, (A x : F →L[ℂ] F) (b S) =
        (z x * Complex.exp (2 * Real.pi * (∑ k ∈ S, ε k : ℝ) * x * Complex.I)) • b S := sorry

theorem phase_eq_of_two_bases {I J F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
    (b : HilbertBasis I ℂ F) (b' : HilbertBasis J ℂ F) {T : ℝ → F →L[ℂ] F} {s : ℝ} {z : ℝ → ℂ}
    {E : I → ℝ} {E' : J → ℝ} (hE : ∀ i, 0 ≤ E i) (hE' : ∀ j, 0 ≤ E' j)
    {i₀ : I} (hi₀ : E i₀ = 0) {j₀ : J} (hj₀ : E' j₀ = 0)
    (hT : ∀ x i, T x (b i) = Complex.exp (2 * Real.pi * (s + E i) * x * Complex.I) • b i)
    (hT' : ∀ x j, T x (b' j) = (z x * Complex.exp (2 * Real.pi * E' j * x * Complex.I)) • b' j) (x : ℝ) :
    z x = Complex.exp (2 * Real.pi * s * x * Complex.I) := sorry

theorem hasTraceClassHeat_of_basis {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : mobiusCover →* unitary (K →L[ℂ] K)} (b : HilbertBasis κ ℂ K) (E : κ → ℝ)
    (hV : ∀ x k, (V (rot x) : K →L[ℂ] K) (b k) = Complex.exp (2 * Real.pi * E k * x * Complex.I) • b k)
    (hs : ∀ t : ℝ, 0 < t → Summable fun k ↦ Real.exp (-(t * E k))) : HasTraceClassHeat V := sorry

theorem coverWeightSpace_ne_bot_iff_of_basis {κ K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : mobiusCover →* unitary (K →L[ℂ] K)} (b : HilbertBasis κ ℂ K) (E : κ → ℝ)
    (hV : ∀ x k, (V (rot x) : K →L[ℂ] K) (b k) = Complex.exp (2 * Real.pi * E k * x * Complex.I) • b k)
    (a : ℝ) : coverWeightSpace V a ≠ ⊥ ↔ ∃ k, E k = a := sorry

/-- the covering group acts on the whole Fock space of the frame. -/
theorem IsRamondFrame.exists_representation [Nonempty ι] {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) :
    ∃ V : mobiusCover →* unitary (F →L[ℂ] F),
      (∀ ξ : F, Continuous fun g ↦ (V g : F →L[ℂ] F) ξ) ∧
      (∀ (g : mobiusCover) (r : ℓ →L[ℝ] ℓ), IsRamondAction g r →
        ∀ y y' : ℓ^ ι, (∀ i, (y i 0).im = 0) → (∀ i, y' i = r (y i)) →
          (V g : F →L[ℂ] F) * c (B y) = c (B y') * (V g : F →L[ℂ] F)) ∧
      (∀ P : F →L[ℂ] F, P Ω = Ω → (∀ f, P * c f = -(c f * P)) → ∀ g, Commute P (V g : F →L[ℂ] F)) ∧
      HasTraceClassHeat V ∧ HasConformalWeight V (Fintype.card ι / 16) ∧
      ∀ x : ℝ, (V (rot x) : F →L[ℂ] F) Ω =
        Complex.exp (2 * Real.pi * (Fintype.card ι / 16) * x * Complex.I) • Ω := sorry

theorem IsRamondFrame.exists_extension {h : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h]
    [CompleteSpace h] [Nonempty ι] {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B) (I : ProperArc) {a : ℝ}
    (ha : circleTurnPoint a ∉ (I : Set (OnePoint ℝ))) :
    ∃ S : (ℓ^ ι) ≃ₗᵢ[ℝ] h,
      (∀ x ∈ majoranaMultipletSpace ι I, ∀ y : ℓ^ ι, (∀ i, IsRamondCut a (x i) (y i)) → S x = B y) ∧
      ∀ (κ : Type) (e : HilbertBasis κ ℂ (ℓ^ ι)),
        Summable fun k ↦ ‖S (e k) + Complex.I • S (Complex.I • e k)‖ ^ 2 := sorry

/-- An operator that commutes with the pairs of fields of every arc commutes with all pairs. -/
theorem IsRamondFrame.commute_pairs {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nonempty ι]
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {T : F →L[ℂ] F}
    (hT : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → Commute T (c (B y) * c (B y')))
    {y y' : ℓ^ ι} (hy : ∀ i, (y i 0).im = 0) (hy' : ∀ i, (y' i 0).im = 0) :
    Commute T (c (B y) * c (B y')) := sorry

/-- `T` commutes with the parity and with the pairs of fields of every arc. -/
theorem IsRamondFrame.eq_smul_add_smul {h F : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] [Nonempty ι]
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {P : F →L[ℂ] F}
    (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P)) {T : F →L[ℂ] F} (hTP : Commute P T)
    (hT : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → Commute T (c (B y) * c (B y'))) :
    ∃ z w : ℂ, T = z • 1 + w • P := sorry

theorem exists_isMobiusSector_ramondMultiplet (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H h₂ F₂ K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : (ℓ^ ι) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω) {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j)
    {B : (ℓ^ ι) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂) {P : F₂ →L[ℂ] F₂}
    (hP : P Ω₂ = Ω₂) (hPc : ∀ f, P * c₂ f = -(c₂ f * P)) {j₂ : K →ₗᵢ[ℂ] F₂} {σ : ℤˣ}
    (hj₂ : ∀ ξ, ξ ∈ Set.range j₂ ↔ P ξ = σ • ξ) (hσ : σ = 1 ∨ Even (Fintype.card ι))
    {A : LocalMobiusNet H} (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I))
    (hU : ∀ (m : PSL) (s : ℓ →L[ℂ] ℓ) (r : (ℓ^ ι) →L[ℂ] (ℓ^ ι)) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : ℓ), s x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      (∀ x i, r x i = s (x i)) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (Fintype.card ι / 16) ∧
      ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
        ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
          (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
            j₂ (π I (adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap) ξ) =
              c₂ (B y) (c₂ (B y') (j₂ ξ)) := sorry

/-- circle sign: `π` acts by pairs of periodic fields, `π'` by pairs of the original fields. -/
theorem eq_zero_of_ramond_of_multiplet {ι : Type} [Fintype ι] [Nonempty ι]
    {F H h₂ F₂ K K' : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {c : (ℓ^ ι) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {B : (ℓ^ ι) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} {j' : K' →ₗᵢ[ℂ] F} {q : (ℓ^ ι) → (ℓ^ ι) → (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hπ : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
          j₂ (π I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₂ ξ)))
    (hπ' : ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ ξ,
      j' (π' I (q x x') ξ) = c x (c x' (j' ξ)))
    {T : K →L[ℂ] K'} (hT : ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I,
      T ∘L π I (q x x') = π' I (q x x') ∘L T) : T = 0 := sorry

/-- even number of fermions: the two parts are not equivalent. -/
theorem IsRamondFrame.eq_zero_of_even_of_odd {ι : Type} [Fintype ι] [Nonempty ι] (hι : Even (Fintype.card ι))
    {H h₂ F₂ K K' : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
    [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [NormedAddCommGroup K'] [InnerProductSpace ℂ K'] [CompleteSpace K']
    {B : (ℓ^ ι) →L[ℝ] h₂} (hB : IsRamondFrame B)
    {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂} (hc₂ : IsFockRep c₂ Ω₂)
    {j₂ : K →ₗᵢ[ℂ] F₂} (hj₂ : IsEvenPart c₂ Ω₂ j₂) {j₃ : K' →ₗᵢ[ℂ] F₂}
    (hj₃ : LinearMap.range j₃.toLinearMap = (LinearMap.range j₂.toLinearMap)ᗮ)
    {q : (ℓ^ ι) → (ℓ^ ι) → (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {π' : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')}
    (hπ : ∀ (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
      ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
        (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) →
          (∀ ξ, j₂ (π I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₂ ξ))) ∧
          ∀ ξ, j₃ (π' I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₃ ξ)))
    {T : K →L[ℂ] K'} (hT : ∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I,
      T ∘L π I (q x x') = π' I (q x x') ∘L T) : T = 0 := sorry

/-- two frames give the same pair of parts up to a unitary. For an even number of fermions the unitary may
exchange the two parts, so the pair does not depend on the frame, but the label `σ` does. -/
theorem IsRamondFrame.exists_equiv [Nonempty ι] {h h' F F' : Type*} [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup h'] [InnerProductSpace ℂ h'] [CompleteSpace h']
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup F'] [InnerProductSpace ℂ F'] [CompleteSpace F']
    {B : (ℓ^ ι) →L[ℝ] h} (hB : IsRamondFrame B) {B' : (ℓ^ ι) →L[ℝ] h'} (hB' : IsRamondFrame B')
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {c' : h' →ₗ[ℝ] (F' →L[ℂ] F')} {Ω' : F'} (hc' : IsFockRep c' Ω')
    {P : F →L[ℂ] F} (hP : P Ω = Ω) (hPc : ∀ f, P * c f = -(c f * P))
    {P' : F' →L[ℂ] F'} (hP' : P' Ω' = Ω') (hPc' : ∀ f, P' * c' f = -(c' f * P')) :
    ∃ (U : F ≃ₗᵢ[ℂ] F') (σ : ℤˣ), (¬ Even (Fintype.card ι) → σ = 1) ∧ (∀ y : ℓ^ ι, (∀ i, (y i 0).im = 0) → ∀ ξ, U (c (B y) ξ) = c' (B' y) (U ξ)) ∧
      ∀ ξ, U (P ξ) = σ • P' (U ξ) := sorry
end frame

open CategoryTheory CategoryTheory.Center GradedHilb CategoryTheory.ExactPairing in
/-- For one fermion this contains `ramond-sectors-realised.realised` up to the choice of the frame, which is
the identity there. That module stays as it is. -/
theorem realised (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι] :
    ∃ (u : UnitSite (GradedHilb (Multiplicative (ZMod 16))))
      (D' : (Center.isUnitary (GradedHilb (Multiplicative (ZMod 16)))).FullSubcategory)
      (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1) (_ : @IsStandard _ _ _ _ _ _ P)
      (ζ : Option {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)} → Puncture (GradedHilb (Multiplicative (ZMod 16)))),
      u.power = 1 ∧ IsGeneratingSite u.unitaryObj.obj.1 ∧ IsCentralPairing u.unitaryObj D' ∧
      (ζ none).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd 8) ∧
      (∀ σ, (ζ (some σ)).obj.obj.1 = GradedHilb.point (Multiplicative.ofAdd ((σ.1 : ℤ) : ZMod 16))) ∧
      IsTwistMatching (fun o : Option (Option {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)}) ↦ o.elim Puncture.unit ζ)
        (fun o ↦ o.elim 0 fun o ↦ o.elim (1 / 2 : ℝ) fun _ ↦ Fintype.card ι / 16) ∧
      ∀ {F H K₁ F₂ : Type w} {K₂ : {σ : ℤˣ // σ = 1 ∨ Even (Fintype.card ι)} → Type w} {h₂ : Type*}
        [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
        [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        [NormedAddCommGroup K₁] [InnerProductSpace ℂ K₁] [CompleteSpace K₁]
        [NormedAddCommGroup F₂] [InnerProductSpace ℂ F₂] [CompleteSpace F₂]
        [∀ σ, NormedAddCommGroup (K₂ σ)] [∀ σ, InnerProductSpace ℂ (K₂ σ)] [∀ σ, CompleteSpace (K₂ σ)]
        [NormedAddCommGroup h₂] [InnerProductSpace ℂ h₂] [CompleteSpace h₂]
        {c : (ℓ^ ι) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F}, IsFockRep c Ω →
        ∀ {j : H →ₗᵢ[ℂ] F}, IsEvenPart c Ω j → ∀ {j₁ : K₁ →ₗᵢ[ℂ] F},
        LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ →
        ∀ {B : (ℓ^ ι) →L[ℝ] h₂}, IsRamondFrame B →
        ∀ {c₂ : h₂ →ₗ[ℝ] (F₂ →L[ℂ] F₂)} {Ω₂ : F₂}, IsFockRep c₂ Ω₂ →
        ∀ {Q : F₂ →L[ℂ] F₂}, Q Ω₂ = Ω₂ → (∀ f, Q * c₂ f = -(c₂ f * Q)) →
        ∀ {j₂ : ∀ σ, K₂ σ →ₗᵢ[ℂ] F₂}, (∀ σ ξ, ξ ∈ Set.range (j₂ σ) ↔ Q ξ = σ.1 • ξ) →
        ∃ (A : LocalMobiusNet H) (X₀ : H →L[ℂ] H)
          (π₁ : ProperArc → (H →L[ℂ] H) → (K₁ →L[ℂ] K₁)) (V₁ : mobiusCover →* unitary (K₁ →L[ℂ] K₁))
          (X₁ : K₁ →L[ℂ] K₁)
          (π₂ : ∀ σ, ProperArc → (H →L[ℂ] H) → (K₂ σ →L[ℂ] K₂ σ))
          (V₂ : ∀ σ, mobiusCover →* unitary (K₂ σ →L[ℂ] K₂ σ)) (X₂ : ∀ σ, K₂ σ →L[ℂ] K₂ σ),
          let Rot : ℝ → unitary (H →L[ℂ] H) := fun x ↦ A.U (mobiusRot (2 * Real.pi * x))
          let q : (ℓ^ ι) → (ℓ^ ι) → (H →L[ℂ] H) := fun x x' ↦
            adjoint j.toContinuousLinearMap ∘L (c x * c x') ∘L j.toContinuousLinearMap
          (∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I)) ∧
          j A.vacuum = Ω ∧
          (A.HasUniqueVacuum ∧ A.IsDiffeomorphismCovariant ∧ A.IsCompletelyRational ∧
            HasTraceClassRotationHeat A.U ∧ A.toCircleNet.IsHaagDual) ∧
          (∀ n : ℕ, ∀ ξ ∈ rotationWeightSpace A.U n, X₀ ξ = (Real.exp (-n) : ℂ) • ξ) ∧
          (∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x)) ∧
          (A.IsMobiusSector π₁ V₁ ∧ HasTraceClassHeat V₁ ∧ HasConformalWeight V₁ (1 / 2) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace V₁ a, X₁ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₁ (rot x) : K₁ →L[ℂ] K₁) = stripUnitary X₁ (2 * Real.pi * x)) ∧
          (∀ I : ProperArc, ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ ξ,
              j₁ (π₁ I (q x x') ξ) = c x (c x' (j₁ ξ))) ∧
          (∀ σ, A.IsMobiusSector (π₂ σ) (V₂ σ) ∧ HasTraceClassHeat (V₂ σ) ∧
            HasConformalWeight (V₂ σ) (Fintype.card ι / 16) ∧
            (∀ a : ℝ, ∀ ξ ∈ coverWeightSpace (V₂ σ) a, X₂ σ ξ = (Real.exp (-a) : ℂ) • ξ) ∧
            ∀ x : ℝ, (V₂ σ (rot x) : K₂ σ →L[ℂ] K₂ σ) = stripUnitary (X₂ σ) (2 * Real.pi * x)) ∧
          (∀ (σ) (I : ProperArc) (a : ℝ), circleTurnPoint a ∉ (I : Set (OnePoint ℝ)) →
            ∀ x ∈ majoranaMultipletSpace ι I, ∀ x' ∈ majoranaMultipletSpace ι I, ∀ y y' : ℓ^ ι,
              (∀ i, IsRamondCut a (x i) (y i)) → (∀ i, IsRamondCut a (x' i) (y' i)) → ∀ ξ,
                j₂ σ (π₂ σ I (q x x') ξ) = c₂ (B y) (c₂ (B y') (j₂ σ ξ))) ∧
          (∀ T : K₁ →L[ℂ] H, (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₁ I a = a ∘L T) → T = 0) ∧
          (∀ (σ) (T : K₂ σ →L[ℂ] H), (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ σ I a = a ∘L T) → T = 0) ∧
          (∀ (σ) (T : K₂ σ →L[ℂ] K₁),
            (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ σ I a = π₁ I a ∘L T) → T = 0) ∧
          (∀ (σ τ) (T : K₂ σ →L[ℂ] K₂ τ), σ ≠ τ →
            (∀ I : ProperArc, ∀ a ∈ A.algebras I, T ∘L π₂ σ I a = π₂ τ I a ∘L T) → T = 0) ∧
          SectorsRealised u.unitaryObj.obj.1 D'.obj.1 A.toCircleNet Rot X₀
            (fun o ↦ o.elim (⟨K₁, π₁, fun x ↦ V₁ (rot x), X₁, 1 / 2⟩ : SectorData H)
              fun σ ↦ ⟨K₂ σ, π₂ σ, fun x ↦ V₂ σ (rot x), X₂ σ, Fintype.card ι / 16⟩) ζ := sorry
end CftAnyons
