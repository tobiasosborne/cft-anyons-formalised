import CftAnyons.Defs.FermionicLocalisation
import CftAnyons.Defs.EvenAlgebra
import CftAnyons.Defs.FockRepresentation
import CftAnyons.Defs.MobiusSector
import CftAnyons.Results.Nets.MultipletDiffeos
import CftAnyons.Results.Nets.SpinorMobius
import CftAnyons.Results.Nets.MajoranaMultiplet
import CftAnyons.Results.Nets.MajoranaHeat
import CftAnyons.Results.Nets.MultipletCompletelyRational.Energies
import CftAnyons.ForMathlib.Ell2Basis

open ContinuousLinearMap
namespace CftAnyons
open mobiusCover
local notation "PSL" => Matrix.ProjectiveSpecialLinearGroup (Fin 2) ℝ
local notation "ℓ" => lp (fun _ : ℕ ↦ ℂ) 2

theorem IsFermionicLocalisation.exists_isMobiusSector_odd {h F H K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    (u : Matrix.SpecialLinearGroup (Fin 2) ℝ →* unitary (h →L[ℂ] h))
    (hneg : (u (-1) : h →L[ℂ] h) = -1)
    (hcont : ∀ x, Continuous fun g ↦ (u g : h →L[ℂ] h) x)
    (hu : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (S : Set (OnePoint ℝ)) (x : h),
      (u g : h →L[ℂ] h) x ∈ V ((fun p ↦ (g : PSL) • p) '' S) ↔ x ∈ V S)
    {κ : Type*} (e : HilbertBasis κ ℂ h) {E : κ → ℝ} (hE : ∀ k, 0 ≤ E k)
    (hrot : ∀ (θ : ℝ) (g : Matrix.SpecialLinearGroup (Fin 2) ℝ),
      (g : Matrix (Fin 2) (Fin 2) ℝ) =
        !![Real.cos (θ / 2), Real.sin (θ / 2); -Real.sin (θ / 2), Real.cos (θ / 2)] →
      ∀ k, (u g : h →L[ℂ] h) (e k) = Complex.exp (E k * θ * Complex.I) • e k)
    (hheat : ∀ t : ℝ, 0 < t → Summable fun S : Finset κ ↦ Real.exp (-(t * ∑ k ∈ S, E k)))
    {k₀ : κ} (hk₀ : ∀ k, E k₀ ≤ E k)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H} (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (V I))
    (hU : ∀ (g : Matrix.SpecialLinearGroup (Fin 2) ℝ) (W : F →L[ℂ] F),
      W Ω = Ω → (∀ f, W * c f = c ((u g : h →L[ℂ] h) f) * W) →
        ∀ x, j ((A.U (g : PSL) : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (T : mobiusCover →* unitary (K →L[ℂ] K))
      (b : HilbertBasis {S : Finset κ // ¬ Even S.card} ℂ K),
      A.IsMobiusSector π T ∧ HasTraceClassHeat T ∧ HasConformalWeight T (E k₀) ∧
      (∀ (x : ℝ) (S : {S : Finset κ // ¬ Even S.card}), (T (rot x) : K →L[ℂ] K) (b S) =
        Complex.exp (2 * Real.pi * (∑ k ∈ S.1, E k : ℝ) * x * Complex.I) • b S) ∧
      ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
        j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
          c f (c g (j₁ x)) := by
  sorry

theorem IsFermionicLocalisation.eq_zero_of_intertwines_odd {h F H K : Type*}
    [NormedAddCommGroup h] [InnerProductSpace ℂ h] [CompleteSpace h] [Nontrivial h]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {V : Set (OnePoint ℝ) → ClosedSubmodule ℝ h} (hV : IsFermionicLocalisation V)
    {c : h →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : ∀ I : ProperArc, ∀ f ∈ V I, ∀ g ∈ V I, ∀ x,
      j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
        c f (c g (j₁ x)))
    {T : K →L[ℂ] H} (hT : ∀ I : ProperArc, ∀ a ∈ evenAlgebra c j (V I), T ∘L π I a = a ∘L T) :
    T = 0 := by
  sorry

/-- multiplet: the only new hypothesis form, one operator `s` in every copy -/
theorem exists_isMobiusSector_multipletOdd (ι : Type) [Fintype ι] [DecidableEq ι] [Nonempty ι]
    {F H K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaMultipletSpace ι I))
    (hU : ∀ (m : PSL) (s : ℓ →L[ℂ] ℓ)
      (r : (PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2) →L[ℂ] PiLp 2 fun _ : ι ↦ lp (fun _ : ℕ ↦ ℂ) 2)
      (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : ℓ),
        s x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      (∀ x i, r x i = s (x i)) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 2) ∧
      ∀ I : ProperArc, ∀ f ∈ majoranaMultipletSpace ι I, ∀ g ∈ majoranaMultipletSpace ι I, ∀ x,
        j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
          c f (c g (j₁ x)) := by
  obtain ⟨v, hneg, hcont, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨e, he⟩ := exists_hilbertBasis_multiplet ι
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  obtain ⟨π, T, -, h₁, h₂, h₃, -, h₄⟩ :=
    (isFermionicLocalisation_majoranaMultipletSpace ι).exists_isMobiusSector_odd
      (v.unitaryPiLp ι)
      (ContinuousLinearMap.ext fun x ↦ PiLp.ext fun i ↦ congr($hneg (x i)))
      (fun x ↦ (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ hcont (x i)))
      (fun g S x ↦ forall_congr' fun i ↦ hsupp g S (x i)) e
      (E := fun k ↦ (k.1 : ℝ) + 1 / 2) (fun k ↦ by positivity)
      (fun θ g hg k ↦ by
        rw [he k.1 k.2]
        refine PiLp.ext fun i ↦ ?_
        rw [MonoidHom.unitaryPiLp_apply]
        by_cases hi : i = k.2
        · subst hi; simpa using hrot θ g hg k.1
        · simp [hi])
      (fun t ht ↦ summable_exp_neg_sum_half_integer_multiplet ι ht) (k₀ := (0, i₀))
      (fun k ↦ by simp) hc hj hj₁ hA
      (fun g W hW hWc ↦ hU g (v g) _ W (hsupp g) (fun _ _ ↦ rfl) hW hWc)
  exact ⟨π, T, h₁, h₂, by simpa using h₃, h₄⟩

/-- the verified output of majorana-odd-weight, from the general theorem -/
theorem exists_isMobiusSector_majoranaOdd' {F H K : Type*}
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    {c : lp (fun _ : ℕ ↦ ℂ) 2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} (hc : IsFockRep c Ω)
    {j : H →ₗᵢ[ℂ] F} (hj : IsEvenPart c Ω j) {j₁ : K →ₗᵢ[ℂ] F}
    (hj₁ : LinearMap.range j₁.toLinearMap = (LinearMap.range j.toLinearMap)ᗮ)
    {A : LocalMobiusNet H}
    (hA : ∀ I : ProperArc, A.algebras I = evenAlgebra c j (majoranaSpace (I : Set (OnePoint ℝ))))
    (hU : ∀ (m : PSL) (r : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2) (W : F →L[ℂ] F),
      (∀ (S : Set (OnePoint ℝ)) (x : lp (fun _ : ℕ ↦ ℂ) 2),
        r x ∈ majoranaSpace ((fun p ↦ m • p) '' S) ↔ x ∈ majoranaSpace S) →
      W Ω = Ω → (∀ f, W * c f = c (r f) * W) → ∀ x, j ((A.U m : H →L[ℂ] H) x) = W (j x)) :
    ∃ (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (V : mobiusCover →* unitary (K →L[ℂ] K)),
      A.IsMobiusSector π V ∧ HasTraceClassHeat V ∧ HasConformalWeight V (1 / 2) ∧
      ∀ I : ProperArc, ∀ f ∈ majoranaSpace (I : Set (OnePoint ℝ)),
        ∀ g ∈ majoranaSpace (I : Set (OnePoint ℝ)), ∀ x,
          j₁ (π I (adjoint j.toContinuousLinearMap ∘L (c f * c g) ∘L j.toContinuousLinearMap) x) =
            c f (c g (j₁ x)) := by
  obtain ⟨u, hneg, hcont, hsupp, hrot⟩ := exists_spinor_mobius
  obtain ⟨π, T, -, h₁, h₂, h₃, -, h₄⟩ :=
    isFermionicLocalisation_majoranaSpace.exists_isMobiusSector_odd u hneg hcont hsupp (ell2Basis ℕ)
      (E := fun n ↦ (n : ℝ) + 1 / 2) (fun n ↦ by positivity)
      (fun θ g hg n ↦ by simpa [ell2Basis_apply] using hrot θ g hg n)
      (fun t ht ↦ summable_exp_neg_sum_half_integer ht) (k₀ := 0) (fun n ↦ by simp)
      hc hj hj₁ hA (fun g W ↦ hU g (u g) W (hsupp g))
  exact ⟨π, T, h₁, h₂, by simpa using h₃, h₄⟩

end CftAnyons
