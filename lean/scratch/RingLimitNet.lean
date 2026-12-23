module
public import CftAnyons.Defs.MajoranaRing
public import CftAnyons.Defs.FockRepresentation
public import CftAnyons.Defs.EvenAlgebra
public import CftAnyons.Defs.CircleNet
public import CftAnyons.Defs.LimitNet
public import CftAnyons.Defs.LocalInteraction
public import CftAnyons.Defs.TimeTranslate
public import CftAnyons.Results.Limits.LatticeLimitNet
public import Mathlib.Topology.Instances.AddCircle.Defs
public import Mathlib.Analysis.Normed.Group.AddCircle

public section
open ContinuousLinearMap Filter Topology
open scoped ENNReal InnerProductSpace
namespace CftAnyons

/-! ### majorana-ring-limit-net -/

section one
variable {F K : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- interaction: the ring as a local interaction on the circle of circumference one. -/
theorem exists_majoranaRingInteraction {r : ℕ} (hr : 0 < r)
    {c : MajoranaRingModes r →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : K →ₗᵢ[ℂ] F}
    (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j) :
    ∃ Φ : LocalInteraction (AddCircle (1 : ℝ)) K (Fin (4 * r)),
      (∀ S, Φ.alg S = (evenAlgebra c j {f | ∃ x < 4 * r,
        ((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)) ∈ S ∧ f = majoranaSite r x}).toStarSubalgebra) ∧
      (∀ x, Φ.supp x = {((x / (4 * r) : ℝ) : AddCircle (1 : ℝ)),
        (((x + 1) / (4 * r) : ℝ) : AddCircle (1 : ℝ))}) ∧
      (∀ x : Fin (4 * r), Φ.term x = adjoint j.toContinuousLinearMap ∘L
        ((-(r / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
          (c (majoranaSite r x) * c (majoranaSite r (x + 1))))) ∘L j.toContinuousLinearMap) ∧
      Φ.hamiltonian Set.univ - ((r / Real.pi * majoranaRingGroundEnergy (4 * r) : ℝ) : ℂ) • 1 =
        majoranaRingGenerator r c j := sorry
end one

section family
variable {F H : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {c : TwoBranchL2 →ₗ[ℝ] (F →L[ℂ] F)} {Ω : F} {j : H →ₗᵢ[ℂ] F}
  {F' K : ℕ → Type*} [∀ r, NormedAddCommGroup (F' r)] [∀ r, InnerProductSpace ℂ (F' r)]
  [∀ r, CompleteSpace (F' r)] [∀ r, NormedAddCommGroup (K r)] [∀ r, InnerProductSpace ℂ (K r)]
  [∀ r, FiniteDimensional ℂ (K r)] [∀ r, CompleteSpace (K r)]
  {c' : ∀ r, MajoranaRingModes r →ₗ[ℝ] (F' r →L[ℂ] F' r)} {Ω' : ∀ r, F' r}
  {j' : ∀ r, K r →ₗᵢ[ℂ] F' r}

/-- local -/
theorem isUniformlyLocal_majoranaRing (hc' : ∀ r, IsFockRep (c' r) (Ω' r))
    {Φ : ∀ k, LocalInteraction (AddCircle (1 : ℝ)) (K (k + 1)) (Fin (4 * (k + 1)))}
    (hsupp : ∀ k x, (Φ k).supp x = {((x / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ)),
        (((x + 1) / (4 * (k + 1)) : ℝ) : AddCircle (1 : ℝ))})
    (hterm : ∀ k x, (Φ k).term x = adjoint (j' (k + 1)).toContinuousLinearMap ∘L
        ((-(((k + 1 : ℕ) : ℂ) / (2 * Real.pi)) : ℂ) • (1 + Complex.I •
          (c' (k + 1) (majoranaSite (k + 1) x) * c' (k + 1) (majoranaSite (k + 1) (x + 1))))) ∘L
            (j' (k + 1)).toContinuousLinearMap) :
    LocalInteraction.IsUniformlyLocal Φ atTop (fun k ↦ 1 / (4 * (k + 1)))
      1 (1 / (4 * Real.pi)) 3 := sorry

/-- net: the limit net of the ring is the net of the even part of two Majorana branches. -/
theorem limitNet_majoranaRing_eq (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    (P : HeatLimit atTop (fun k ↦ K (k + 1)) H H) (hP : P.emb = fun k ↦ V (k + 1))
    (hP' : P.limitEmb = LinearIsometry.id)
    {𝓐 : ∀ k, Set (AddCircle (1 : ℝ)) → StarSubalgebra ℂ (K (k + 1) →L[ℂ] K (k + 1))}
    (h𝓐 : ∀ k S, 𝓐 k S = (evenAlgebra (c' (k + 1)) (j' (k + 1)) {f | ∃ x < 4 * (k + 1),
        ((x / (4 * ((k + 1 : ℕ) : ℝ)) : ℝ) : AddCircle (1 : ℝ)) ∈ S ∧
          f = majoranaSite (k + 1) x}).toStarSubalgebra)
    (I : ProperArc) :
    P.limitNet 𝓐 (circleTurnPoint_periodic.lift ⁻¹' (I : Set (OnePoint ℝ))) =
      evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ))) := sorry

/-- The consequence for the dynamics, derived: finite propagation from the lattice. -/
theorem timeTranslate_mem_of_ring (hc : IsFockRep c Ω) (hj : IsEvenPart c Ω j)
    (hc' : ∀ r, IsFockRep (c' r) (Ω' r)) (hj' : ∀ r, IsEvenPart (c' r) (Ω' r) (j' r))
    (U : ∀ r, F' r →ₗᵢ[ℂ] F) (hU : ∀ r, U r (Ω' r) = Ω)
    (hUc : ∀ r f x, U r (c' r f x) = c (majoranaRingEmbedding r f) (U r x))
    (V : ∀ r, K r →ₗᵢ[ℂ] H) (hV : ∀ r x, j (V r x) = U r (j' r x))
    {X : H →L[ℂ] H}
    (hX : ∃ P : HeatLimit atTop K H H,
      (∀ r, P.heat r = NormedSpace.exp ((-(1 : ℝ) : ℂ) • majoranaRingGenerator r (c' r) (j' r))) ∧
        P.limitHeat = X ∧ P.emb = V ∧ P.limitEmb = LinearIsometry.id)
    (I J : ProperArc) (t : ℝ)
    (hIJ : Metric.cthickening (3 * Real.exp 1 / (2 * Real.pi) * |t|)
      (circleTurnPoint_periodic.lift ⁻¹' (I : Set (OnePoint ℝ))) ⊆
        circleTurnPoint_periodic.lift ⁻¹' (J : Set (OnePoint ℝ)))
    {T : H →L[ℂ] H} (hT : T ∈ evenAlgebra c j (twoBranchSpace (I : Set (OnePoint ℝ)))) :
    timeTranslate X t T ∈ evenAlgebra c j (twoBranchSpace (J : Set (OnePoint ℝ))) := by
  obtain ⟨P, hP, rfl, rfl, hPe⟩ := hX
  choose Φ hΦ hs ht hg using fun k : ℕ ↦
    exists_majoranaRingInteraction k.succ_pos (hc' (k + 1)) (hj' (k + 1))
  have hloc := isUniformlyLocal_majoranaRing (j' := j') hc' (Φ := Φ)
    (fun k x ↦ by rw [hs]; push_cast; rfl) (fun k x ↦ by rw [ht])
  let Q := P.comap (fun k : ℕ ↦ k + 1) (tendsto_add_atTop_nat 1)
  have hnet := limitNet_majoranaRing_eq hc hj hc' hj' U hU hUc P.emb hV Q rfl hPe
    (𝓐 := fun k ↦ (Φ k).alg) hΦ
  rw [← hnet] at hT ⊢
  have hopen : IsOpen (circleTurnPoint_periodic.lift ⁻¹' (J : Set (OnePoint ℝ))) :=
    J.isOpen.preimage (continuous_circleTurnPoint.quotient_lift _)
  have := Q.timeTranslate_mem_limitNet hloc one_pos
    (fun k ↦ ((k + 1 : ℕ) : ℝ) / Real.pi * majoranaRingGroundEnergy (4 * (k + 1)))
    (fun k ↦ by
      rw [hg k]
      change P.heat (k + 1) = _
      rw [hP]
      congr 1
      ext x
      simp) hopen t ?_ hT
  · change timeTranslate Q.limitHeat t T ∈ _
    simpa using this
  · convert hIJ using 2
    field_simp
    push_cast
    ring

end family
end CftAnyons
