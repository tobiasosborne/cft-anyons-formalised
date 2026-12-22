import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.LocalTower
import CftAnyons.Defs.InverseTwist
import CftAnyons.Defs.NaturalFamily
import CftAnyons.Defs.VacuumIntertwiner
import CftAnyons.Defs.UnitSite
import CftAnyons.Defs.LatticeVacuumModel
import CftAnyons.Defs.StageRotation
import CftAnyons.Defs.RationalVacuumNet
import CftAnyons.Results.Fusion.UniformInverse
import CftAnyons.Defs.ShortArc
import Mathlib.Analysis.InnerProductSpace.PiL2
import CftAnyons.Results.Limits.ExtendedTraceNorm.Basic
import CftAnyons.Results.Fusion.InverseTwistScalar

/-! Draft of the statement of the main theorem of `briefs/l68.md` (D7 to D13), with first versions of
D1 to D6. For D1, D2, D4, D5, D6 the text of `Definitions.lean` in this folder replaces the one here.
Not library code. -/

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace Set

namespace CftAnyons.L68

universe w

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- D1. An irreducible covariant sector with trace-class heat and scalar turn `θ`. -/
structure IsCovariantSector (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H))
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (U : ℝ → unitary (K →L[ℂ] K))
    (X : K →L[ℂ] K) (θ : ℂ) : Prop where
  nontrivial : Nontrivial K
  family : A.IsLocallyNormalFamily univ π
  /-- The DHR criterion: on every proper arc the representation is the vacuum up to a unitary. -/
  localisable : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1
  map_add : ∀ x y, U (x + y) = U x * U y
  continuous : ∀ ξ : K, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ
  turn : (U 1 : K →L[ℂ] K) = θ • 1
  covariant : ∀ (x : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
    (U x : K →L[ℂ] K) * π I a * star (U x : K →L[ℂ] K) =
      π (mobiusRot (2 * Real.pi * x) • I) ((Rot x : H →L[ℂ] H) * a * star (Rot x : H →L[ℂ] H))
  nonneg : 0 ≤ X
  le_one : X ≤ 1
  injective : Function.Injective X
  trace : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤
  comm : ∀ x, Commute (U x : K →L[ℂ] K) X

theorem smul_rpow {X : K →L[ℂ] K} (hX : 0 ≤ X) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 < t) :
    ((r : ℂ) • X) ^ t = ((r ^ t : ℝ) : ℂ) • X ^ t := by
  lift r to NNReal using hr.le
  have e : ((r : ℝ) : ℂ) • X = r • X := rfl
  have e' : (((r : ℝ) ^ t : ℝ) : ℂ) • X ^ t = (r ^ t : NNReal) • X ^ t := by
    rw [NNReal.smul_def, NNReal.coe_rpow]; rfl
  have hc : Continuous fun x : NNReal ↦ x ^ t := NNReal.continuous_rpow_const ht.le
  rw [e, e', CFC.rpow_def, CFC.rpow_def, ← cfc_comp_smul r _ X hc.continuousOn, ← cfc_smul _ _ X hc.continuousOn]
  exact cfc_congr fun x _ ↦ by simp [NNReal.mul_rpow]

/-- Example 1: the vacuum representation is a sector, with turn one. -/
theorem isCovariantSector_vacuum {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : A.IsIrreducible) (hR : A.IsRotationCovariant Rot)
    (hX : NetDynamics A.vacuum Rot X) : IsCovariantSector A Rot (fun _ a ↦ a) Rot X 1 where
  nontrivial := ⟨A.vacuum, 0, fun h ↦ by simpa [h] using hX.norm_vacuum⟩
  family := ⟨fun I _ ↦ A.isLocallyNormalRep_id _, fun _ _ _ _ _ _ _ ↦ rfl⟩
  localisable _ := ⟨.refl ℂ H, fun _ _ _ ↦ rfl⟩
  irreducible T hT := by
    obtain ⟨z, hz⟩ := hA (a := T) (Set.mem_centralizer_iff.2 fun a ha ↦ by
      obtain ⟨I, ha⟩ := Set.mem_iUnion.1 ha
      exact (hT I a ha).eq.symm)
    exact ⟨z, hz.symm⟩
  map_add := hR.map_add
  continuous := hR.continuous
  turn := by simp [hR.map_one]
  covariant _ _ _ _ := rfl
  nonneg := hX.nonneg
  le_one := hX.le_one
  injective := hX.injective
  trace := hX.extendedTraceNorm_rpow_ne_top
  comm x := hX.rotation_comp x

theorem character_mem (c x : ℝ) :
    Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (1 : K →L[ℂ] K) ∈ unitary (K →L[ℂ] K) := by
  have h : ‖Complex.exp (2 * Real.pi * (c * x) * Complex.I)‖ = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (c * x))
    push_cast at this; exact this
  have h' : star (Complex.exp (2 * Real.pi * (c * x) * Complex.I)) *
      Complex.exp (2 * Real.pi * (c * x) * Complex.I) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', h]; simp
  constructor <;> rw [star_smul, star_one, smul_mul_smul_comm, one_mul]
  · rw [h', one_smul]
  · rw [mul_comm, h', one_smul]

/-- The character `x ↦ e^{2πicx}` as unitaries. -/
noncomputable def character (c x : ℝ) : unitary (K →L[ℂ] K) :=
  ⟨Complex.exp (2 * Real.pi * (c * x) * Complex.I) • 1, character_mem c x⟩

/-- Example 2: a sector stays one if its energy is shifted by `c ≥ 0`. The turn is multiplied by
`e^{2πic}`, which can be any number of modulus one. -/
theorem IsCovariantSector.shift {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {θ : ℂ} (h : IsCovariantSector A Rot π U X θ) (c : ℝ) (hc : 0 ≤ c) :
    IsCovariantSector A Rot π (fun x ↦ character c x * U x) (((Real.exp (-c) : ℝ) : ℂ) • X)
      (Complex.exp (2 * Real.pi * c * Complex.I) * θ) := by
  have hv (x : ℝ) : ((character c x * U x : unitary (K →L[ℂ] K)) : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (U x : K →L[ℂ] K) := by
    simp [character]
  have hp := Real.exp_pos (-c)
  have hnn : (0 : ℂ) ≤ ((Real.exp (-c) : ℝ) : ℂ) := by exact_mod_cast hp.le
  exact {
    nontrivial := h.nontrivial
    family := h.family
    localisable := h.localisable
    irreducible := h.irreducible
    map_add := fun x y ↦ by
      ext1
      rw [hv, h.map_add, Submonoid.coe_mul, Submonoid.coe_mul, hv, hv, smul_mul_smul_comm,
        ← Complex.exp_add]
      congr 2; push_cast; ring
    continuous := fun ξ ↦ by
      simp only [hv, smul_apply]
      exact Continuous.smul (by fun_prop) (h.continuous ξ)
    turn := by rw [hv, h.turn, smul_smul]; simp
    covariant := fun x I a ha ↦ by
      have hu : Complex.exp (2 * Real.pi * (c * x) * Complex.I) *
          star (Complex.exp (2 * Real.pi * (c * x) * Complex.I)) = 1 := by
        have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (c * x))
        push_cast at this
        rw [Complex.star_def, Complex.mul_conj', this]; simp
      rw [hv, star_smul, smul_mul_assoc, smul_mul_smul_comm, hu, one_smul]
      exact h.covariant x I a ha
    nonneg := smul_nonneg hnn h.nonneg
    le_one := by
      have h1 : ((Real.exp (-c) : ℝ) : ℂ) • X ≤ (1 : ℂ) • X :=
        smul_le_smul_of_nonneg_right (by exact_mod_cast Real.exp_le_one_iff.2 (by linarith))
          h.nonneg
      exact h1.trans (by simpa using h.le_one)
    injective := fun ξ η e ↦ h.injective <| by
      have : (((Real.exp (-c) : ℝ) : ℂ)) ≠ 0 := by exact_mod_cast hp.ne'
      exact smul_right_injective K this e
    trace := fun t ht ↦ by
      rw [smul_rpow h.nonneg _ hp t ht, (extendedTraceNorm_isNorm (0 : K →L[ℂ] K) _ _).2.2.1]
      exact ENNReal.mul_ne_top eNorm_ne_top (h.trace t ht)
    comm := fun x ↦ by
      rw [hv]; exact ((h.comm x).smul_left _).smul_right _ }

/-- D2. Intertwiners between two families of maps of one net. -/
def IsNetIntertwiner {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (A : CircleNet H) (ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')) (S : K →L[ℂ] K') : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L ρ I a

/-- The old notion is the case of the vacuum. -/
example (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (S : H →L[ℂ] K) :
    IsNetIntertwiner A (fun _ a ↦ a) π S ↔ A.IsVacuumIntertwiner π S := Iff.rfl

/-- D3. A finite list of sectors of one net. -/
structure SectorList (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) where
  ι : Type
  [fintype : Fintype ι]
  K : ι → Type w
  [normedAddCommGroup : ∀ s, NormedAddCommGroup (K s)]
  [innerProductSpace : ∀ s, InnerProductSpace ℂ (K s)]
  [completeSpace : ∀ s, CompleteSpace (K s)]
  π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)
  U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)
  X : ∀ s, K s →L[ℂ] K s
  θ : ι → ℂ
  isCovariantSector : ∀ s, IsCovariantSector A Rot (π s) (U s) (X s) (θ s)

attribute [instance] SectorList.fintype SectorList.normedAddCommGroup
  SectorList.innerProductSpace SectorList.completeSpace

/-- D4. A code of a second representation on the bins, the circuits and the lifts of a cyclic vector
code. -/
structure SectorCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} (C : CyclicVectorCode A R)
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (U : ℝ → unitary (K →L[ℂ] K)) (θ : ℂ) where
  /-- A phase `e^{2πi t}` of the turn, as a real number. -/
  spin : ℝ
  exp_spin : Complex.exp (2 * Real.pi * spin * Complex.I) = θ
  code : ∀ k, K →L[ℂ] C.𝒟 k
  adjoint_comp_code : ∀ k, (code k)† ∘L code k = 1
  shift_comp_code : ∀ k, C.shift k ∘L code k =
    Complex.exp (-(2 * Real.pi * (spin / C.n k)) * Complex.I) •
      (code k ∘L (U (1 / C.n k) : K →L[ℂ] K))
  summable : Summable fun k ↦ ‖(C.circuit k).op ∘L code k - code (k + 1)‖
  tendsto_lift : ∀ I J h (a : A.algebras I),
    Tendsto (fun k ↦ ‖C.lift I J h a k ∘L code k - code k ∘L π I (a : H →L[ℂ] H)‖) atTop (𝓝 0)

/-- D5. The finite spins of a second representation on the spins, the circuits and the lifts of a
finite spin tower, with its own heat and the same complementary energy. -/
structure SectorSpins {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (F : FiniteSpinTower A R X₀) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K) (θ : ℂ) where
  spin : ℝ
  exp_spin : Complex.exp (2 * Real.pi * spin * Complex.I) = θ
  P : ℕ → K →L[ℂ] K
  isStarProjection : ∀ k, IsStarProjection (P k)
  P_succ_comp : ∀ k, P (k + 1) ∘L P k = P k
  tendsto_P : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ)
  T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)
  adjoint_comp_T : ∀ k, (T k)† ∘L T k = P k
  shift_comp_T : ∀ k, F.shift k ∘L T k =
    Complex.exp (-(2 * Real.pi * (spin / F.n k)) * Complex.I) •
      (T k ∘L (U (1 / F.n k) : K →L[ℂ] K))
  E : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] SpinWords (F.n k) (F.d k)
  E_nonneg : ∀ k, 0 ≤ E k
  E_le : ∀ k, E k ≤ (F.c k : ℂ) • 1
  shift_comp_E : ∀ k, F.shift k ∘L E k = E k ∘L F.shift k
  exp_neg_E : ∀ k (t : ℝ), 0 ≤ t → exp (-(t : ℂ) • E k) =
    T k ∘L (X ^ t) ∘L (T k)† + (Real.exp (-(t * F.c k)) : ℂ) • (1 - T k ∘L (T k)†)
  exp_E_comp_T : ∀ k (t : ℝ), exp (((t : ℂ) * Complex.I) • E k) ∘L T k = T k ∘L stripUnitary X t
  summable : Summable fun k ↦ ‖(F.circuit k).op ∘L T k - T (k + 1) ∘L P k‖
  tendsto_lift : ∀ I J h (a : A.algebras I) ξ,
    Tendsto (fun k ↦ ‖F.lift I J h a k (T k ξ) - T k (π I (a : H →L[ℂ] H) ξ)‖) atTop (𝓝 0)

end CftAnyons.L68

namespace CategoryTheory.Center.L68

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.L68

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- D6. Punctures for the sectors of a list: simple, pairwise not isomorphic, and the twist is the
turn. Fusion and braiding do not occur. -/
structure IsMatching {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} (S : SectorList A Rot)
    (ζ : S.ι → Puncture C) : Prop where
  simple : ∀ s, ∀ h : (ζ s).obj.obj ⟶ (ζ s).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (ζ s).obj.obj.1
  ne_zero : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0
  disjoint : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj ⟶ (ζ t).obj.obj, h.f = 0
  twist : ∀ s, S.θ s • inverseTwist (ζ s).obj.obj (ζ s).dual = 𝟙 (ζ s).obj.obj.1

/-- D6'. The special case in which no selector is needed: the underlying objects are simple and
pairwise not isomorphic already in `𝒞`. -/
structure IsPlainMatching {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)} (S : SectorList A Rot)
    (ζ : S.ι → Puncture C) : Prop where
  simple : ∀ s, ∀ h : (ζ s).obj.obj.1 ⟶ (ζ s).obj.obj.1, ∃ c : ℂ, h = c • 𝟙 _
  ne_zero : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0
  disjoint : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj.1 ⟶ (ζ t).obj.obj.1, h = 0
  twist : ∀ s, S.θ s • inverseTwist (ζ s).obj.obj (ζ s).dual = 𝟙 (ζ s).obj.obj.1

theorem IsPlainMatching.isMatching {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {S : SectorList A Rot} {ζ : S.ι → Puncture C} (h : IsPlainMatching S ζ) : IsMatching S ζ :=
  ⟨fun s f ↦ h.simple s f.f, h.ne_zero, fun s t hst f ↦ h.disjoint s t hst f.f, h.twist⟩

theorem exists_nonneg_exp {ω : ℂ} (h : ‖ω‖ = 1) :
    ∃ c : ℝ, 0 ≤ c ∧ Complex.exp (2 * Real.pi * c * Complex.I) = ω := by
  have hp := Real.pi_pos
  refine ⟨Complex.arg ω / (2 * Real.pi) + 1, ?_, ?_⟩
  · have := (Complex.neg_pi_lt_arg ω).le
    have h2 : -(1 : ℝ) ≤ Complex.arg ω / (2 * Real.pi) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    linarith
  · have e : (2 * Real.pi * ((Complex.arg ω / (2 * Real.pi) + 1 : ℝ) : ℂ) * Complex.I) =
        Complex.arg ω * Complex.I + 2 * Real.pi * Complex.I := by
      push_cast
      have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
      field_simp
    rw [e, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    have := Complex.norm_mul_exp_arg_mul_I ω
    rwa [h, Complex.ofReal_one, one_mul] at this

/-- The hypotheses on the matching do not see which sector sits where. For every net with its
vacuum dynamics and every finite family of simple, pairwise different punctures there is a list of
sectors that matches it and in which **every** representation is the vacuum representation. Only the
zero of the energy differs from puncture to puncture. -/
theorem exists_vacuum_matching {A : CircleNet H} {Rot : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : A.IsIrreducible) (hR : A.IsRotationCovariant Rot)
    (hX : NetDynamics A.vacuum Rot X) {ι : Type} [Fintype ι] (ζ : ι → Puncture C)
    (hs : ∀ s, ∀ h : (ζ s).obj.obj ⟶ (ζ s).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (ζ s).obj.obj.1)
    (h0 : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0)
    (hd : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj ⟶ (ζ t).obj.obj, h.f = 0) :
    ∃ (θ : ι → ℂ) (U : ι → ℝ → unitary (H →L[ℂ] H)) (X' : ι → H →L[ℂ] H)
      (hS : ∀ s, IsCovariantSector A Rot (fun _ a ↦ a) (U s) (X' s) (θ s)),
      IsMatching (S := { ι := ι, K := fun _ ↦ H, π := fun _ _ a ↦ a, U := U, X := X', θ := θ,
                         isCovariantSector := hS }) ζ := by
  choose ω hω hωt using fun s ↦ exists_smul_inverseTwist_eq (ζ s).obj.obj (ζ s).obj.property
    (ζ s).dual (hs s)
  choose c hc hcω using fun s ↦ exists_nonneg_exp (hω s)
  refine ⟨ω, fun s x ↦ character (c s) x * Rot x, fun s ↦ ((Real.exp (-c s) : ℝ) : ℂ) • X,
    fun s ↦ ?_, hs, h0, hd, hωt⟩
  have := (isCovariantSector_vacuum hA hR hX).shift (c s) (hc s)
  rwa [hcω s, mul_one] at this

end CategoryTheory.Center.L68


noncomputable section


namespace CftAnyons.L68

section diag
variable {ι : Type*} [Fintype ι] {E F : ι → Type*}
  [∀ s, NormedAddCommGroup (E s)] [∀ s, InnerProductSpace ℂ (E s)] [∀ s, CompleteSpace (E s)]

/-- D7. The block diagonal operator on a finite Hilbert sum. -/
def diag (T : ∀ s, E s →L[ℂ] E s) : PiLp 2 E →L[ℂ] PiLp 2 E :=
  ∑ s, adjoint (PiLp.proj 2 E s : PiLp 2 E →L[ℂ] E s) ∘L T s ∘L PiLp.proj 2 E s

end diag

variable {K : ℕ → Type*} [∀ k, NormedAddCommGroup (K k)] [∀ k, InnerProductSpace ℂ (K k)]
  [∀ k, CompleteSpace (K k)]
  {G H : Type*} [NormedAddCommGroup G] [InnerProductSpace ℂ G] [CompleteSpace G]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- D8. The scaling limit of the rings at one puncture: `IsVacuumScalingLimit` without its two
clauses on interval algebras. The Hilbert limit, the comparison isometry and both heats. -/
structure IsSectorScalingLimit {S : StageTower K H} {O : S.Observables}
    (h : ∀ k, O.𝔄 k) (X : H →L[ℂ] H) (j : ∀ k, K k →ₗᵢ[ℂ] G) (J : H →ₗᵢ[ℂ] G)
    (σ : ∀ k, O.𝔄 k →⋆ₐ[ℂ] (G →L[ℂ] G)) : Prop where
  emb_step : ∀ k ψ, j (k + 1) (S.V k ψ) = j k ψ
  dense_emb : Dense (⋃ k, Set.range (j k))
  tendsto_emb : ∀ ξ, Tendsto (fun k ↦ j k (S.Λ k ξ)) atTop (𝓝 (J ξ))
  rep_emb : ∀ k a ψ, σ k a (j k ψ) = j k (O.π k a ψ)
  rep_step : ∀ k a, σ (k + 1) (O.α k a) = σ k a
  irreducible : ∀ T : G →L[ℂ] G, (∀ k a, Commute T (σ k a)) → ∃ c : ℂ, T = c • 1
  tendsto_heat : ∀ t : ℝ, 0 < t → Tendsto (fun k ↦ extendedTraceNorm
    ((j k).toContinuousLinearMap ∘L exp ((-t : ℂ) • O.π k (h k)) ∘L
        adjoint (j k).toContinuousLinearMap -
      J.toContinuousLinearMap ∘L (X ^ t) ∘L adjoint J.toContinuousLinearMap)) atTop (𝓝 0)
  tendsto_rep_heat : ∀ t : ℝ, 0 < t → ∀ ζ, Tendsto (fun k ↦ σ k (exp ((-t : ℂ) • h k)) ζ) atTop
    (𝓝 (J ((X ^ t) (adjoint J.toContinuousLinearMap ζ))))

end CftAnyons.L68

namespace CategoryTheory.Center.L68

universe v u w

open CategoryTheory MonoidalCategory ExactPairing CftAnyons CftAnyons.L68

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]

/-- D9. An element of the stage algebra at one puncture: its block there. -/
def punctureOp (p : Puncture C) (Y : C) (M : ℕ) (a : StageAlgebra C Y M) :
    RingSpace p.obj.obj p.dual Y M →L[ℂ] RingSpace p.obj.obj p.dual Y M :=
  block ((stageEquiv Y M a : naturalFamilyAlgebra C Y M) :
    PunctureSum C Y M →L[ℂ] PunctureSum C Y M) p p

/-- D10. The lattice model of all listed sectors. One algebra, one family of embeddings and one
Hamiltonian for every ring. The punctures enter only through the blocks, and every puncture has its
own tower. The final form must also contain the explicit Hamiltonian, the letters and the circuits,
as `LatticeVacuumModel` does with `isSiteHamiltonian`, `Λ_eq` and `V_comp`. -/
structure SectorModel {ι : Type} (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y']
    (ζ : ι → Puncture C) (K : ι → Type w) [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)] where
  /-- Number of groups, blocks in a group, sites in a block. -/
  n : ℕ → ℕ
  R : ℕ → ℕ
  m : ℕ → ℕ
  pos : ∀ k, 0 < n k * (R k * m k)
  n_succ : ∀ k, n (k + 1) = 2 * n k
  strictMono : StrictMono fun k ↦ n k * (R k * m k)
  c₀ : ℝ
  range_le : ∀ k, ((2 * m k : ℕ) : ℝ) ≤ c₀ * (1 + Real.log (n k * (R k * m k) : ℕ))
  α : ∀ k, StageAlgebra C Y (n k * (R k * m k)) →⋆ₐ[ℂ]
    StageAlgebra C Y (n (k + 1) * (R (k + 1) * m (k + 1)))
  injective_α : ∀ k, Function.Injective (α k)
  tower : ∀ s, StageTower (fun k ↦ RingSpace (ζ s).obj.obj (ζ s).dual Y (n k * (R k * m k))) (K s)
  rep : ∀ s k, StageAlgebra C Y (n k * (R k * m k)) →⋆ₐ[ℂ]
    (RingSpace (ζ s).obj.obj (ζ s).dual Y (n k * (R k * m k)) →L[ℂ]
      RingSpace (ζ s).obj.obj (ζ s).dual Y (n k * (R k * m k)))
  rep_eq : ∀ s k a, rep s k a = punctureOp (ζ s) Y _ a
  intertwine : ∀ s k a, rep s (k + 1) (α k a) ∘L ((tower s).V k).toContinuousLinearMap =
    ((tower s).V k).toContinuousLinearMap ∘L rep s k a
  h : ∀ k, StageAlgebra C Y (n k * (R k * m k))
  isSelfAdjoint : ∀ k, IsSelfAdjoint (h k)
  terms : ∀ k, haveI : NeZero (n k * (R k * m k)) := ⟨(pos k).ne'⟩
    ∃ (h2 : 2 * m k + (n k * (R k * m k) - 2 * m k) = n k * (R k * m k))
      (x : Fin (n k * R k) → StageAlgebra C Y (n k * (R k * m k))), h k = ∑ i, x i ∧
      ∀ i, IsSelfAdjoint (x i) ∧
        x i ∈ stageArc Y Y' h2 ((i.val * m k : ℕ) : ZMod (n k * (R k * m k)))
  period : ∀ k (p : Puncture C), Commute
    (ringOp p.dual (ringRotation p.obj.obj Y Y' (n k * (R k * m k))).toLinearMap ^ (R k * m k))
    (punctureOp p Y _ (h k))

namespace SectorModel
variable {ι : Type} {Y Y' : C} [ExactPairing Y Y'] [IsStandard Y Y'] {ζ : ι → Puncture C}
  {K : ι → Type w} [∀ s, NormedAddCommGroup (K s)] [∀ s, InnerProductSpace ℂ (K s)]
  [∀ s, CompleteSpace (K s)]

/-- The observables of the model at the puncture `s`. The algebras and embeddings do not depend on
`s`. -/
abbrev obs (𝓛 : SectorModel Y Y' ζ K) (s : ι) : (𝓛.tower s).Observables where
  𝔄 k := StageAlgebra C Y (𝓛.n k * (𝓛.R k * 𝓛.m k))
  α := 𝓛.α
  injective_α := 𝓛.injective_α
  π := 𝓛.rep s
  π_α_comp_V := 𝓛.intertwine s

end SectorModel

/-- D11. A site some power of which contains a given object: needed for the letters `Fz`,
`Fz ⊗ c̄`, `c`, besides the unit copies of `UnitSite`. -/
def IsGeneratingSite (Y : C) : Prop :=
  ∀ Z : C, ∃ (m : ℕ) (v : Z ⟶ tensorPow Y m), v ≫ DaggerCategory.dagger v = 𝟙 Z

/-- D12. The conclusion for a list of sectors and its punctures. `ℓ` bounds the length of the arcs,
in turns, for which the joint upper bound is claimed. The tower, the limit space `G s` and the
isometry `J s` belong to the puncture `ζ s`. -/
def HasSectorClauses {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (Y Y' : C) [ExactPairing Y Y'] [IsStandard Y Y'] (A : CircleNet H)
    (Rot : ℝ → unitary (H →L[ℂ] H)) (S : SectorList.{w} A Rot) (ζ : S.ι → Puncture C) (ℓ : ℝ) :
    Prop :=
  ∃ (𝓛 : SectorModel Y Y' ζ S.K) (s₀ : S.ι) (loc : (𝓛.obs s₀).Local)
    (G : S.ι → Type v) (_ : ∀ s, NormedAddCommGroup (G s)) (_ : ∀ s, InnerProductSpace ℂ (G s))
    (_ : ∀ s, CompleteSpace (G s))
    (j : ∀ s k, RingSpace (ζ s).obj.obj (ζ s).dual Y (𝓛.n k * (𝓛.R k * 𝓛.m k)) →ₗᵢ[ℂ] G s)
    (J : ∀ s, S.K s →ₗᵢ[ℂ] G s)
    (σ : ∀ s k, StageAlgebra C Y (𝓛.n k * (𝓛.R k * 𝓛.m k)) →⋆ₐ[ℂ] (G s →L[ℂ] G s))
    (σ' : ∀ k, StageAlgebra C Y (𝓛.n k * (𝓛.R k * 𝓛.m k)) →⋆ₐ[ℂ] (PiLp 2 G →L[ℂ] PiLp 2 G)),
    -- the arcs of the lattice
    (∀ k I, haveI : NeZero (𝓛.n k * (𝓛.R k * 𝓛.m k)) := ⟨(𝓛.pos k).ne'⟩
      loc.arc k I = latticeArc Y Y' (𝓛.n k * (𝓛.R k * 𝓛.m k)) I) ∧
    -- a, b, e: vectors, heats and irreducibility at every listed puncture
    (∀ s, IsSectorScalingLimit (O := 𝓛.obs s) 𝓛.h (S.X s) (j s) (J s) (σ s)) ∧
    -- c: represented real time
    (∀ s (t₀ : ℝ) (ξ : S.K s) (ε : ℝ), 0 < ε → ∀ᶠ k in atTop, ∀ t : ℝ, |t| ≤ t₀ →
      ‖σ s k (exp (((t : ℂ) * Complex.I) • 𝓛.h k)) (J s ξ) - J s (stripUnitary (S.X s) t ξ)‖ < ε) ∧
    -- d: the bare rotations by whole groups
    (∃ ρ : ∀ k, unitary (StageAlgebra C Y (𝓛.n k * (𝓛.R k * 𝓛.m k))),
      (∀ k, IsStageRotation Y Y' _ (ρ k)) ∧
      ∀ s (q : ℕ → ℤ) (u : ℝ), Tendsto (fun k ↦ (q k : ℝ) * (1 / 𝓛.n k)) atTop (𝓝 u) → ∀ ξ,
        Tendsto (fun k ↦ σ s k ((((ρ k ^ (𝓛.R k * 𝓛.m k)) ^ q k :
          unitary (StageAlgebra C Y (𝓛.n k * (𝓛.R k * 𝓛.m k)))) : StageAlgebra C Y _)) (J s ξ))
          atTop (𝓝 (J s ((S.U s u : S.K s →L[ℂ] S.K s) ξ)))) ∧
    -- the joint representation is the direct sum
    (∀ k a, σ' k a = diag fun s ↦ σ s k a) ∧
    -- f, g: reducing elements of the joint interval algebras
    let 𝒞 : ProperArc → Set (∀ s, S.K s →L[ℂ] S.K s) := fun I ↦
      {B | ∃ Z ∈ StageTower.Observables.Local.eventualSupport loc σ' I, ∃ Zs : ∀ s, G s →L[ℂ] G s,
        Z = diag Zs ∧ ∀ s, Commute (Zs s) ((J s).toContinuousLinearMap ∘L
          adjoint (J s).toContinuousLinearMap) ∧
          B s = adjoint (J s).toContinuousLinearMap ∘L Zs s ∘L (J s).toContinuousLinearMap}
    (∀ I, ∀ a ∈ A.algebras I, (fun s ↦ S.π s I a) ∈ 𝒞 I) ∧
      ∀ I : ProperArc, I.IsShorterThan ℓ → ∀ B ∈ 𝒞 I, ∃ a ∈ A.algebras I, B = fun s ↦ S.π s I a

/-- **Superseded in one point** (ruling of the advisor, 2026-12-22): the final theorem takes a finite
list `ι` of sectors and adds the vacuum itself, so its list is `Option ι` with the encoding of the
common tower at `none` and the unit puncture there. See `briefs/l68.md` §1.1 and §10.8. The hypothesis
on `s₀` below, a member equivalent to the vacuum, disappears. The final statement is `SectorTheorem` in
`Assembly.lean`.

D13. The proposed main theorem, in the weak form of the hypotheses: a list of covariant sectors
that contains the vacuum at the unit puncture, and punctures with matching twists. The model may
depend on `ℓ`. Heat and rotations only have to commute. For the chiral reading add
`S.U s x = stripUnitary (S.X s) (2πx)`, also for the vacuum. -/
def MainTheorem (C : Type u) [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
    [DaggerCategory C] [IsUnitaryFusionCategory C] : Prop :=
  ∀ (u : UnitSite C), IsGeneratingSite u.unitaryObj.obj.1 →
    ∃ (D' : (Center.isUnitary C).FullSubcategory) (P : ExactPairing u.unitaryObj.obj.1 D'.obj.1)
      (_ : @IsStandard C _ _ _ _ _ P), IsCentralPairing u.unitaryObj D' ∧
      ∀ (H : Type w) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
        (A : CircleNet H) (Rot : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
        IsRationalVacuumNet A Rot X → ∀ (S : SectorList.{w} A Rot) (ζ : S.ι → Puncture C),
        IsMatching S ζ → (∃ s₀, ζ s₀ = Puncture.unit ∧ ∃ V : S.K s₀ ≃ₗᵢ[ℂ] H,
          (∀ I, ∀ a ∈ A.algebras I, ∀ ξ, V (S.π s₀ I a ξ) = a (V ξ)) ∧
          (∀ x ξ, V ((S.U s₀ x : S.K s₀ →L[ℂ] S.K s₀) ξ) = (Rot x : H →L[ℂ] H) (V ξ)) ∧
          ∀ ξ, V (S.X s₀ ξ) = X (V ξ)) →
        ∀ ℓ : ℝ, 0 < ℓ → ℓ < 1 → HasSectorClauses u.unitaryObj.obj.1 D'.obj.1 A Rot S ζ ℓ

end CategoryTheory.Center.L68
