import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.LocalImplementers
import CftAnyons.Results.Nets.ReferenceVacuumCopy
import CftAnyons.ForMathlib.InnerProductFamily
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Function.LpSpace.Indicator
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-! Design file of `modules/free-field-net/proposal.md`. It is not part of the library.
Statements for the ultralocal Bose net. A `sorry` marks a statement that has a paper proof only. Proved here:
the code from word bases of the net space, the criterion from the weaker spatial hypothesis, and small checks. -/

open ContinuousLinearMap Filter Set Topology MeasureTheory
open scoped InnerProduct InnerProductSpace OnePoint ENNReal

noncomputable section
universe u
namespace CftAnyons

/-! ## 1. Type I left factors (`type-one-factor`) -/

section Factor
variable {E F H : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operators `U (a ⊗ 1) U⋆`. -/
def leftFactor (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) : Set (H →L[ℂ] H) :=
  range fun a : E →L[ℂ] E ↦ U.conjStarAlgEquiv (HilbertTensor.map a 1)

/-- The operators `U (1 ⊗ b) U⋆`. -/
def rightFactor (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) : Set (H →L[ℂ] H) :=
  range fun b : F →L[ℂ] F ↦ U.conjStarAlgEquiv (HilbertTensor.map 1 b)

theorem centralizer_leftFactor [Nontrivial E] (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) :
    Set.centralizer (leftFactor U) = rightFactor U := by
  sorry

end Factor

/-! ## 2. Exponential vectors (`exponential-space`) -/

section Exponential
variable {K H : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- `H` is the symmetric Fock space of `K` and `e f` the exponential vector of `f`. This determines the pair up to a
unitary, so no construction of the Fock space is seen by what follows. -/
structure IsExponential (e : K → H) : Prop where
  inner_apply : ∀ f g, ⟪e f, e g⟫_ℂ = Complex.exp ⟪f, g⟫_ℂ
  dense_span : Dense (Submodule.span ℂ (range e) : Set H)

theorem exists_isExponential (K : Type u) [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K] :
    ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (e : K → H),
      IsExponential e := by
  sorry

theorem IsExponential.separableSpace {e : K → H} (he : IsExponential e) [TopologicalSpace.SeparableSpace K] : TopologicalSpace.SeparableSpace H := by
  sorry

omit [CompleteSpace K] [CompleteSpace H] in
/-- The vacuum is a unit vector. -/
theorem IsExponential.norm_zero {e : K → H} (he : IsExponential e) : ‖e 0‖ = 1 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, one_pow, @norm_sq_eq_re_inner ℂ, he.inner_apply, inner_zero_left,
    Complex.exp_zero, RCLike.one_re]

/-- Second quantisation of the one-particle unitaries. -/
theorem IsExponential.exists_secondQuantisation {e : K → H} (he : IsExponential e) :
    ∃ Γ : unitary (K →L[ℂ] K) →* unitary (H →L[ℂ] H),
      ∀ u f, (Γ u : H →L[ℂ] H) (e f) = e ((u : K →L[ℂ] K) f) := by
  sorry

/-- The exponential law for one projection. The two sides are closed subspaces of `H`, so no functor is needed. -/
theorem IsExponential.exists_split {e : K → H} (he : IsExponential e) {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    ∃ U : (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure ⊗̂
        (Submodule.span ℂ (e '' {f | P f = 0})).topologicalClosure ≃ₗᵢ[ℂ] H,
      ∀ (x : (Submodule.span ℂ (e '' {f | P f = f})).topologicalClosure)
        (y : (Submodule.span ℂ (e '' {f | P f = 0})).topologicalClosure) (f g : K),
        P f = f → P g = 0 → (x : H) = e f → (y : H) = e g → U (HilbertTensor.tmul x y) = e (f + g) := by
  sorry

/-- The rank-one operators `|e f⟩⟨e g| ⊗ 1` of the part `P` of the one-particle space, by a formula on exponential vectors. -/
def expRankOne (e : K → H) (P : K →L[ℂ] K) : Set (H →L[ℂ] H) :=
  {T | ∃ f g, P f = f ∧ P g = g ∧ ∀ h, T (e h) = Complex.exp ⟪g, h⟫_ℂ • e (f + (h - P h))}

/-- The set is closed under adjoints: `θ(f,g)† = θ(g,f)`. -/
theorem IsExponential.star_mem_expRankOne {e : K → H} (he : IsExponential e) {P : K →L[ℂ] K}
    (hP : IsStarProjection P) {T : H →L[ℂ] H} (hT : T ∈ expRankOne e P) : star T ∈ expRankOne e P := by
  sorry

/-- The algebra of `P`: the operators of the left factor of `P`, as the bicommutant of the rank-one operators. -/
def expAlgebra (e : K → H) (P : K →L[ℂ] K) : VonNeumannAlgebra H where
  toStarSubalgebra := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (expRankOne e P) : Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    let B := StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ (expRankOne e P) : Set (H →L[ℂ] H))
    change (B : Set (H →L[ℂ] H)).centralizer.centralizer = ↑B
    simp only [B, StarSubalgebra.coe_centralizer_centralizer, Set.centralizer_centralizer_centralizer]

/-- Duality of second quantisation for a complex subspace, the source of locality and Haag duality. -/
theorem commutant_expAlgebra {e : K → H} (he : IsExponential e) {P : K →L[ℂ] K} (hP : IsStarProjection P) :
    (expAlgebra e P).commutant = expAlgebra e (1 - P) := by
  sorry

/-- The source of strong additivity: `θ_{P+Q}(f,g) = θ_P(Pf,Pg) θ_Q(Qf,Qg)`. -/
theorem expAlgebra_add {e : K → H} (he : IsExponential e) {P Q : K →L[ℂ] K} (hP : IsStarProjection P)
    (hQ : IsStarProjection Q) (hPQ : P * Q = 0) :
    (expAlgebra e (P + Q) : Set (H →L[ℂ] H)) =
      Set.centralizer (Set.centralizer ((expAlgebra e P : Set (H →L[ℂ] H)) ∪ expAlgebra e Q)) := by
  sorry

end Exponential

/-! ## 3. The one-particle space of the circle (`circle-one-particle`) -/

/-- Square integrable functions of the turn. -/
abbrev TurnL2 := Lp ℂ 2 (volume : Measure (AddCircle (1 : ℝ)))

instance : TopologicalSpace.SeparableSpace TurnL2 :=
  have : Fact ((2 : ℝ≥0∞) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  have : SecondCountableTopology TurnL2 := Lp.SecondCountableTopology
  inferInstance

/-- The point of the circle at a class of turns. -/
def turnCircle : AddCircle (1 : ℝ) → OnePoint ℝ := circleTurnPoint_periodic.lift

theorem measurableSet_turnCircle_preimage (I : ProperArc) :
    MeasurableSet (turnCircle ⁻¹' (I : Set (OnePoint ℝ))) := by
  sorry

/-- Restriction to an arc. -/
theorem exists_arcProjection (I : ProperArc) : ∃ P : TurnL2 →L[ℂ] TurnL2, IsStarProjection P ∧
    ∀ f : TurnL2, (P f : AddCircle (1 : ℝ) → ℂ) =ᵐ[volume] (turnCircle ⁻¹' (I : Set (OnePoint ℝ))).indicator f := by
  sorry

def arcProjection (I : ProperArc) : TurnL2 →L[ℂ] TurnL2 := (exists_arcProjection I).choose

theorem isStarProjection_arcProjection (I : ProperArc) : IsStarProjection (arcProjection I) :=
  (exists_arcProjection I).choose_spec.1

theorem arcProjection_mul_of_le {I J : ProperArc} (h : I ≤ J) : arcProjection J * arcProjection I = arcProjection I := by
  sorry

/-- The two end points have measure zero. -/
theorem arcProjection_compl (I : ProperArc) : arcProjection I.compl = 1 - arcProjection I := by
  sorry

/-- `(u_x f)(t) = f (t - x)`. -/
theorem exists_turnRotation : ∃ r : ℝ → unitary (TurnL2 →L[ℂ] TurnL2),
    r 0 = 1 ∧ (∀ x y, r (x + y) = r x * r y) ∧ r 1 = 1 ∧ (∀ f, Continuous fun x ↦ (r x : TurnL2 →L[ℂ] TurnL2) f) ∧
    ∀ (x : ℝ) (I : ProperArc), (r x : TurnL2 →L[ℂ] TurnL2) * arcProjection I * star (r x : TurnL2 →L[ℂ] TurnL2) =
      arcProjection (mobiusRot (2 * Real.pi * x) • I) := by
  sorry

/-! ## 4. The net (`ultralocal-net`) -/

/-- A chosen Fock space of `TurnL2`. -/
def UltralocalSpace : Type := (exists_isExponential TurnL2).choose
instance : NormedAddCommGroup UltralocalSpace := (exists_isExponential TurnL2).choose_spec.choose
instance : InnerProductSpace ℂ UltralocalSpace := (exists_isExponential TurnL2).choose_spec.choose_spec.choose
instance : CompleteSpace UltralocalSpace := (exists_isExponential TurnL2).choose_spec.choose_spec.choose_spec.choose

def ultralocalExp : TurnL2 → UltralocalSpace :=
  (exists_isExponential TurnL2).choose_spec.choose_spec.choose_spec.choose_spec.choose

theorem isExponential_ultralocalExp : IsExponential ultralocalExp :=
  (exists_isExponential TurnL2).choose_spec.choose_spec.choose_spec.choose_spec.choose_spec

/-- The ultralocal Bose net: `A(I) = B(Γ(L²(I))) ⊗ 1`. -/
def ultralocalNet : CircleNet UltralocalSpace where
  algebras :=
    { toFun I := expAlgebra ultralocalExp (arcProjection I)
      monotone' := by
        sorry }
  locality := by
    sorry
  vacuum := ultralocalExp 0
  vacuum_norm := isExponential_ultralocalExp.norm_zero

/-- The rotations of the net. -/
def ultralocalRot (x : ℝ) : unitary (UltralocalSpace →L[ℂ] UltralocalSpace) :=
  isExponential_ultralocalExp.exists_secondQuantisation.choose (exists_turnRotation.choose x)

theorem ultralocalNet_isHaagDual : ultralocalNet.IsHaagDual := by
  intro I
  change expAlgebra ultralocalExp (arcProjection I.compl) = (expAlgebra ultralocalExp (arcProjection I)).commutant
  rw [commutant_expAlgebra isExponential_ultralocalExp (isStarProjection_arcProjection I), arcProjection_compl]

theorem ultralocalNet_isRotationCovariant : ultralocalNet.IsRotationCovariant ultralocalRot := by
  sorry

theorem ultralocalNet_isInnerContinuous : ultralocalNet.IsInnerContinuous := by
  sorry

theorem ultralocalNet_isStronglyAdditive : ultralocalNet.IsStronglyAdditive := by
  sorry

theorem ultralocalNet_isIrreducible : ultralocalNet.IsIrreducible := by
  sorry

/-- Not commutative, in contrast to every example in the library. -/
theorem ultralocalNet_not_commutative (I : ProperArc) :
    ∃ a ∈ ultralocalNet.algebras I, ∃ b ∈ ultralocalNet.algebras I, ¬ Commute a b := by
  sorry

/-! ## 5. Heat for given rotations (`rotation-heat`) -/

/-- Every strongly continuous representation of the circle group that fixes a unit vector of a separable space has a
heat: rotation eigenvectors form a basis, and the weights are free. So `NetDynamics` alone restricts no net. -/
theorem exists_netDynamics {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [TopologicalSpace.SeparableSpace H] {Ω : H} (hΩ : ‖Ω‖ = 1) {R : ℝ → unitary (H →L[ℂ] H)} (h₀ : R 0 = 1)
    (hadd : ∀ x y, R (x + y) = R x * R y) (h₁ : R 1 = 1) (hc : ∀ ξ, Continuous fun x ↦ (R x : H →L[ℂ] H) ξ)
    (hR : ∀ x, (R x : H →L[ℂ] H) Ω = Ω) : ∃ X : H →L[ℂ] H, NetDynamics Ω R X := by
  sorry

/-! ## 6. The code (`word-bases-code`, `ultralocal-code`) -/

section Code
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- Word bases of the space of the net itself, one for each number of bins. -/
structure VacuumWordBases (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) where
  n : ℕ → ℕ
  [neZero : ∀ k, NeZero (n k)]
  n_succ : ∀ k, n (k + 1) = 2 * n k
  β : ℕ → Type
  countable : ∀ k, Countable (β k)
  basis : ∀ k, HilbertBasis (ZMod (n k) → β k) ℂ H
  shift : ∀ k, IsBinShift (basis k) (R (1 / n k) : H →L[ℂ] H)
  pair : ∀ k, ZMod (n k) → β k → β (k + 1) × β (k + 1) → ℂ
  hasSum_pair : ∀ k p a a', HasSum (fun x ↦ starRingEnd ℂ (pair k p a x) * pair k p a' x)
    (open scoped Classical in if a = a' then 1 else 0)
  inner_basis : ∀ k (w : ZMod (n k) → β k) (w' : ZMod (n (k + 1)) → β (k + 1)),
    ⟪basis (k + 1) w', basis k w⟫_ℂ =
      ∏ p, pair k p (w p) (w' (2 * (p.val : ZMod (n (k + 1)))), w' (2 * (p.val : ZMod (n (k + 1))) + 1))
  support : ∀ I J : ProperArc, I.CompactlyInside J → ∀ a ∈ A.algebras I, ∀ᶠ k in atTop,
    ∃ (j : ZMod (n k)) (r : ℕ) (hr : 0 < r) (hrn : r < n k),
      (cellArc (n k) r j hr hrn).CompactlyInside J ∧
        IsBinSupportedOn (basis k) (cyclicArc (n k) r j : Set (ZMod (n k))) a

attribute [instance] VacuumWordBases.neZero

/-- PROVED. Word bases of the space of the net give an exact code: the stage space is `H`, the code is the identity,
the lift of a local operator is the operator, and there are no gates. -/
def VacuumWordBases.code {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (B : VacuumWordBases A R) : CyclicVectorCode A R where
  n := B.n
  neZero := B.neZero
  n_succ := B.n_succ
  β := B.β
  countable := B.countable
  𝒟 _ := H
  basis := B.basis
  shift k := R (1 / B.n k)
  isBinShift := B.shift
  code _ := 1
  adjoint_comp_code _ := by rw [← star_eq_adjoint, star_one]; rfl
  shift_comp_code _ := rfl
  depth := 0
  width := 0
  circuit k :=
    { pair := B.pair k
      hasSum_pair := B.hasSum_pair k
      pairOp := 1
      inner_pairOp := B.inner_basis k
      layers := []
      length_layers_le := by simp
      pairwise_disjoint := by simp }
  summable := by
    have h (k : ℕ) : ‖(1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) - 1‖ = 0 := by
      rw [norm_eq_zero, sub_eq_zero]; rfl
    exact summable_zero.congr fun k ↦ (h k).symm
  lift _ _ _ a _ := a
  eventually_isBinSupportedOn I J h a := B.support I J h a a.property
  norm_lift_le _ _ _ _ _ := le_rfl
  adjoint_lift _ _ _ _ _ := rfl
  tendsto_lift _ _ _ a := by
    have h (k : ℕ) : ‖(a : H →L[ℂ] H) ∘L (1 : H →L[ℂ] H) - (1 : H →L[ℂ] H) ∘L (a : H →L[ℂ] H)‖ = 0 := by
      rw [norm_eq_zero, sub_eq_zero]; rfl
    exact tendsto_const_nhds.congr fun k ↦ (h k).symm

end Code

/-- An operator that commutes with all operators of single bins off `A` is supported on `A`. The library has only the
converse direction (`IsBinSupportedOn.commute`). -/
theorem isBinSupportedOn_of_commute {ι β E : Type*} [Finite ι] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [CompleteSpace E] {b : HilbertBasis (ι → β) ℂ E} {A : Set ι} {O : E →L[ℂ] E}
    (h : ∀ i ∉ A, ∀ T : E →L[ℂ] E, IsBinSupportedOn b {i} T → Commute O T) : IsBinSupportedOn b A O := by
  sorry

/-- An arc compactly inside `J` is eventually covered by a cell arc compactly inside `J`. The library has the
statement without the first arc (`exists_cellArc_compactlyInside`). -/
theorem ProperArc.CompactlyInside.eventually_cellArc {I J : ProperArc} (h : I.CompactlyInside J) :
    ∀ᶠ k in atTop, ∃ (j : ZMod (2 ^ k)) (r : ℕ) (hr : 0 < r) (hrn : r < 2 ^ k),
      I ≤ cellArc (2 ^ k) r j hr hrn ∧ (cellArc (2 ^ k) r j hr hrn).CompactlyInside J := by
  sorry

theorem ultralocalNet_nonempty_vacuumWordBases : Nonempty (VacuumWordBases ultralocalNet ultralocalRot) := by
  sorry

theorem ultralocalNet_nonempty_cyclicVectorCode : Nonempty (CyclicVectorCode ultralocalNet ultralocalRot) :=
  ultralocalNet_nonempty_vacuumWordBases.map (·.code)

/-! ## 7. The spatial hypothesis -/

namespace CircleNet
variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-- The weaker form of `HasSpatialArcRepresentations`: it speaks only of the maps that belong to a locally normal
family on all proper arcs. -/
def HasSpatialArcFamilies (A : CircleNet H) : Prop :=
  ∀ π : ProperArc → (H →L[ℂ] H) → (H →L[ℂ] H), A.IsLocallyNormalFamily univ π →
    ∀ I : ProperArc, ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π I a = V * a * star V

/-- PROVED. The present hypothesis implies the weaker one. -/
theorem HasSpatialArcRepresentations.hasSpatialArcFamilies {A : CircleNet H}
    (hA : A.HasSpatialArcRepresentations) : A.HasSpatialArcFamilies :=
  fun π hπ I ↦ hA I (π I) (hπ.rep I (mem_univ I))

/-- PROVED. The rule for a target isometric to the space of the net. -/
theorem HasSpatialArcFamilies.exists_equiv {A : CircleNet H} (hA : A.HasSpatialArcFamilies)
    (e : H ≃ₗᵢ[ℂ] K) {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hπ : A.IsLocallyNormalFamily univ π) (I : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ a ∈ A.algebras I,
      π I a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨u, hu, hq⟩ := hA _ (hπ.starAlgHom_comp (StarAlgHom.ofClass e.symm.conjStarAlgEquiv)
    ((IsNormalOn.id univ).comp_clm (e.symm : K →L[ℂ] H) (e : H →L[ℂ] K))) I
  let U := Unitary.linearIsometryEquiv ⟨u, hu⟩
  have hU (x : H) : U.symm x = star u x := rfl
  have hU' (x : H) : U x = u x := rfl
  refine ⟨U.trans e, fun a ha ↦ ?_⟩
  have h : e.symm.conjStarAlgEquiv (π I a) = u * a * star u := hq a ha
  ext x
  have hx := congrArg (fun T : H →L[ℂ] H ↦ e (T (e.symm x))) h
  simpa [hU, hU'] using hx

/-- PROVED. `reference-vacuum-copy.criterion` from the weaker hypothesis, with the same conclusion. This is the only
place of the plan for the code that uses the spatial hypothesis. -/
theorem IsLocallyNormalFamily.criterion_of_families {A : CircleNet H} (hA : A.HasSpatialArcFamilies)
    (e : H ≃ₗᵢ[ℂ] K)
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} (h : A.IsLocallyNormalFamily univ π)
    {lam : (H →L[ℂ] H) → (K →L[ℂ] K)}
    (hlam : ∀ I : ProperArc, I.IsBounded → EqOn lam (π I) (A.algebras I)) (I : ProperArc) :
    ∃ V : H ≃ₗᵢ[ℂ] K, ∀ J : ProperArc, J.IsBounded → Disjoint (J : Set (OnePoint ℝ)) I →
      ∀ a ∈ A.algebras J, lam a = (V : H →L[ℂ] K) ∘L a ∘L (V.symm : K →L[ℂ] H) := by
  obtain ⟨V, hV⟩ := hA.exists_equiv e h I.compl
  refine ⟨V, fun J hJ hd a ha ↦ ?_⟩
  have hle := ProperArc.le_compl_of_disjoint hd
  rw [hlam J hJ ha, h.compatible J (mem_univ _) _ (mem_univ _) hle a ha,
    hV a (A.algebras.monotone hle ha)]

/-- The weaker form is no hypothesis on a net with the other fields: it follows from the split property. -/
theorem hasSpatialArcFamilies_of_split [TopologicalSpace.SeparableSpace H] {A : CircleNet H} (hH : A.IsHaagDual)
    (hs : A.IsStronglyAdditive) (hsplit : A.HasSpatialSplit) : A.HasSpatialArcFamilies := by
  sorry

/-- One bounded arc with a type I factor makes the net rigid, with trivial sector and trivial conjugate. -/
theorem hasLocalRigidity_of_leftFactor {A : CircleNet H} (hH : A.IsHaagDual) (hs : A.IsStronglyAdditive)
    (hi : A.IsInnerContinuous) {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [CompleteSpace F] (I₀ : ProperArc) (h₀ : I₀.IsBounded)
    (U : E ⊗̂ F ≃ₗᵢ[ℂ] H) (hU : (A.algebras I₀ : Set (H →L[ℂ] H)) = leftFactor U) : A.HasLocalRigidity := by
  sorry

end CircleNet

/-! ## 8. The further fields for the ultralocal net -/

theorem ultralocalNet_not_hasSpatialArcRepresentations : ¬ ultralocalNet.HasSpatialArcRepresentations := by
  sorry

theorem ultralocalNet_hasSpatialArcFamilies : ultralocalNet.HasSpatialArcFamilies := by
  sorry

theorem ultralocalNet_hasLocalRigidity : ultralocalNet.HasLocalRigidity := by
  sorry

theorem ultralocalNet_hasSpatialSplit : ultralocalNet.HasSpatialSplit := by
  sorry

theorem ultralocalNet_hasTomitaAt (J : ProperArc) : ultralocalNet.HasTomitaAt J := by
  sorry

theorem ultralocalNet_exists_localImplementers :
    ∃ U : circleDiffeoGroup → unitary (UltralocalSpace →L[ℂ] UltralocalSpace),
      LocalImplementers ultralocalNet circleDiffeoGroup U ∧ IsProjectivelyContinuous U := by
  sorry

theorem ultralocalNet_not_hasCyclicSeparatingVacuum : ¬ ultralocalNet.HasCyclicSeparatingVacuum := by
  sorry

/-! ## 9. The first milestone as one output -/

/-- The first milestone. The construction stays private, as in `exists_cylinderNet_nonconstant`, so no database entry is
needed. The proof here is complete relative to the statements above. -/
theorem exists_circleNet_noncommutative_code :
    ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H) (A : CircleNet H)
      (R : ℝ → unitary (H →L[ℂ] H)) (X : H →L[ℂ] H),
      (∀ I, ∃ a ∈ A.algebras I, ∃ b ∈ A.algebras I, ¬ Commute a b) ∧ A.IsIrreducible ∧ A.IsHaagDual ∧
        A.IsStronglyAdditive ∧ A.IsInnerContinuous ∧ A.IsRotationCovariant R ∧ NetDynamics A.vacuum R X ∧
        Nonempty (CyclicVectorCode A R) := by
  have hR := ultralocalNet_isRotationCovariant
  have : TopologicalSpace.SeparableSpace UltralocalSpace := isExponential_ultralocalExp.separableSpace
  obtain ⟨X, hX⟩ := exists_netDynamics ultralocalNet.vacuum_norm hR.map_zero hR.map_add hR.map_one hR.continuous
    hR.vacuum
  exact ⟨UltralocalSpace, _, _, _, ultralocalNet, ultralocalRot, X, ultralocalNet_not_commutative,
    ultralocalNet_isIrreducible, ultralocalNet_isHaagDual, ultralocalNet_isStronglyAdditive,
    ultralocalNet_isInnerContinuous, hR, hX, ultralocalNet_nonempty_cyclicVectorCode⟩

end CftAnyons

#print axioms CftAnyons.VacuumWordBases.code
#print axioms CftAnyons.CircleNet.IsLocallyNormalFamily.criterion_of_families
