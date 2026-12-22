import CftAnyons.Defs.FiniteSpinTower
import CftAnyons.Defs.LocallyNormalFamily
import CftAnyons.Defs.InverseTwist
import CftAnyons.Defs.NaturalFamily
import CftAnyons.Defs.VacuumIntertwiner
import CftAnyons.Results.Limits.ExtendedTraceNorm.Basic
import CftAnyons.Results.Fusion.InverseTwistScalar

/-! Draft of the shared definitions D1, D2, D4, D5, D6 of `briefs/l68.md`, with their examples.
Not library code: they move to `lean/CftAnyons/Defs/` after an independent reading.

Changes against the brief. The turn is given by a real number `spin` with `U 1 = e^{2πi spin}`, and
not by the phase, because the phase of the mark wave and the shift of the code need the number. D3
(a list of sectors as one structure) is dropped: a list is a finite family of D1. D6 does not mention
the net. -/

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace Set

namespace CftAnyons

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

/-! ### D1 -/

/-- An irreducible covariant sector of the net `A` with rotations `R`: a compatible family `π` of
normal representations of the arc algebras on `K`, unitarily equivalent to the vacuum on every
proper arc (the DHR criterion), with rotations `U` that implement those of the net and whose full
turn is the scalar `e^{2πi spin}`, and a heat `X` of finite trace that commutes with `U`. The number
`spin` counts modulo one only. That `R` is a rotation representation of the net is not part of the
structure (`CircleNet.IsRotationCovariant`). No relation between `U` and `X` beyond the commutation is
asked; that `U x = stripUnitary X (2πx)` in a chiral theory is a separate hypothesis. The heat has no
unique fixed vector in general. D1 of `briefs/l68.md`. -/
structure CircleNet.IsCovariantSector (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H))
    (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (U : ℝ → unitary (K →L[ℂ] K))
    (X : K →L[ℂ] K) (spin : ℝ) : Prop where
  nontrivial : Nontrivial K
  /-- A compatible family of normal representations, one for every proper arc. -/
  family : A.IsLocallyNormalFamily univ π
  /-- The DHR criterion: on every proper arc the representation is the vacuum up to a unitary. -/
  localisable : ∀ J : ProperArc, ∃ V : K ≃ₗᵢ[ℂ] H, ∀ a ∈ A.algebras J, ∀ ξ, V (π J a ξ) = a (V ξ)
  /-- Operators that commute with all represented observables are scalars. -/
  irreducible : ∀ T : K →L[ℂ] K, (∀ I, ∀ a ∈ A.algebras I, Commute T (π I a)) → ∃ c : ℂ, T = c • 1
  map_add : ∀ x y, U (x + y) = U x * U y
  continuous : ∀ ξ : K, Continuous fun x ↦ (U x : K →L[ℂ] K) ξ
  /-- The full turn is a scalar. -/
  turn : (U 1 : K →L[ℂ] K) = Complex.exp (2 * Real.pi * spin * Complex.I) • 1
  /-- `U` implements the rotations of the net. -/
  covariant : ∀ (x : ℝ) (I : ProperArc), ∀ a ∈ A.algebras I,
    (U x : K →L[ℂ] K) * π I a * star (U x : K →L[ℂ] K) =
      π (mobiusRot (2 * Real.pi * x) • I) ((R x : H →L[ℂ] H) * a * star (R x : H →L[ℂ] H))
  nonneg : 0 ≤ X
  le_one : X ≤ 1
  injective : Function.Injective X
  extendedTraceNorm_rpow_ne_top : ∀ t : ℝ, 0 < t → extendedTraceNorm (X ^ t) ≠ ⊤
  rotation_comp : ∀ x, (U x : K →L[ℂ] K) ∘L X = X ∘L (U x : K →L[ℂ] K)

theorem smul_rpow {X : K →L[ℂ] K} (hX : 0 ≤ X) (r : ℝ) (hr : 0 < r) (t : ℝ) (ht : 0 < t) :
    ((r : ℂ) • X) ^ t = ((r ^ t : ℝ) : ℂ) • X ^ t := by
  lift r to NNReal using hr.le
  have e : ((r : ℝ) : ℂ) • X = r • X := rfl
  have e' : (((r : ℝ) ^ t : ℝ) : ℂ) • X ^ t = (r ^ t : NNReal) • X ^ t := by
    rw [NNReal.smul_def, NNReal.coe_rpow]; rfl
  have hc : Continuous fun x : NNReal ↦ x ^ t := NNReal.continuous_rpow_const ht.le
  rw [e, e', CFC.rpow_def, CFC.rpow_def, ← cfc_comp_smul r _ X hc.continuousOn, ← cfc_smul _ _ X hc.continuousOn]
  exact cfc_congr fun x _ ↦ by simp [NNReal.mul_rpow]

/-- Example 1: the vacuum representation is a sector of spin zero. -/
theorem CircleNet.isCovariantSector_vacuum {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : A.IsIrreducible) (hR : A.IsRotationCovariant R)
    (hX : NetDynamics A.vacuum R X) : A.IsCovariantSector R (fun _ a ↦ a) R X 0 where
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
  extendedTraceNorm_rpow_ne_top := hX.extendedTraceNorm_rpow_ne_top
  rotation_comp := hX.rotation_comp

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

theorem character_mul_coe (c x : ℝ) (U : unitary (K →L[ℂ] K)) :
    ((character c x * U : unitary (K →L[ℂ] K)) : K →L[ℂ] K) =
      Complex.exp (2 * Real.pi * (c * x) * Complex.I) • (U : K →L[ℂ] K) := by
  simp [character]

theorem character_mul_conj (c x : ℝ) (U : unitary (K →L[ℂ] K)) (T : K →L[ℂ] K) :
    ((character c x * U : unitary (K →L[ℂ] K)) : K →L[ℂ] K) * T *
      star ((character c x * U : unitary (K →L[ℂ] K)) : K →L[ℂ] K) =
      (U : K →L[ℂ] K) * T * star (U : K →L[ℂ] K) := by
  have hu : Complex.exp (2 * Real.pi * (c * x) * Complex.I) *
      star (Complex.exp (2 * Real.pi * (c * x) * Complex.I)) = 1 := by
    have := Complex.norm_exp_ofReal_mul_I (2 * Real.pi * (c * x))
    push_cast at this
    rw [Complex.star_def, Complex.mul_conj', this]; simp
  rw [character_mul_coe, star_smul, smul_mul_assoc, smul_mul_smul_comm, hu, one_smul]

omit [CompleteSpace K] in
theorem smul_heat_le {X : K →L[ℂ] K} (h : 0 ≤ X) (h1 : X ≤ 1) {r : ℝ} (hr' : r ≤ 1) :
    (r : ℂ) • X ≤ 1 := by
  have h2 : (r : ℂ) • X ≤ (1 : ℂ) • X :=
    smul_le_smul_of_nonneg_right (by exact_mod_cast hr') h
  rw [one_smul] at h2
  exact h2.trans h1

theorem smul_heat_trace {X : K →L[ℂ] K} (h : 0 ≤ X) {r : ℝ} (hr : 0 < r) (t : ℝ) (ht : 0 < t)
    (hX : extendedTraceNorm (X ^ t) ≠ ⊤) : extendedTraceNorm (((r : ℂ) • X) ^ t) ≠ ⊤ := by
  rw [smul_rpow h _ hr t ht, (extendedTraceNorm_isNorm (0 : K →L[ℂ] K) _ _).2.2.1]
  exact ENNReal.mul_ne_top eNorm_ne_top hX

omit [CompleteSpace K] in
theorem smul_heat_injective {X : K →L[ℂ] K} (h : Function.Injective X) {r : ℝ} (hr : 0 < r) :
    Function.Injective ((r : ℂ) • X) := fun ξ η e ↦ h <| by
  have h0 : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
  rw [smul_apply, smul_apply] at e
  exact smul_right_injective K h0 e

/-- Example 2: a sector stays one if its energy is shifted by `c ≥ 0`. The spin grows by `c`. -/
theorem CircleNet.IsCovariantSector.shift {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)}
    {X : K →L[ℂ] K} {spin : ℝ} (h : A.IsCovariantSector R π U X spin) (c : ℝ) (hc : 0 ≤ c) :
    A.IsCovariantSector R π (fun x ↦ character c x * U x) (((Real.exp (-c) : ℝ) : ℂ) • X)
      (spin + c) where
  nontrivial := h.nontrivial
  family := h.family
  localisable := h.localisable
  irreducible := h.irreducible
  map_add x y := by
    ext1
    rw [character_mul_coe, h.map_add, Submonoid.coe_mul, Submonoid.coe_mul, character_mul_coe,
      character_mul_coe, smul_mul_smul_comm, ← Complex.exp_add]
    congr 2; push_cast; ring
  continuous ξ := by
    simp only [character_mul_coe, smul_apply]
    exact Continuous.smul (by fun_prop) (h.continuous ξ)
  turn := by
    rw [character_mul_coe, h.turn, smul_smul, ← Complex.exp_add]; congr 2; push_cast; ring
  covariant x I a ha := by rw [character_mul_conj]; exact h.covariant x I a ha
  nonneg := smul_nonneg (by exact_mod_cast (Real.exp_pos (-c)).le) h.nonneg
  le_one := smul_heat_le h.nonneg h.le_one (Real.exp_le_one_iff.2 (by linarith))
  injective := smul_heat_injective h.injective (Real.exp_pos _)
  extendedTraceNorm_rpow_ne_top t ht :=
    smul_heat_trace h.nonneg (Real.exp_pos _) t ht (h.extendedTraceNorm_rpow_ne_top t ht)
  rotation_comp x := by
    have h' : Commute (U x : K →L[ℂ] K) X := h.rotation_comp x
    rw [character_mul_coe]; exact ((h'.smul_left _).smul_right _).eq

/-! ### D2 -/

/-- `S` intertwines two families `ρ` and `π` of maps of the arc algebras of one net. It need not be
an isometry. `CircleNet.IsVacuumIntertwiner` is the case in which `ρ` is the vacuum representation.
D2 of `briefs/l68.md`. -/
def CircleNet.IsNetIntertwiner {K' : Type*} [NormedAddCommGroup K'] [InnerProductSpace ℂ K']
    (A : CircleNet H) (ρ : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (π : ProperArc → (H →L[ℂ] H) → (K' →L[ℂ] K')) (S : K →L[ℂ] K') : Prop :=
  ∀ I : ProperArc, ∀ a ∈ A.algebras I, π I a ∘L S = S ∘L ρ I a

example (A : CircleNet H) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)) (S : H →L[ℂ] K) :
    A.IsNetIntertwiner (fun _ a ↦ a) π S ↔ A.IsVacuumIntertwiner π S := Iff.rfl

/-! ### D4 -/

/-- A second representation `π` with rotations `U` of spin `spin` on the bins, the circuits and the
lifts of the cyclic vector code `C` of the net: isometric encodings that are covariant up to the
phase which makes `U` periodic, have summable refinement errors for the **same** circuits, and on
which the **same** lifts act as `π`. The code `C` has to be chosen after the list of the
representations. The structure compares every representation with the vacuum from below only: nothing
in it stops a local operator from telling two representations apart. The common interval algebra needs
the exterior comparison of the particular codes in addition. D4 of `briefs/l68.md`. -/
structure SectorVectorCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (C : CyclicVectorCode A R) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (spin : ℝ) where
  /-- The encoding of the representation space into the stage word space. -/
  code : ∀ k, K →L[ℂ] C.𝒟 k
  adjoint_comp_code : ∀ k, (code k)† ∘L code k = 1
  shift_comp_code : ∀ k, C.shift k ∘L code k =
    Complex.exp (-(2 * Real.pi * (spin / C.n k)) * Complex.I) •
      (code k ∘L (U (1 / C.n k) : K →L[ℂ] K))
  summable : Summable fun k ↦ ‖(C.circuit k).op ∘L code k - code (k + 1)‖
  tendsto_lift : ∀ I J h (a : A.algebras I),
    Tendsto (fun k ↦ ‖C.lift I J h a k ∘L code k - code k ∘L π I (a : H →L[ℂ] H)‖) atTop (𝓝 0)

theorem phase_zero (n : ℕ) :
    Complex.exp (-(2 * Real.pi * (((0 : ℝ) : ℂ) / n)) * Complex.I) = 1 := by simp

/-- Example: the code itself, for the vacuum representation. -/
def CyclicVectorCode.toSectorVectorCode {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    (C : CyclicVectorCode A R) : SectorVectorCode C (fun _ a ↦ a) R 0 where
  code := C.code
  adjoint_comp_code := C.adjoint_comp_code
  shift_comp_code k := by rw [phase_zero, one_smul]; exact C.shift_comp_code k
  summable := C.summable
  tendsto_lift := C.tendsto_lift

/-- Example of nonzero spin: the same encodings serve the shifted sector. -/
noncomputable def SectorVectorCode.shift {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {C : CyclicVectorCode A R} {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)}
    {U : ℝ → unitary (K →L[ℂ] K)} {spin : ℝ} (T : SectorVectorCode C π U spin) (c : ℝ) :
    SectorVectorCode C π (fun x ↦ character c x * U x) (spin + c) where
  code := T.code
  adjoint_comp_code := T.adjoint_comp_code
  shift_comp_code k := by
    rw [T.shift_comp_code, character_mul_coe, comp_smul, smul_smul, ← Complex.exp_add]
    congr 2; push_cast; ring
  summable := T.summable
  tendsto_lift := T.tendsto_lift

/-! ### D5 -/

/-- The finite spins of a second representation `π` with rotations `U` and heat `X` on the spins, the
circuits and the lifts of the finite spin tower `F` of the net, with energies `E` of its own and the
complementary energy `F.c` of the tower. Only `F.n`, `F.d`, `F.shift`, `F.c`, the circuits and the
lifts of `F` occur. As for `SectorVectorCode`, the exterior comparison of the representations is not
part of the structure. D5 of `briefs/l68.md`. -/
structure SectorSpins {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H}
    (F : FiniteSpinTower A R X₀) (π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K))
    (U : ℝ → unitary (K →L[ℂ] K)) (X : K →L[ℂ] K) (spin : ℝ) where
  /-- The energy bands of the representation. -/
  P : ℕ → K →L[ℂ] K
  isStarProjection : ∀ k, IsStarProjection (P k)
  P_succ_comp : ∀ k, P (k + 1) ∘L P k = P k
  tendsto_P : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ)
  /-- The encodings, with initial projection `P`. -/
  T : ∀ k, K →L[ℂ] SpinWords (F.n k) (F.d k)
  adjoint_comp_T : ∀ k, (T k)† ∘L T k = P k
  shift_comp_T : ∀ k, F.shift k ∘L T k =
    Complex.exp (-(2 * Real.pi * (spin / F.n k)) * Complex.I) •
      (T k ∘L (U (1 / F.n k) : K →L[ℂ] K))
  /-- The energy on the spins. -/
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

/-- Example: the tower itself, for the vacuum representation. -/
def FiniteSpinTower.toSectorSpins {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X : H →L[ℂ] H}
    (F : FiniteSpinTower A R X) : SectorSpins F (fun _ a ↦ a) R X 0 where
  P := F.P
  isStarProjection := F.isStarProjection
  P_succ_comp := F.P_succ_comp
  tendsto_P := F.tendsto_P
  T := F.T
  adjoint_comp_T := F.adjoint_comp_T
  shift_comp_T k := by rw [phase_zero, one_smul]; exact F.shift_comp_T k
  E := F.K
  E_nonneg := F.K_nonneg
  E_le := F.K_le
  shift_comp_E := F.shift_comp_K
  exp_neg_E := F.exp_neg_K
  exp_E_comp_T := F.exp_K_comp_T
  summable := F.summable
  tendsto_lift := F.tendsto_lift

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

end CftAnyons

namespace CategoryTheory.Center

universe v u

open CategoryTheory MonoidalCategory ExactPairing CftAnyons

/-! ### D6 -/

/-- Punctures for sectors with given spins: simple, pairwise not isomorphic, and the twist of the
puncture `ζ s` is `e^{2πi spin s}`, the full turn of the sector. The net, fusion and braiding do not
occur. The twist is the full turn of the ring, stated by the inverse twist of the library as
`θ • inverseTwist = 1`; that it is the ribbon twist is not proved in the library.
D6 of `briefs/l68.md`. -/
structure IsTwistMatching {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
    [MonoidalCategory C] [DaggerCategory C] {ι : Type*} (ζ : ι → Puncture C) (spin : ι → ℝ) :
    Prop where
  /-- The punctures are simple: their endomorphisms are scalars, and they are not zero. -/
  simple : ∀ s, ∀ h : (ζ s).obj.obj ⟶ (ζ s).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (ζ s).obj.obj.1
  ne_zero : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0
  /-- Different members have no morphisms between them. -/
  disjoint : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj ⟶ (ζ t).obj.obj, h.f = 0
  twist : ∀ s, Complex.exp (2 * Real.pi * spin s * Complex.I) •
    inverseTwist (ζ s).obj.obj (ζ s).dual = 𝟙 (ζ s).obj.obj.1

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [DaggerCategory C] [IsUnitaryFusionCategory C]
  {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The matching does not see which sector sits where. For every net with its vacuum dynamics and
every finite or infinite family of simple, pairwise different punctures the vacuum representation
with shifted energies matches the whole family. -/
theorem exists_vacuum_matching {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)}
    {X : H →L[ℂ] H} (hA : A.IsIrreducible) (hR : A.IsRotationCovariant R)
    (hX : NetDynamics A.vacuum R X) {ι : Type*} (ζ : ι → Puncture C)
    (hs : ∀ s, ∀ h : (ζ s).obj.obj ⟶ (ζ s).obj.obj, ∃ c : ℂ, h.f = c • 𝟙 (ζ s).obj.obj.1)
    (h0 : ∀ s, 𝟙 (ζ s).obj.obj.1 ≠ 0)
    (hd : ∀ s t, s ≠ t → ∀ h : (ζ s).obj.obj ⟶ (ζ t).obj.obj, h.f = 0) :
    ∃ spin : ι → ℝ, IsTwistMatching ζ spin ∧ ∀ s, ∃ (U : ℝ → unitary (H →L[ℂ] H))
      (X' : H →L[ℂ] H), A.IsCovariantSector R (fun _ a ↦ a) U X' (spin s) := by
  choose ω hω hωt using fun s ↦ exists_smul_inverseTwist_eq (ζ s).obj.obj (ζ s).obj.property
    (ζ s).dual (hs s)
  choose c hc hcω using fun s ↦ exists_nonneg_exp (hω s)
  refine ⟨c, ⟨hs, h0, hd, fun s ↦ by rw [hcω s]; exact hωt s⟩, fun s ↦ ?_⟩
  have h := (CircleNet.isCovariantSector_vacuum hA hR hX).shift (c s) (hc s)
  rw [zero_add] at h
  exact ⟨_, _, h⟩

end CategoryTheory.Center
