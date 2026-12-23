/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.BandApproximation
public import CftAnyons.Defs.BinWords
public import CftAnyons.Defs.StaticChain
public import Mathlib.Analysis.InnerProductSpace.Positive
import CftAnyons.ForMathlib.HermitianKronecker
import CftAnyons.Results.Limits.BottomBand
import CftAnyons.Results.Limits.LinkInteraction.Coefficients
import CftAnyons.Results.Limits.LinkInteraction.Free
import CftAnyons.Results.Limits.LinkInteraction.Ring
import CftAnyons.Results.Limits.LinkInteraction.Shift

/-!
# A local interaction of spins and links with any low band

The spins sit at the vertices of a graph and the registers on its edges. A move at a vertex acts on
one spin and adds one label to the registers of the edges at that vertex. The number of occupied
registers plus a small multiple of the moves has any supplied energy of the spins as its low band,
at the order given by the number of vertices. On a ring the Hamiltonian is a cyclic
nearest-neighbour energy whose factors are Hermitian matrices, the same at every site.

## Main results

* `CftAnyons.isBandApproximation_link`: `module: link-interaction.main`.
* `CftAnyons.isBandApproximation_linkRing`: `module: link-interaction.ring`.
* `CftAnyons.exists_pairEnergy_eq_linkRing`: `module: link-interaction.pair`.
-/

@[expose] public section

open ContinuousLinearMap Matrix
open scoped InnerProductSpace Kronecker

namespace CftAnyons

noncomputable section

section Main

/-- A self-adjoint operator that is `K` up to a scalar, for a self-adjoint `K`, is `K` up to a real
scalar. -/
private theorem exists_real_smul_one {X : Type*} [NormedAddCommGroup X] [InnerProductSpace ℂ X]
    [CompleteSpace X] {T K : X →L[ℂ] X} (hT : IsSelfAdjoint T) (hK : IsSelfAdjoint K)
    (h : ∃ z : ℂ, T = K + z • 1) : ∃ x : ℝ, T = K + (x : ℂ) • 1 := by
  obtain ⟨z, hz⟩ := h
  have h1 : T = K + (starRingEnd ℂ z) • 1 := by
    rw [← hT.star_eq, hz, star_add, hK.star_eq, star_smul, star_one]
    rfl
  refine ⟨z.re, ?_⟩
  have h2 : T = (2 : ℂ)⁻¹ • (T + T) := by rw [← two_smul ℂ, smul_smul]; norm_num
  rw [h2]
  nth_rw 1 [hz]
  rw [h1, add_add_add_comm, ← add_smul, Complex.add_conj, smul_add, ← two_smul ℂ K, smul_smul,
    smul_smul]
  congr 2
  · norm_num
  · push_cast; ring

/-- **A local interaction of spins and links with any low band.** Let every proper nonempty set of
vertices have an edge to its complement. For every `K ≥ 0` with ground energy zero on the spins, the
number of occupied links plus `τ` times the interaction, rescaled by `τ ^ (-N)` for `N` vertices
and shifted to the ground energy zero, has the energy `K` as its low band, with the insertion of
empty links as comparison map. `module: link-interaction.main` -/
theorem isBandApproximation_link {V E : Type*} [Fintype V] [DecidableEq V] [Fintype E]
    [DecidableEq E] {d : ℕ} [NeZero d] (s t : E → V) (hV : 2 ≤ Fintype.card V)
    (hcut : ∀ S : Finset V, S.Nonempty → S ≠ Finset.univ → 0 < cutSize s t S)
    (K : EuclideanSpace ℂ (V → Fin d) →L[ℂ] EuclideanSpace ℂ (V → Fin d)) (hK : 0 ≤ K)
    (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0) :
    let r : ℝ := (8 * max 1 ‖linkInteraction s t K‖)⁻¹
    let N := Fintype.card V
    ∀ τ : ℝ, 0 < τ → τ ≤ r / 2 → ∃ e : ℝ,
      let L := ((τ⁻¹ ^ N : ℝ) : ℂ) •
        (linkCost V E d + (τ : ℂ) • linkInteraction s t K - (e : ℂ) • 1)
      0 ≤ L ∧ (∃ ψ, ψ ≠ 0 ∧ L ψ = 0) ∧
        IsBandApproximation L K (linkInsert V E d) (2 * τ / r) (4 * τ / r ^ (N + 1))
          (3 / 4 * τ⁻¹ ^ N) := by
  intro r N τ hτ hτr
  have hN : 0 < N := by omega
  have hm : 0 < max 1 ‖linkInteraction s t K‖ := one_pos.trans_le (le_max_left _ _)
  have hr : 0 < r := by positivity
  have hrU : r * ‖linkInteraction s t K‖ ≤ 1 / 8 := by
    calc _ ≤ r * max 1 ‖linkInteraction s t K‖ := by gcongr; exact le_max_right _ _
      _ = 1 / 8 := by simp only [r]; field_simp
  have hKs : IsSelfAdjoint K := (nonneg_iff_isPositive.1 hK).isSelfAdjoint
  have hD := isSelfAdjoint_linkCost V E d
  have hU := isSelfAdjoint_linkInteraction s t K
  obtain ⟨J, hJ⟩ := exists_linkInsert_isometry V E d
  have hDJ : linkCost V E d ∘L J.toContinuousLinearMap = 0 := by
    rw [hJ, linkCost_comp_linkInsert]
  obtain ⟨F, hFs, -, -, -, -, hF, hB⟩ := exists_band_expansion (linkCost V E d)
    (linkInteraction s t K) 0 hD hU (.zero _) J hDJ one_pos hr
    (fun y hy ↦ by
      rw [one_mul]
      exact norm_sq_le_inner_linkCost fun x ↦ by rw [← hJ]; exact hy _ ⟨x, rfl⟩)
    (by simpa using hrU)
  rw [hJ] at hF hB
  obtain ⟨hFi, hFN⟩ := hF rfl N hN fun i hi ↦
    ⟨exists_circleIntegral_compression_eq_smul hcut K hi continuousOn_id, by
      simpa only [one_smul] using
        exists_circleIntegral_compression_eq_smul hcut K hi (κ := fun _ ↦ 1) continuousOn_const⟩
  have hFi' (i : ℕ) : ∃ x : ℝ, i < N → F i = (x : ℂ) • 1 := by
    by_cases hi : i < N
    · obtain ⟨x, hx⟩ := exists_real_smul_one (hFs i) (.zero _) (by simpa using hFi i hi)
      exact ⟨x, fun _ ↦ by rw [hx, zero_add]⟩
    · exact ⟨0, fun h ↦ absurd h hi⟩
  choose x hx using hFi'
  obtain ⟨xN, hxN⟩ : ∃ x : ℝ, F N = K + (x : ℂ) • 1 := by
    refine exists_real_smul_one (hFs N) hKs ?_
    obtain ⟨z, hz⟩ := hFN
    obtain ⟨z', hz'⟩ :=
      exists_circleIntegral_compression_card (E := E) (s := s) (t := t) hcut hN hKs
    exact ⟨z' + z, by rw [hz, add_smul, ← add_assoc]; exact congrArg (· + z • 1) hz'⟩
  have hsum : ∑ i ∈ Finset.range (N + 1), ((τ : ℂ) ^ i) • F i =
      ((∑ i ∈ Finset.range N, τ ^ i * x i + τ ^ N * xN : ℝ) : ℂ) • 1 + ((τ ^ N : ℝ) : ℂ) • K := by
    rw [Finset.sum_range_succ, hxN, Finset.sum_congr rfl fun i hi ↦ by
      rw [hx i (Finset.mem_range.1 hi), smul_smul], ← Finset.sum_smul]
    push_cast
    rw [smul_add, smul_smul, add_smul]
    abel
  have hB' := hB τ hτ hτr N
  rw [hsum, smul_zero, add_zero] at hB'
  have hs : 0 < τ ^ N := pow_pos hτ N
  set φ : LinkSpace V E d := EuclideanSpace.single (0, 0) 1
  have hφ : ‖φ‖ = 1 := by simp [φ]
  have hφD : linkCost V E d φ = 0 := by
    have := congrArg (fun T ↦ T (EuclideanSpace.single 0 1)) (linkCost_comp_linkInsert V E d)
    rwa [ContinuousLinearMap.comp_apply, linkInsert_single] at this
  have hφa : (⟪φ, (linkCost V E d + (τ : ℂ) • linkInteraction s t K) φ⟫_ℂ).re ≤ 1 / 16 := by
    rw [add_apply, hφD, zero_add]
    calc _ ≤ ‖φ‖ * (‖(τ : ℂ) • linkInteraction s t K‖ * ‖φ‖) := (Complex.re_le_norm _).trans
          ((norm_inner_le_norm _ _).trans (by gcongr; exact le_opNorm _ _))
      _ = τ * ‖linkInteraction s t K‖ := by
          rw [hφ, one_mul, mul_one, norm_smul, Complex.norm_real, Real.norm_of_nonneg hτ.le]
      _ ≤ r / 2 * ‖linkInteraction s t K‖ := by gcongr
      _ ≤ 1 / 16 := by linarith
  obtain ⟨e, h1, h2, h3⟩ := hB'.sub_lowest (hD.add (.smul (Complex.conj_ofReal _) hU)) hs hK hK0
    hφ hφa (by norm_num)
  have hs' : (τ ^ N)⁻¹ = τ⁻¹ ^ N := (inv_pow τ N).symm
  rw [hs'] at h1 h2 h3
  refine ⟨e, h1, h2, h3.mono le_rfl (le_of_eq ?_) ?_⟩
  · rw [div_pow]
    field_simp
    ring
  · rw [div_eq_mul_inv _ (τ ^ N), hs']
    gcongr
    norm_num

/-- **A translation-invariant local interaction on a ring with any low band.** Let `K ≥ 0` have
ground energy zero on a ring of `n ≥ 2` spins and commute with the shift. The Hamiltonian of links
on the ring for `K`, shifted to the ground energy zero, has the energy `K` as its low band up to
errors of order `τ`, with the insertion of zero labels as comparison map, and energies of order
`τ ^ (-n)` above. `module: link-interaction.ring` -/
theorem isBandApproximation_linkRing {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (hK : 0 ≤ K) (hK0 : ∃ ψ, ψ ≠ 0 ∧ K ψ = 0)
    {sh : SpinWords n d →L[ℂ] SpinWords n d} (hsh : IsBinShift (spinWordBasis n d) sh)
    (hKsh : sh ∘L K = K ∘L sh) :
    ∃ τ₀ c : ℝ, 0 < τ₀ ∧ ∀ τ : ℝ, 0 < τ → τ ≤ τ₀ → ∃ e : ℝ,
      0 ≤ linkRing K τ - (e : ℂ) • 1 ∧ (∃ ψ, ψ ≠ 0 ∧ (linkRing K τ - (e : ℂ) • 1) ψ = 0) ∧
        IsBandApproximation (linkRing K τ - (e : ℂ) • 1) K (linkRingInsert n d) (c * τ) (c * τ)
          (3 / 4 * τ⁻¹ ^ n) := by
  obtain ⟨Θ, hΘ, hΘJ⟩ := exists_rotated_coordinates hn hsh hKsh
  have hmain := isBandApproximation_link (fun i : ZMod n ↦ i) (fun i ↦ i + 1)
    (by rwa [ZMod.card]) (fun S ↦ cutSize_ring_pos) K hK hK0
  rw [ZMod.card] at hmain
  set m := max 1 ‖linkInteraction (fun i : ZMod n ↦ i) (fun i ↦ i + 1) K‖
  have hm : 1 ≤ m := le_max_left _ _
  set r : ℝ := (8 * m)⁻¹
  have hr : 0 < r := by positivity
  have hr1 : r ≤ 1 := inv_le_one_of_one_le₀ (by linarith)
  refine ⟨r / 2, 4 / r ^ (n + 1), by positivity, fun τ hτ hτr ↦ ?_⟩
  obtain ⟨e, h1, ⟨ψ, hψ, hψL⟩, h3⟩ := hmain τ hτ hτr
  have hL : Θ.conjStarAlgEquiv (((τ⁻¹ ^ n : ℝ) : ℂ) • (linkCost (ZMod n) (ZMod n) d + (τ : ℂ) •
      linkInteraction (fun i : ZMod n ↦ i) (fun i ↦ i + 1) K - (e : ℂ) • 1)) =
        linkRing K τ - ((τ⁻¹ ^ n * e : ℝ) : ℂ) • 1 := by
    rw [smul_sub, map_sub, hΘ, smul_smul, map_smul, map_one, Complex.ofReal_mul]
  refine ⟨τ⁻¹ ^ n * e, ?_, ⟨Θ ψ, by simpa using hψ, ?_⟩, ?_⟩
  · rw [← hL, nonneg_iff_isPositive]
    have h4 := (nonneg_iff_isPositive.1 h1).conj_adjoint
      (Θ : _ →L[ℂ] EuclideanSpace ℂ (ZMod n → LinkLetter n d))
    rwa [LinearIsometryEquiv.adjoint_eq_symm] at h4
  · rw [← hL, LinearIsometryEquiv.conjStarAlgEquiv_apply_apply, Θ.symm_apply_apply, hψL, map_zero]
  · rw [← hL, ← hΘJ]
    refine (h3.conj Θ).mono ?_ (le_of_eq (by ring)) le_rfl
    rw [mul_div_right_comm]
    gcongr
    · norm_num
    · exact pow_le_of_le_one hr.le hr1 (Nat.succ_ne_zero n)

end Main

section Pair

variable {n : ℕ} [NeZero n] {X : Type*} [Fintype X] [DecidableEq X]

/-- The operator on words of length `n` that acts by the matrix `T` on the letters `j`, `j + 1`. -/
private def bondAt (j : ZMod n) :
    Matrix (X × X) (X × X) ℂ →ₗ[ℂ]
      EuclideanSpace ℂ (ZMod n → X) →L[ℂ] EuclideanSpace ℂ (ZMod n → X) where
  toFun T := Matrix.toEuclideanCLM (𝕜 := ℂ) (of fun x y ↦
    if ∀ i, i ≠ j → i ≠ j + 1 → x i = y i then T (x j, x (j + 1)) (y j, y (j + 1)) else 0)
  map_add' S T := by
    rw [← map_add]
    congr 1
    ext x y
    simp only [of_apply, Matrix.add_apply]
    split_ifs <;> simp
  map_smul' c T := by
    rw [RingHom.id_apply, ← map_smul]
    congr 1
    ext x y
    simp only [of_apply, Matrix.smul_apply]
    split_ifs <;> simp

private theorem pairAt_eq_bondAt (A B : Matrix X X ℂ) (j : ZMod n) :
    pairAt A B j = bondAt j (A ⊗ₖ B) := rfl

private theorem adjoint_bondAt (j : ZMod n) (T : Matrix (X × X) (X × X) ℂ) :
    adjoint (bondAt j T) = bondAt j Tᴴ := by
  rw [← ContinuousLinearMap.star_eq_adjoint]
  change star (Matrix.toEuclideanCLM (𝕜 := ℂ) _) = Matrix.toEuclideanCLM (𝕜 := ℂ) _
  rw [← map_star]
  congr 1
  ext x y
  simp only [star_apply, of_apply, conjTranspose_apply, apply_ite star, star_zero, eq_comm]

private theorem monomialOp_eq {ι : Type*} [Fintype ι] [DecidableEq ι] (f : ι → ι) (c : ι → ℂ) :
    monomialOp f c = Matrix.toEuclideanCLM (𝕜 := ℂ)
      (of fun x y ↦ if x = f y then c y else 0) := by
  refine ContinuousLinearMap.coe_injective ((EuclideanSpace.basisFun ι ℂ).toBasis.ext fun y ↦ ?_)
  ext x
  simp [monomialOp]

/-- A diagonal bond matrix that reads the first letter only. -/
private theorem monomialOp_id_eq_sum_bondAt (p : X → Prop) [DecidablePred p] :
    monomialOp id (fun x : ZMod n → X ↦ ((Finset.univ.filter fun j ↦ p (x j)).card : ℂ)) =
      ∑ j, bondAt j (diagonal fun z ↦ if p z.1 then 1 else 0) := by
  rw [monomialOp_eq]
  simp only [bondAt, LinearMap.coe_mk, AddHom.coe_mk]
  rw [← map_sum]
  congr 1
  ext x y
  simp only [of_apply, id_eq, Matrix.sum_apply]
  by_cases hxy : x = y
  · subst hxy
    simp [Finset.sum_boole]
  · rw [ite_eq_right hxy, eq_comm]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    split_ifs with h
    · refine diagonal_apply_ne _ fun h' ↦ hxy (funext fun i ↦ ?_)
      rw [Prod.mk.injEq] at h'
      by_cases hi : i = j
      · exact hi ▸ h'.1
      · by_cases hi' : i = j + 1
        · exact hi' ▸ h'.2
        · exact h i hi hi'
    · rfl

end Pair

section Ring

variable {n d : ℕ} [NeZero n]

/-- The bond matrix of a move: the second site of the bond moves its spin and adds to its register,
the first site subtracts from its register. -/
private def moveMatrix (b : ZMod n → Fin d × Fin d) :
    Matrix (LinkLetter n d × LinkLetter n d) (LinkLetter n d × LinkLetter n d) ℂ :=
  of fun x y ↦ if x = ((y.1.1, y.1.2 - (fun i ↦ b (i - 1), 1)), (y.2.1 + (b 0).1, y.2.2 + (b, 1)))
    then weylPhase (b 0) y.2.1 else 0

private theorem linkRingMove_add_one (hn : 2 ≤ n) (j : ZMod n) (b : ZMod n → Fin d × Fin d) :
    linkRingMove n d (j + 1) b = bondAt j (moveMatrix b) := by
  have : Fact (1 < n) := ⟨hn⟩
  have hj : j ≠ j + 1 := by simp
  rw [linkRingMove, monomialOp_eq]
  simp only [bondAt, LinearMap.coe_mk, AddHom.coe_mk]
  congr 1
  ext x y
  simp only [of_apply, moveMatrix, ← ite_and, add_sub_cancel_right, Function.update_of_ne hj]
  refine if_congr ⟨fun h ↦ ?_, fun ⟨h, h'⟩ ↦ funext fun i ↦ ?_⟩ rfl rfl
  · subst h
    refine ⟨fun i hi hi' ↦ by simp [hi, hi'], ?_⟩
    simp
  · rw [Prod.mk.injEq] at h'
    by_cases hi : i = j
    · subst hi
      simp [h'.1]
    · by_cases hi' : i = j + 1
      · subst hi'
        simp [hi, h'.2]
      · simp [hi, hi', h i hi hi']

/-- The Hamiltonian of links is one cyclic nearest-neighbour energy with Hermitian factors.
`module: link-interaction.pair` -/
theorem exists_pairEnergy_eq_linkRing {n d : ℕ} [NeZero n] [NeZero d] (hn : 2 ≤ n)
    (K : SpinWords n d →L[ℂ] SpinWords n d) (τ : ℝ) :
    ∃ P Q : LinkLetter n d × LinkLetter n d → Matrix (LinkLetter n d) (LinkLetter n d) ℂ,
      (∀ α, (P α).IsHermitian ∧ (Q α).IsHermitian) ∧ pairEnergy n P Q = linkRing K τ := by
  let a (b : ZMod n → Fin d × Fin d) : ℂ :=
    linkRoot n (cutCoefficient (fun i : ZMod n ↦ i) fun i ↦ i + 1) (weylCoeff K b)
  let T : Matrix (LinkLetter n d × LinkLetter n d) (LinkLetter n d × LinkLetter n d) ℂ :=
    ((τ⁻¹ ^ n : ℝ) : ℂ) • ((diagonal fun z ↦ if z.1.2 ≠ 0 then 1 else 0) +
      (τ : ℂ) • ∑ b, (a b • moveMatrix b + (starRingEnd ℂ (a b)) • (moveMatrix b)ᴴ))
  have hT : T.IsHermitian := by
    have h₀ : (diagonal fun z : LinkLetter n d × LinkLetter n d ↦
        if z.1.2 ≠ 0 then (1 : ℂ) else 0).IsHermitian :=
      isHermitian_diagonal_of_self_adjoint _ (by ext; simp [apply_ite])
    have h₁ : (∑ b, (a b • moveMatrix b +
        (starRingEnd ℂ (a b)) • (moveMatrix b)ᴴ)).IsHermitian := by
      simp [IsHermitian, conjTranspose_sum, conjTranspose_smul, add_comm]
    rw [IsHermitian, conjTranspose_smul, conjTranspose_add, conjTranspose_smul, h₀.eq, h₁.eq]
    simp only [Complex.star_def, Complex.conj_ofReal, T]
  obtain ⟨P, Q, hPQ, h⟩ := hT.exists_eq_sum_kronecker
  refine ⟨P, Q, hPQ, ?_⟩
  calc pairEnergy n P Q = ∑ j, bondAt j T := by
        simp only [pairEnergy, pairAt_eq_bondAt, h, map_sum]
    _ = ((τ⁻¹ ^ n : ℝ) : ℂ) • (∑ j, bondAt j (diagonal fun z ↦ if z.1.2 ≠ 0 then 1 else 0) +
        (τ : ℂ) • ∑ j, ∑ b, (a b • linkRingMove n d (j + 1) b +
          (starRingEnd ℂ (a b)) • adjoint (linkRingMove n d (j + 1) b))) := by
        simp only [T, map_smul, map_add, map_sum, linkRingMove_add_one hn, adjoint_bondAt,
          Finset.smul_sum, Finset.sum_add_distrib, smul_add]
    _ = linkRing K τ := by
        rw [← monomialOp_id_eq_sum_bondAt fun z : LinkLetter n d ↦ z.2 ≠ 0]
        exact congrArg (fun S ↦ ((τ⁻¹ ^ n : ℝ) : ℂ) • (monomialOp id _ + (τ : ℂ) • S))
          (Equiv.sum_comp (Equiv.addRight (1 : ZMod n)) fun j ↦ ∑ b,
            (a b • linkRingMove n d j b + (starRingEnd ℂ (a b)) • adjoint (linkRingMove n d j b)))

end Ring

end

end CftAnyons
