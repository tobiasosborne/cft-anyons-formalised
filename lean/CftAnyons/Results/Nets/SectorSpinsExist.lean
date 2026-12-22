/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Defs.CovariantSector
public import CftAnyons.Defs.ExteriorComparison
public import CftAnyons.Defs.SectorSpins
public import CftAnyons.Defs.SectorVectorCode
public import CftAnyons.Results.Nets.FiniteSpinTowerExists
import CftAnyons.ForMathlib.IsometryCompression

/-! # One finite spin tower serves finitely many covariant sectors

A cyclic vector code of a net and codes of finitely many covariant sectors on it give one finite
spin tower with finite spins of all the sectors. The construction of the tower and the lemmas about
one list are the parts of `CftAnyons.Results.Nets.FiniteSpinTowerExists`. The images of different
sectors in the spins need not be orthogonal, and the band of a sector may be zero at some stages. -/

@[expose] public section

open scoped InnerProduct InnerProductSpace Topology ComplexOrder
open ContinuousLinearMap Filter NormedSpace

namespace CftAnyons

section OneSector

variable {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
  {A : CircleNet H} {R : ℝ → unitary (H →L[ℂ] H)} {X₀ : H →L[ℂ] H} {C : CyclicVectorCode A R}
  {π : ProperArc → (H →L[ℂ] H) → (K →L[ℂ] K)} {U : ℝ → unitary (K →L[ℂ] K)} {X : K →L[ℂ] K}
  {spin : ℝ}

private theorem phase_smul_mem_unitary (x : ℝ) {W : K →L[ℂ] K} (hW : W ∈ unitary (K →L[ℂ] K)) :
    Complex.exp (x * Complex.I) • W ∈ unitary (K →L[ℂ] K) := by
  have hz : star (Complex.exp (x * Complex.I)) * Complex.exp (x * Complex.I) = 1 := by
    rw [Complex.star_def, Complex.conj_mul', Complex.norm_exp_ofReal_mul_I]
    norm_num
  exact Unitary.smul_mem_of_mem (Unitary.mem_iff.mpr ⟨hz, by rw [mul_comm]; exact hz⟩) hW

/-- The finite spins of one sector on a tower `F` whose alphabets catch the energy bands of the
sector above `r k` and whose penalties exceed the energies `-log (r k)`. -/
private theorem exists_sectorSpins_of_tower (h : A.IsCovariantSector R π U X spin)
    (S : SectorVectorCode C π U spin) {F : FiniteSpinTower A R X₀} (hn : F.n = C.n) {ε : ℕ → ℝ}
    (hε : ∀ k, 0 < ε k) (hε1 : ∀ k, ε k < 1) (hεs : Summable ε)
    {e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k} (he : ∀ k, (e k)† ∘L e k = 1)
    (hSe : ∀ k, C.shift k ∘L e k = e k ∘L F.shift k)
    (hL : ∀ k, ‖e (k + 1) ∘L (F.circuit k).op - (C.circuit k).op ∘L e k‖ ≤ ε k)
    (hlift : ∀ I J h b k, F.lift I J h b k = (e k)† ∘L C.lift I J h b k ∘L e k) {r : ℕ → ℝ}
    (hr : ∀ k, 0 < r k ∧ r k ≤ 1 ∧ r k ∉ spectrum ℝ X)
    (hproj : ∀ k, IsStarProjection (energyBand X (r k)))
    (hnest : ∀ k, energyBand X (r (k + 1)) ∘L energyBand X (r k) = energyBand X (r k))
    (hlim : ∀ ξ, Tendsto (fun k ↦ energyBand X (r k) ξ) atTop (𝓝 ξ))
    (hcut : ∀ k, ‖(1 - e k ∘L (e k)†) ∘L S.code k ∘L energyBand X (r k)‖ ≤ ε k)
    (hc : ∀ k, -Real.log (r k) ≤ F.c k) :
    ∃ T : SectorSpins F π U X spin, (∀ k, T.P k = energyBand X (r k)) ∧
      Tendsto (fun k ↦ ‖e k ∘L T.T k - S.code k ∘L T.P k‖) atTop (𝓝 0) := by
  -- the phase that makes the rotations periodic goes into the unitary of the list
  let W (k : ℕ) : K →L[ℂ] K :=
    Complex.exp (-(2 * Real.pi * (spin / C.n k)) * Complex.I) • (U (1 / C.n k) : K →L[ℂ] K)
  have hW k : W k ∈ unitary (K →L[ℂ] K) := by
    simpa [W] using
      phase_smul_mem_unitary (-(2 * Real.pi * (spin / C.n k))) (U (1 / C.n k)).property
  have hWX k : W k ∘L X = X ∘L W k := by
    simp only [W, smul_comp, comp_smul, h.rotation_comp]
  obtain ⟨T, hT, hST, hsum, herr⟩ := exists_finite_encodings (fun k ↦ (hε k).le) hε1 hεs he
    (fun k ↦ (C.isBinShift k).mem_unitary) (fun k ↦ (F.isBinShift k).mem_unitary) hSe
    (fun k ↦ norm_le_one_of_adjoint_comp_self (C.circuit k).adjoint_comp_op) hL
    S.adjoint_comp_code hW (fun k ↦ by rw [S.shift_comp_code, comp_smul]) S.summable hproj hnest
    (fun k ↦ comp_energyBand_comm X (r k) (W k) (hWX k)) hcut
  choose E hE0 hEc hSE hheat htime using fun k ↦ exists_encoded_energy h.nonneg h.le_one
    h.injective (hr k).1 (hr k).2.1 (hr k).2.2 (hproj k) (hT k) (F.isBinShift k).mem_unitary
    (hW k) (hST k) (hWX k) (hc k)
  refine ⟨{
    P := fun k ↦ energyBand X (r k)
    isStarProjection := hproj
    P_succ_comp := hnest
    tendsto_P := hlim
    T := T
    adjoint_comp_T := hT
    shift_comp_T := fun k ↦ by
      have hnr : (F.n k : ℝ) = C.n k := by rw [hn]
      have hnc : (F.n k : ℂ) = C.n k := by rw [hn]
      rw [hST, hnr, hnc, comp_smul]
    E := E
    E_nonneg := hE0
    E_le := hEc
    shift_comp_E := hSE
    exp_neg_E := hheat
    exp_E_comp_T := htime
    summable := hsum
    tendsto_lift := fun I J hIJ a ξ ↦ by
      simp only [hlift]
      exact tendsto_norm_compression_comp_sub e he S.code
        (fun k ↦ norm_le_one_of_adjoint_comp_self (S.adjoint_comp_code k)) _ hlim T herr _
        (C.lift I J hIJ a) _ (C.norm_lift_le I J hIJ a) (S.tendsto_lift I J hIJ a) ξ },
    fun _ ↦ rfl, herr⟩

/-- Encodings that are close to `M k` on the bands `P k` are close to `M k` on every vector. -/
private theorem tendsto_norm_encoding_sub {𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒟 k)]
    [∀ k, InnerProductSpace ℂ (𝒟 k)] [∀ k, CompleteSpace (𝒟 k)] {T M : ∀ k, K →L[ℂ] 𝒟 k}
    (hM : ∀ k, (M k)† ∘L M k = 1) {P : ℕ → K →L[ℂ] K}
    (hP : ∀ ξ, Tendsto (fun k ↦ P k ξ) atTop (𝓝 ξ))
    (hT : Tendsto (fun k ↦ ‖T k - M k ∘L P k‖) atTop (𝓝 0)) (ξ : K) :
    Tendsto (fun k ↦ ‖T k ξ - M k ξ‖) atTop (𝓝 0) := by
  have h : Tendsto (fun k ↦ ‖T k - M k ∘L P k‖ * ‖ξ‖ + ‖P k ξ - ξ‖) atTop (𝓝 0) := by
    simpa using (hT.mul_const ‖ξ‖).add (tendsto_iff_norm_sub_tendsto_zero.mp (hP ξ))
  refine squeeze_zero (fun _ ↦ norm_nonneg _) (fun k ↦ ?_) h
  calc
    ‖T k ξ - M k ξ‖ = ‖(T k - M k ∘L P k) ξ + M k (P k ξ - ξ)‖ := by
      simp only [sub_apply, comp_apply, map_sub, sub_add_sub_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add ((T k - M k ∘L P k).le_opNorm ξ)
      ((M k).norm_map_iff_adjoint_comp_self.mpr (hM k) _).le)

/-- The matrix elements of contractions between two pairs of bounded sequences of vectors that
approach each other have the same limit. -/
private theorem tendsto_inner_of_tendsto_norm_sub {𝒟 : ℕ → Type*} [∀ k, NormedAddCommGroup (𝒟 k)]
    [∀ k, InnerProductSpace ℂ (𝒟 k)] {O : ∀ k, 𝒟 k →L[ℂ] 𝒟 k} (hO : ∀ k, ‖O k‖ ≤ 1)
    {x x' y y' : ∀ k, 𝒟 k} {a b : ℝ} (hx' : ∀ k, ‖x' k‖ ≤ a) (hy : ∀ k, ‖y k‖ ≤ b)
    (hx : Tendsto (fun k ↦ ‖x' k - x k‖) atTop (𝓝 0))
    (hy' : Tendsto (fun k ↦ ‖y' k - y k‖) atTop (𝓝 0)) {z : ℂ}
    (h : Tendsto (fun k ↦ ⟪y k, O k (x k)⟫_ℂ) atTop (𝓝 z)) :
    Tendsto (fun k ↦ ⟪y' k, O k (x' k)⟫_ℂ) atTop (𝓝 z) := by
  have hOv k (v : 𝒟 k) : ‖O k v‖ ≤ ‖v‖ := by simpa using (O k).le_of_opNorm_le (hO k) v
  have hb : Tendsto (fun k ↦ ‖y' k - y k‖ * a + b * ‖x' k - x k‖) atTop (𝓝 0) := by
    simpa using (hy'.mul_const a).add (hx.const_mul b)
  have hd : Tendsto (fun k ↦ ⟪y' k, O k (x' k)⟫_ℂ - ⟪y k, O k (x k)⟫_ℂ) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun k ↦ ?_) hb
    have heq : ⟪y' k, O k (x' k)⟫_ℂ - ⟪y k, O k (x k)⟫_ℂ =
        ⟪y' k - y k, O k (x' k)⟫_ℂ + ⟪y k, O k (x' k - x k)⟫_ℂ := by
      rw [inner_sub_left, map_sub, inner_sub_right, sub_add_sub_cancel]
    rw [heq]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left ((hOv k _).trans (hx' k)) (norm_nonneg _))
    · exact (norm_inner_le_norm _ _).trans
        (mul_le_mul (hy k) (hOv k _) (norm_nonneg _) ((norm_nonneg _).trans (hy k)))
  simpa using hd.add h

/-- The exterior comparison passes from the word spaces of the code `C` to the spins of the tower
`F` with the compressed operators `(e k)† ∘L O k ∘L e k` and the same limits. -/
private theorem hasExteriorComparison_of_charts {F : FiniteSpinTower A R X₀}
    (S : SectorVectorCode C π U spin) (T : SectorSpins F π U X spin)
    {e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k} (he : ∀ k, (e k)† ∘L e k = 1)
    (hsupport : ∀ k (I : ProperArc) (O : C.𝒟 k →L[ℂ] C.𝒟 k),
      (∃ (j : ZMod (C.n k)) (r : ℕ) (hr : 0 < r) (hrn : r < C.n k),
        (cellArc (C.n k) r j hr hrn).CompactlyInside I ∧
          IsBinSupportedOn (C.basis k) (cyclicArc (C.n k) r j : Set (ZMod (C.n k))) O) →
      ∃ (j : ZMod (F.n k)) (r : ℕ) (hr : 0 < r) (hrn : r < F.n k),
        (cellArc (F.n k) r j hr hrn).CompactlyInside I ∧
          IsBinSupportedOn (spinWordBasis (F.n k) (F.d k))
            (cyclicArc (F.n k) r j : Set (ZMod (F.n k))) ((e k)† ∘L O ∘L e k))
    (hF : Tendsto (fun k ↦ ‖e k ∘L F.T k - C.code k ∘L F.P k‖) atTop (𝓝 0))
    (hT : Tendsto (fun k ↦ ‖e k ∘L T.T k - S.code k ∘L T.P k‖) atTop (𝓝 0)) {ℓ : ℝ}
    (h : A.HasExteriorComparison π C.basis C.code S.code ℓ) :
    F.HasExteriorComparison π T.T ℓ := by
  intro I hI
  refine (h I hI).mono (Submodule.span_mono ?_)
  rintro ζ ⟨W, ξ₀, ⟨O, hO, hOs, hOW⟩, hW, rfl⟩
  refine ⟨W, ξ₀, ⟨fun k ↦ (e k)† ∘L O k ∘L e k,
    fun k ↦ (norm_adjoint_comp_comp_le (he k) _).trans (hO k), ?_, fun ξ η ↦ ?_⟩, hW, rfl⟩
  · filter_upwards [hOs] with k hk
    exact hsupport k _ _ hk
  · -- the partial isometry `F.T k` and the isometry `e k` do not increase the norm
    have hξ k : ‖e k (F.T k ξ)‖ ≤ ‖ξ‖ := by
      rw [(e k).norm_map_iff_adjoint_comp_self.mpr (he k)]
      have hT1 : ‖F.T k‖ ≤ 1 := by
        have h1 : ‖F.T k‖ * ‖F.T k‖ ≤ 1 := by
          rw [← norm_adjoint_comp_self, F.adjoint_comp_T]
          exact (F.isStarProjection k).norm_le
        nlinarith [norm_nonneg (F.T k)]
      simpa using (F.T k).le_of_opNorm_le hT1 ξ
    have hlim := tendsto_inner_of_tendsto_norm_sub hO hξ
      (fun k ↦ ((S.code k).norm_map_iff_adjoint_comp_self.mpr (S.adjoint_comp_code k) η).le)
      (tendsto_norm_encoding_sub C.adjoint_comp_code F.tendsto_P hF ξ)
      (tendsto_norm_encoding_sub S.adjoint_comp_code T.tendsto_P hT η) (hOW ξ η)
    simpa only [comp_apply, adjoint_inner_right] using hlim

end OneSector

/-- One finite spin tower `F` of the net carries finite spins of finitely many covariant sectors,
with the bins, the depth and the width of the cyclic vector code `C` they are cut from. The charts
`e k` act on the letters by `σ k`, give the lifts of `F` by compression and compare the encodings in
norm. The exterior comparison of a sector with the vacuum passes from the codes to the spins. The
list of the sectors may be empty. `module: sector-spins-exist.exists` -/
theorem exists_sectorSpins {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : CircleNet H) (R : ℝ → unitary (H →L[ℂ] H)) (X₀ : H →L[ℂ] H)
    (hX : NetDynamics A.vacuum R X₀) (C : CyclicVectorCode A R)
    {ι : Type*} [Finite ι] {K : ι → Type*} [∀ s, NormedAddCommGroup (K s)]
    [∀ s, InnerProductSpace ℂ (K s)] [∀ s, CompleteSpace (K s)]
    {π : ∀ s, ProperArc → (H →L[ℂ] H) → (K s →L[ℂ] K s)} {U : ∀ s, ℝ → unitary (K s →L[ℂ] K s)}
    {X : ∀ s, K s →L[ℂ] K s} {spin : ι → ℝ}
    (h : ∀ s, A.IsCovariantSector R (π s) (U s) (X s) (spin s))
    (S : ∀ s, SectorVectorCode C (π s) (U s) (spin s)) :
    ∃ (F : FiniteSpinTower A R X₀) (T : ∀ s, SectorSpins F (π s) (U s) (X s) (spin s))
      (σ : ∀ k, Fin (F.d k) ↪ C.β k) (e : ∀ k, SpinWords (F.n k) (F.d k) →L[ℂ] C.𝒟 k),
      F.n = C.n ∧ F.depth = C.depth ∧ F.width = C.width ∧ (∀ k, ((F.n k : ℝ)) ^ 2 ≤ F.c k) ∧
      (∀ k x, (R x : H →L[ℂ] H) ∘L F.P k = F.P k ∘L (R x : H →L[ℂ] H)) ∧
      (∀ k, X₀ ∘L F.P k = F.P k ∘L X₀) ∧
      (∀ s k x, (U s x : K s →L[ℂ] K s) ∘L (T s).P k = (T s).P k ∘L (U s x : K s →L[ℂ] K s)) ∧
      (∀ s k, X s ∘L (T s).P k = (T s).P k ∘L X s) ∧
      (∀ k (v : ZMod (F.n k) → Fin (F.d k)) (w : ZMod (C.n k) → C.β k),
        (∀ i : ℕ, w i = σ k (v i)) → e k (spinWordBasis (F.n k) (F.d k) v) = C.basis k w) ∧
      (∀ I J h a k, F.lift I J h a k = (e k)† ∘L C.lift I J h a k ∘L e k) ∧
      Tendsto (fun k ↦ ‖e k ∘L F.T k - C.code k ∘L F.P k‖) atTop (𝓝 0) ∧
      (∀ s, Tendsto (fun k ↦ ‖e k ∘L (T s).T k - (S s).code k ∘L (T s).P k‖) atTop (𝓝 0)) ∧
      ∀ s ℓ, A.HasExteriorComparison (π s) C.basis C.code (S s).code ℓ →
        F.HasExteriorComparison (π s) (T s).T ℓ := by
  have := Fintype.ofFinite ι
  obtain ⟨ε, hε, hε1, hεs⟩ := exists_summable_errors
  choose r hr hband hnest hlim using fun s ↦ exists_energy_bands (h s).nonneg (h s).le_one
    (h s).injective (h s).extendedTraceNorm_rpow_ne_top
  have hlog s k : 0 ≤ -Real.log (r s k) :=
    neg_nonneg.mpr (Real.log_nonpos (hr s k).1.le (hr s k).2.1)
  -- one alphabet catches the bands of all sectors, one penalty exceeds all their energies
  obtain ⟨F, σ, e, ⟨hn, hdepth, hwidth⟩, ⟨hac, hnc⟩, ⟨hRP, hXP⟩, hcut, ⟨he, heQ⟩, hev, hSe, hL,
    hlift, hsupport, herr⟩ := exists_finiteSpinTower_of_eventually hX C hε hε1 hεs
      (fun k G ↦ ∀ s, ‖(1 - alphabetProjection (C.basis k) G) ∘L (S s).code k ∘L
        energyBand (X s) (r s k)‖ ≤ ε k)
      (fun k G hG hcover ↦ eventually_all.mpr fun s ↦ by
        have := (hband s k).2
        exact eventually_alphabet_cutoff (C.basis k) ((S s).code k) _ (hε k) hG hcover)
      (a := fun k ↦ ∑ s, -Real.log (r s k)) (fun k ↦ Finset.sum_nonneg fun s _ ↦ hlog s k)
  choose T hTP hT using fun s ↦ exists_sectorSpins_of_tower (h s) (S s) hn hε hε1 hεs he hSe hL
    hlift (hr s) (fun k ↦ (hband s k).1) (hnest s) (hlim s) (fun k ↦ by rw [heQ k]; exact hcut k s)
    (fun k ↦ (Finset.single_le_sum (f := fun s ↦ -Real.log (r s k)) (fun s _ ↦ hlog s k)
      (Finset.mem_univ s)).trans (hac k))
  refine ⟨F, T, σ, e, hn, hdepth, hwidth, hnc, hRP, hXP, fun s k x ↦ ?_, fun s k ↦ ?_, hev, hlift,
    herr, hT, fun s _ hs ↦ hasExteriorComparison_of_charts (S s) (T s) he hsupport herr (hT s) hs⟩
  · rw [hTP]
    exact comp_energyBand_comm (X s) (r s k) _ ((h s).rotation_comp x)
  · rw [hTP]
    exact comp_energyBand_comm (X s) (r s k) _ rfl

end CftAnyons
