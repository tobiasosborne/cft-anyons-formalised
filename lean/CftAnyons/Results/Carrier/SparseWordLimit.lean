/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.ForMathlib.IsometryTransfer
public import CftAnyons.Results.Carrier.NeutralRingSchedule
public import CftAnyons.Results.Carrier.SparseProgram
public import CftAnyons.Results.Carrier.SparseSelectorLimit
public import CftAnyons.Results.Carrier.TraceNorm
public import CftAnyons.Results.Carrier.UnitChart

/-!
# The word Hamiltonian converges to the spin Hamiltonian

`programOnData hR K` turns a Hamiltonian `K` on spin words of length `n` into an operator on the
data of the unit clock on `N = n * R` sites, and `wordHamiltonian` is the clock Hamiltonian of this
operator. The three outputs of `sparse-selector-limit` are applied to the chart of `unit-chart` with
`s = N ^ 2`, `δ = N⁻²` and one candidate. The comparison map `wordComparison` is the coherent idle
embedding of the chart after the insertion of the spin words at the offset `0`. The thresholds
depend on `N` only, not on `n`, `R` and the number `d` of letters separately.

## Main results

* `CftAnyons.UnitChart.exists_traceNorm_exp_wordHamiltonian_sub_le`: the heat converges in
  trace norm.
* `CftAnyons.UnitChart.exists_norm_exp_wordHamiltonian_comp_sub_le`: the evolution converges
  in norm, uniformly for bounded times.
* `CftAnyons.UnitChart.exists_wordHamiltonian_band`: an invariant band with a gap of `N ^ 36 / 4`.
-/

@[expose] public section

open ContinuousLinearMap Module Filter
open scoped InnerProduct InnerProductSpace TensorProduct Topology
namespace CftAnyons.UnitChart


section Thresholds

private theorem exists_log_threshold : ∃ N₁ : ℕ, ∀ N : ℕ, N₁ ≤ N →
    (N : ℝ) + (Real.log 3 + N * (Real.log 4 + 3 * Real.log N)) ≤ (N : ℝ) ^ 2 := by
  have h := (Real.isLittleO_log_id_atTop.bound (by norm_num : (0 : ℝ) < 1 / 12)).natCast_atTop
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.1 (h.and (eventually_ge_atTop 6))
  refine ⟨N₁, fun N hN ↦ ?_⟩
  obtain ⟨hlog, h6⟩ := hN₁ N hN
  have h6' : (6 : ℝ) ≤ N := by exact_mod_cast h6
  have hle : Real.log N ≤ 1 / 12 * N := by
    simpa [abs_of_nonneg (by linarith : (0 : ℝ) ≤ N)] using (le_abs_self _).trans hlog
  have h3 : Real.log 3 ≤ 2 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  have h4 : Real.log 4 ≤ 3 := (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
  nlinarith

private theorem exists_exp_threshold {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∃ N₂ : ℕ, ∀ N : ℕ, N₂ ≤ N → (N : ℝ) ^ 2 * Real.exp (-a * N) ≤ ε := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero 2 a ha).comp tendsto_natCast_atTop_atTop
  obtain ⟨N₂, hN₂⟩ := eventually_atTop.1 (h.eventually_le_const hε)
  exact ⟨N₂, fun N hN ↦ by simpa using hN₂ N hN⟩

variable {n R d : ℕ}

private theorem finrank_words_le (hn : 2 ≤ n) (hR : 2 ≤ R) (hd : d ^ n ≤ n * R) :
    finrank ℂ (PiLp 2 (Fibre n R (Fin d))) ≤ (4 * (n * R) ^ 3) ^ (n * R) := by
  classical
  have h : finrank ℂ (PiLp 2 (Fibre n R (Fin d))) =
      Fintype.card (Letter n R (Fin d)) ^ (n * R) := by
    rw [(WithLp.linearEquiv 2 ℂ (∀ w, Fibre n R (Fin d) w)).finrank_eq, finrank_pi_fintype]
    simp only [finrank_euclideanSpace, Fintype.card_pi, Fintype.card_sigma]
    exact (Fintype.sum_pow (fun a ↦ Fintype.card (Payload n R (Fin d) a)) (n * R)).symm
  rw [h]
  exact Nat.pow_le_pow_left (card_sigma_payload_le hn hR (by simpa using hd)) _

private theorem exists_dim_threshold : ∃ N₁ : ℕ, ∀ {n R d : ℕ}, 2 ≤ n → 2 ≤ R → N₁ ≤ n * R →
    d ^ n ≤ n * R → ((n * R : ℕ) : ℝ) +
      Real.log (2 + finrank ℂ (PiLp 2 (Fibre n R (Fin d)))) ≤ ((n * R : ℕ) : ℝ) ^ 2 := by
  obtain ⟨N₁, h⟩ := exists_log_threshold
  refine ⟨N₁, fun {n R d} hn hR hN hd ↦ le_trans ?_ (h _ hN)⟩
  have hpos : 0 < n * R := by positivity
  have hdim : (finrank ℂ (PiLp 2 (Fibre n R (Fin d))) : ℝ) ≤
      (4 * ((n * R : ℕ) : ℝ) ^ 3) ^ (n * R) := by exact_mod_cast finrank_words_le hn hR hd
  have hN1 : (1 : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast hpos
  have h1 : (1 : ℝ) ≤ (4 * ((n * R : ℕ) : ℝ) ^ 3) ^ (n * R) :=
    one_le_pow₀ (by nlinarith [one_le_pow₀ (n := 3) hN1])
  gcongr
  calc Real.log (2 + finrank ℂ (PiLp 2 (Fibre n R (Fin d))))
      ≤ Real.log (3 * (4 * ((n * R : ℕ) : ℝ) ^ 3) ^ (n * R)) :=
        Real.log_le_log (by positivity) (by linarith)
    _ = _ := by
        rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow,
          Real.log_mul (by norm_num) (by positivity), Real.log_pow]
        push_cast
        ring

end Thresholds

section Instance

private theorem traceNorm_transfer {S T G : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] [NormedAddCommGroup T] [InnerProductSpace ℂ T]
    [FiniteDimensional ℂ T] [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]
    {V : S →L[ℂ] G} {E : T →L[ℂ] S} {P A : S →L[ℂ] S}
    {B : T →L[ℂ] T} {M : G →L[ℂ] G} {a b : ℝ} (hV : ‖V‖ ≤ 1) (hVP : V ∘L P = V)
    (h₁ : traceNorm (M - V ∘L A ∘L adjoint V) ≤ a)
    (h₂ : traceNorm (P ∘L A - E ∘L B ∘L adjoint E) ≤ b) :
    traceNorm (M - (V ∘L E) ∘L B ∘L adjoint (V ∘L E)) ≤ a + b := by
  have hsplit : M - (V ∘L E) ∘L B ∘L adjoint (V ∘L E) =
      (M - V ∘L A ∘L adjoint V) + V ∘L (P ∘L A - E ∘L B ∘L adjoint E) ∘L adjoint V := by
    ext x
    have h (y : S) : V (P y) = V y := congr($hVP y)
    simp [adjoint_comp, h]
  rw [hsplit]
  refine (traceNorm_add_le _ _).trans (add_le_add h₁ (le_trans ?_ h₂))
  have h0 := traceNorm_nonneg (P ∘L A - E ∘L B ∘L adjoint E)
  refine (traceNorm_comp_comp_le _ _ _).trans ?_
  rw [(adjoint (𝕜 := ℂ) (E := S) (F := G)).norm_map]
  exact (mul_le_of_le_one_right (by positivity) hV).trans (mul_le_of_le_one_left h0 hV)

variable {n R d : ℕ}

/-- The data space of the sparse unit clock. -/
private abbrev Data (n R d : ℕ) := EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))

/-- The branch spaces of the sparse unit clock. -/
private abbrev branch (n R d : ℕ) (k : Fin (n * R - 1)) :
    Submodule ℂ (Data n R d) :=
  sparsePrefixSpace n R (Fin d) (k + 2)

/-- The inclusion of the intersection of the branch spaces. -/
private noncomputable abbrev incl (n R d : ℕ) : ↥(⨅ k, branch n R d k) →L[ℂ] Data n R d :=
  (⨅ k, branch n R d k).subtypeL

/-- The adjoint of the inclusion of the intersection of the branch spaces. -/
private noncomputable abbrev inclAdj (n R d : ℕ) : Data n R d →L[ℂ] ↥(⨅ k, branch n R d k) :=
  adjoint (𝕜 := ℂ) (E := ↥(⨅ k, branch n R d k)) (F := Data n R d) (incl n R d)

/-- The path chart of the sparse unit clock at `δ = N⁻²`. -/
private abbrev Chart (n R d : ℕ) :=
  ClockPathChart (F := Fibre n R (Fin d))
    (M := fun e : MoveEdge Unit (n * R) ↦ Fibre n R (Fin d) e.src) (((n * R : ℕ) : ℝ) ^ 2)⁻¹
    (fun _ ↦ ContinuousLinearMap.id ℂ _) (fun e ↦ pairMap e.1.2.1) () ℂ ℂ ℂ
    (Data n R d) LinearIsometry.id LinearIsometry.id (n * R - 1) le_rfl (branch n R d)

private theorem iInf_branch (hn : 2 ≤ n) (hR : 2 ≤ R) :
    ⨅ k, branch n R d k = sparsePrefixSpace n R (Fin d) (n * R) :=
  (sparsePrefixSpace_spec n R (Fin d) (by omega)).2.2.1 (by nlinarith)

private theorem subtypeL_comp_adjoint_of_eq {S : Type*} [NormedAddCommGroup S]
    [InnerProductSpace ℂ S] [FiniteDimensional ℂ S] {A B : Submodule ℂ S} (h : A = B) :
    A.subtypeL ∘L A.subtypeL† = B.subtypeL ∘L B.orthogonalProjectionOnto := by
  subst h
  rw [Submodule.adjoint_subtypeL]

private theorem ofFn_idleLetter {V : Type*} (marked : Prop) [Decidable marked] (x : Option V) :
    List.ofFn (idleLetter marked x : Letter n R V).2.1 = [x] := by
  generalize hl : (idleLetter marked x : Letter n R V) = l
  by_cases h : marked
  · rw [idleLetter_pos h] at hl
    subst hl
    rfl
  · rw [idleLetter_neg h] at hl
    subst hl
    rfl

open Classical in
private theorem single_word_transport {V : Type*} [Fintype V] (u : Fin (n * R) → Letter n R V)
    {w : Fin (n * R) → ClockLetter Unit (n * R)} (h : (fun i ↦ (u i).1) = w) :
    ∃ x : ∀ i, Payload n R V (w i), (∀ i, List.ofFn (x i).1 = List.ofFn (u i).2.1) ∧
      (PiLp.single 2 (fun i ↦ (u i).1) (EuclideanSpace.single (fun i ↦ (u i).2) 1) : Words n R V) =
        PiLp.single 2 w (EuclideanSpace.single x 1) := by
  subst h
  exact ⟨_, fun _ ↦ rfl, rfl⟩

private theorem exists_codeOperator [NeZero n] (hR : 0 < R)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) (hKN : ‖K‖ < (n * R : ℕ)) :
    let X := sparsePrefixSpace n R (Fin d) (n * R)
    haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
    ∃ L : X →L[ℂ] X, X.subtypeL ∘L L ∘L X.orthogonalProjectionOnto = programOnData hR K ∧
      (∀ v w : X, ⟪v, L w⟫_ℂ = ⟪L v, w⟫_ℂ) ∧ ‖L‖ ≤ (n * R : ℕ) := by
  intro X
  let : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
  obtain ⟨hQ, hPQ, hQP, -, hQN, -⟩ := programOnData_energy hR hK
  let Q := programOnData hR K
  refine ⟨X.orthogonalProjectionOnto ∘L Q ∘L X.subtypeL, ?_, fun v w ↦ ?_, ?_⟩
  · calc _ = (X.subtypeL ∘L X.orthogonalProjectionOnto) ∘L Q ∘L
          (X.subtypeL ∘L X.orthogonalProjectionOnto) := rfl
      _ = Q := by rw [hQP, hPQ]
  · have h := (isSelfAdjoint_iff_isSymmetric.1 hQ) (v : Data n R d) (w : Data n R d)
    simpa using h.symm
  · refine le_trans ?_ (hQN hKN.le)
    calc _ ≤ ‖X.orthogonalProjectionOnto‖ * (‖Q‖ * ‖X.subtypeL‖) :=
          (opNorm_comp_le _ _).trans (by gcongr; exact opNorm_comp_le _ _)
      _ ≤ 1 * (‖Q‖ * 1) := by
          gcongr
          exacts [X.orthogonalProjectionOnto_norm_le, X.norm_subtypeL_le]
      _ = ‖Q‖ := by ring

private theorem program_bound {N N' l : ℝ} (hN : 4 ≤ N) (hN' : N' ≤ N)
    (hl : l ≤ N) (hl0 : 0 ≤ l) :
    N * ((1 + (N + N') * ((N ^ 2)⁻¹) ^ 2) / ((N ^ 2)⁻¹) ^ 2) * l ≤ (N ^ 2) ^ 6 := by
  have h0 : 0 < N := by linarith
  have hZ : 1 + (N + N') * ((N ^ 2)⁻¹) ^ 2 ≤ 2 := by
    have : (N + N') * ((N ^ 2)⁻¹) ^ 2 ≤ 1 := by
      rw [inv_pow, ← div_eq_mul_inv, div_le_one (by positivity)]
      nlinarith [pow_le_pow_right₀ (by linarith : 1 ≤ N) (show 2 ≤ 4 by norm_num)]
    linarith
  calc _ ≤ N * (2 / ((N ^ 2)⁻¹) ^ 2) * N := by gcongr
    _ = 2 * N ^ 6 := by field_simp
    _ ≤ N ^ 6 * N ^ 6 := by
        gcongr
        exact (by linarith : 2 ≤ N).trans (le_self_pow₀ (by linarith) (by norm_num))
    _ = (N ^ 2) ^ 6 := by ring

open Classical in
private theorem wordComparison_eq [NeZero n] (hn : 2 ≤ n) (hR : 2 ≤ R) (c : Chart n R d)
    (hread : ∀ (j : Fin (n * R)) (e : Fin (n * R) → Option (Fin d))
      (x : ∀ i, Payload n R (Fin d) (clockPathWord () j .idle i)),
      EuclideanSpace.single e (1 : ℂ) ∈ sparsePrefixSpace n R (Fin d) (n * R) →
      (∀ i, List.ofFn (x i).1 = [e i]) →
        c.idle j (EuclideanSpace.single x 1) = (1 : ℂ) ⊗ₜ EuclideanSpace.single e 1) :
    wordComparison (show 0 < R by omega) = c.idleEmbedding (1 : ℂ) 1 ∘L
      (⨅ k, branch n R d k).subtypeL† ∘L sparseInsert n R d ⟨0, by omega⟩ := by
  classical
  refine ContinuousLinearMap.coe_injective
    ((EuclideanSpace.basisFun (ZMod n → Fin d) ℂ).toBasis.ext fun w ↦ ?_)
  simp only [OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply, coe_coe]
  let e := sparseWord (n := n) (R := R) ⟨0, by omega⟩ (w ∘ ZMod.finEquiv n)
  have heX : EuclideanSpace.single e (1 : ℂ) ∈ sparsePrefixSpace n R (Fin d) (n * R) := by
    have h := (sparseInsert_isometry (d := d) (n := n) (⟨0, by omega⟩ : Fin R)).2
      (EuclideanSpace.single w 1)
    rwa [sparseInsert_single] at h
  have heY : EuclideanSpace.single e (1 : ℂ) ∈ ⨅ k, branch n R d k := by
    rw [iInf_branch hn hR]
    exact heX
  have hJ : (adjoint (⨅ k, branch n R d k).subtypeL : Data n R d →L[ℂ] _)
      (EuclideanSpace.single e (1 : ℂ)) = (⟨_, heY⟩ : ↥(⨅ k, branch n R d k)) := by
    rw [Submodule.adjoint_subtypeL]
    exact Submodule.orthogonalProjectionOnto_mem_subspace_eq_self
      (⟨_, heY⟩ : ↥(⨅ k, branch n R d k))
  have hE : sparseInsert n R d ⟨0, by omega⟩ (EuclideanSpace.single w 1) =
      EuclideanSpace.single e 1 := by
    rw [sparseInsert_single]
  rw [comp_apply, comp_apply, hE, hJ, c.idleEmbedding_apply, wordComparison_single]
  simp only [one_pow, mul_one, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  let u (i : Fin (n * R)) : Letter n R (Fin d) := idleLetter (i = j) (e i)
  have hu : (fun i ↦ (u i).1) = clockPathWord () j .idle := by
    funext i
    rw [clockPathWord_idle_apply]
    by_cases hij : i = j <;> simp [u, idleLetter, hij]
  obtain ⟨x, hx, hxu⟩ := single_word_transport u hu
  have hxe : ∀ i, List.ofFn (x i).1 = [e i] := fun i ↦ by
    rw [hx i]
    exact ofFn_idleLetter _ _
  have hc : (c.idle j).symm ((1 : ℂ) ⊗ₜ EuclideanSpace.single e 1) =
      EuclideanSpace.single x (1 : ℂ) := by
    rw [← hread j e x heX hxe, LinearIsometryEquiv.symm_apply_apply]
  rw [Real.rpow_neg (by positivity), ← Real.sqrt_eq_rpow, Complex.coe_smul, hc]
  congr 1

/-- The hypotheses of the selector limit for the sparse unit clock. -/
private theorem exists_chart [NeZero n] [NeZero d] (hn : 2 ≤ n) (hR : 2 ≤ R)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) (hKN : ‖K‖ < (n * R : ℕ)) :
    let Q := programOnData (show 0 < R by omega) K
    let δ : ℝ := (((n * R : ℕ) : ℝ) ^ 2)⁻¹
    let h (e : HopEdge Unit (n * R)) : Fibre n R (Fin d) e.src →L[ℂ] Fibre n R (Fin d) e.tgt :=
      pairMap e.1.2.1
    let κ := program (n := n) (R := R) (V := Fin d) δ Q
    (∀ e, ‖h e‖ ≤ 1) ∧ (∀ w, IsSelfAdjoint (κ w)) ∧
    ‖blockDiag κ‖ ≤ (((n * R : ℕ) : ℝ) ^ 2) ^ 6 ∧
    ∃ c : Chart n R d,
      (∀ (e : HopEdge Unit (n * R)) (j : Fin (n * R)), e.src = clockPathWord () j .idle →
        ∀ v : ↥(⨅ k, branch n R d k),
        (blockOp e.src e.tgt (h e)
          (PiLp.single 2 (clockPathWord () j .idle)
            ((c.idle j).symm ((1 : ℂ) ⊗ₜ (v : Data n R d)))))
            (clockPathWord () (finRotate (n * R) j) .idle) =
          (c.idle (finRotate (n * R) j)).symm
            ((if (j : ℕ) + 1 = n * R then (1 : ℂ) else 1) • ((1 : ℂ) ⊗ₜ (v : Data n R d)))) ∧
      (∀ (j : Fin (n * R)) (v v' : ↥(⨅ k, branch n R d k)),
        ⟪c.kernelVec 1 1 j v', blockDiag κ (c.kernelVec 1 1 j v)⟫_ℂ =
        ⟪(v' : Data n R d), Q v⟫_ℂ) ∧
      wordComparison (show 0 < R by omega) = c.idleEmbedding (1 : ℂ) 1 ∘L
        (⨅ k, branch n R d k).subtypeL† ∘L sparseInsert n R d ⟨0, by omega⟩ := by
  intro Q δ h κ
  have hN : 4 ≤ n * R := Nat.mul_le_mul hn hR
  have hN4 : (4 : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast hN
  obtain ⟨L, hQL, hL, hLN⟩ := exists_codeOperator (show 0 < R by omega) hK hKN
  have hδ : 0 < δ := by positivity
  have hch := sparse_chart n R (Fin d) hn hR δ hδ L hL
  dsimp only at hch
  rw [hQL] at hch
  obtain ⟨hh, hκ, hB, c, hhop, hread, hker, -⟩ := hch
  refine ⟨hh, hκ, hB.trans (program_bound hN4 ?_ hLN L.opNorm_nonneg),
    c, fun e j he v ↦ ?_, hker, wordComparison_eq hn hR c ?_⟩
  · exact_mod_cast Nat.sub_le _ _
  · rw [ite_self, one_smul]
    exact hhop e j he v
  · convert hread

/-- The operator `K₀` of the selector limit is the program operator itself. -/
private theorem average_programOnData [NeZero n] (hn : 2 ≤ n) (hR : 2 ≤ R)
    {K : SpinWords n d →L[ℂ] SpinWords n d} (hK : IsSelfAdjoint K) :
    let J := incl n R d
    let J' := inclAdj n R d
    let Q := programOnData (show 0 < R by omega) K
    ((n * R : ℕ) : ℂ)⁻¹ • ∑ _j : Fin (n * R), J ∘L J' ∘L Q ∘L J ∘L J' = Q := by
  intro J J' Q
  obtain ⟨-, hPQ, hQP, -⟩ := programOnData_energy (show 0 < R by omega) hK
  have hP : J ∘L J' = _ := subtypeL_comp_adjoint_of_eq (iInf_branch (d := d) hn hR)
  have h : J ∘L J' ∘L Q ∘L J ∘L J' = Q := by
    rw [hP, ← comp_assoc, hP, hQP, hPQ]
  have hN : ((n * R : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (by positivity)
  rw [h, Finset.sum_const, Finset.card_univ, Fintype.card_fin, ← Nat.cast_smul_eq_nsmul ℂ,
    smul_smul, inv_mul_cancel₀ hN, one_smul]

private theorem excess_le (hn : 2 ≤ n) (hd : d ^ n ≤ n * R) (x : ℝ) :
    ((R : ℝ) - 1) * d ^ n * Real.exp x ≤ ((n * R : ℕ) : ℝ) ^ 2 * Real.exp x := by
  have h₁ : (d : ℝ) ^ n ≤ (n * R : ℕ) := by exact_mod_cast hd
  have h₂ : (R : ℝ) - 1 ≤ (n * R : ℕ) := by
    have : (R : ℝ) ≤ (n * R : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_left R (by omega)
    linarith
  rw [sq]
  gcongr

private theorem norm_idleEmbedding_comp_le (hN : n * R ≠ 0) (c : Chart n R d) :
    ‖c.idleEmbedding (1 : ℂ) 1 ∘L inclAdj n R d‖ ≤ 1 := by
  refine opNorm_comp_le_one ?_ ?_
  · exact opNorm_le_bound _ zero_le_one fun x ↦ by
      rw [one_mul]
      exact (c.norm_idleEmbedding _ norm_one norm_one hN x).le
  · exact opNorm_adjoint_subtypeL_le _

private theorem exists_midpoint (f g : ℂ) : ∃ f' g' : ℂ,
    (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) f' = (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) g' ∧
      (1 : ℝ) ^ 2 * (‖f - f'‖ ^ 2 + ‖g - g'‖ ^ 2) ≤
        ‖(LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) f - (LinearIsometry.id : ℂ →ₗᵢ[ℂ] ℂ) g‖ ^ 2 := by
  refine ⟨(f + g) / 2, (f + g) / 2, rfl, ?_⟩
  have h₁ : f - (f + g) / 2 = (f - g) / 2 := by ring
  have h₂ : g - (f + g) / 2 = -((f - g) / 2) := by ring
  rw [h₁, h₂, norm_neg, norm_div]
  simp only [LinearIsometry.id_apply, Complex.norm_ofNat]
  nlinarith [sq_nonneg ‖f - g‖]

end Instance

/-- The heat of the word Hamiltonian of `K` converges in trace norm to the heat of `K`, uniformly
under a lower bound on `K` and a bound on the trace at half the time.
`module: sparse-word-limit.heat` -/
theorem exists_traceNorm_exp_wordHamiltonian_sub_le {t c₀ Mtr ε : ℝ} (ht : 0 < t) (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n R d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 2 ≤ R) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R) (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K)
      (_ : ‖K‖ < (n * R : ℕ)) (_ : -c₀ • 1 ≤ K)
      (_ : (LinearMap.trace ℂ (SpinWords n d)
        (NormedSpace.exp (-(t / 2) • K) : SpinWords n d →L[ℂ] SpinWords n d)).re ≤ Mtr),
      let H := wordHamiltonian (programOnData (by omega) K)
      let D := wordComparison (d := d) (n := n) (show 0 < R by omega)
      traceNorm (NormedSpace.exp (-t • H) - D ∘L NormedSpace.exp (-t • K) ∘L adjoint D) ≤ ε := by
  obtain ⟨N₁, hN₁⟩ := exists_dim_threshold
  obtain ⟨N₂, hN₂⟩ := exists_exp_threshold (half_pos ht) one_pos
  obtain ⟨N₃, hN₃⟩ := exists_exp_threshold ht (half_pos hε)
  obtain ⟨n₀, hn₀⟩ := Selector.tendsto_selector_heat one_pos (c₀ := max c₀ 0) (Mtr := Mtr + 1) ht
    (half_pos hε)
  refine ⟨max (max N₁ (max N₂ N₃)) n₀, fun {n R d} _ _ hn hR hN hd K hK hKN hKc hKt ↦ ?_⟩
  intro H D
  obtain ⟨⟨hNN₁, hNN₂, hNN₃⟩, hNn₀⟩ : (N₁ ≤ n * R ∧ N₂ ≤ n * R ∧ N₃ ≤ n * R) ∧ n₀ ≤ n * R := by
    simpa only [max_le_iff] using hN
  obtain ⟨hh, hκ, hB, c, hhop, hker, hD⟩ := exists_chart hn hR hK hKN
  let Q := programOnData (show 0 < R by omega) K
  let P := incl n R d ∘L inclAdj n R d
  let V := c.idleEmbedding (1 : ℂ) 1 ∘L inclAdj n R d
  have hJ : inclAdj n R d ∘L incl n R d = 1 := adjoint_subtypeL_comp_subtypeL _
  have hP : P = (sparsePrefixSpace n R (Fin d) (n * R)).subtypeL ∘L
      (sparsePrefixSpace n R (Fin d) (n * R)).orthogonalProjectionOnto :=
    subtypeL_comp_adjoint_of_eq (iInf_branch (d := d) hn hR)
  have hav := average_programOnData hn hR hK
  obtain ⟨-, hPQ, hQP, -, -, hQc⟩ := programOnData_energy (show 0 < R by omega) hK
  rw [← hP] at hPQ hQP
  obtain ⟨hPa, hPP⟩ := subtypeL_comp_adjoint_subtypeL (⨅ k, branch n R d k)
  have hVP : V ∘L P = V := by
    calc V ∘L P = c.idleEmbedding (1 : ℂ) 1 ∘L (inclAdj n R d ∘L incl n R d) ∘L inclAdj n R d := rfl
      _ = V := by rw [hJ]; rfl
  have hbot := neg_smul_proj_le hPa hPP hPQ hQP (hQc (max c₀ 0) (le_max_right _ _)
    ((neg_smul_one_mono (le_max_left _ _)).trans hKc))
  have hdim : finrank ℂ ↥(⨅ k, branch n R d k) =
      finrank ℂ (sparsePrefixSpace n R (Fin d) (n * R)) := by rw [iInf_branch hn hR]
  have htr : (LinearMap.trace ℂ (Data n R d)
      (NormedSpace.exp (-(t / 2) • Q) : Data n R d →L[ℂ] Data n R d)).re -
      ((finrank ℂ (Data n R d) : ℝ) - finrank ℂ ↥(⨅ k, branch n R d k)) ≤ Mtr + 1 := by
    rw [hdim, trace_exp_sub_finrank _ _ _ (hP ▸ hQP)]
    refine (traceNorm_exp_programOnData_sub (by omega) hK (t / 2)).2.trans_le ?_
    exact add_le_add hKt ((excess_le hn hd _).trans (hN₂ _ hNN₂))
  have key := hn₀ _ _ hNn₀ (fun _ ↦ LinearIsometry.id)
    (fun _ ↦ LinearIsometry.id) (n * R - 1) le_rfl (branch n R d) (fun _ ↦ c)
    (fun _ ↦ exists_midpoint) () (1 : ℂ) (1 : ℂ) norm_one rfl (fun f _ _ ↦ ⟨f, by simp⟩)
    (fun q hq ↦ (hq rfl).elim) (fun _ ↦ 1) (fun _ ↦ norm_one) _ hh 1 (by simp) hhop _ hκ
    (fun _ ↦ programOnData _ K) hker _ (hN₁ hn hR hNN₁ hd) hB
  rw [hav] at key
  replace key := key hbot htr
  have hV : ‖V‖ ≤ 1 := norm_idleEmbedding_comp_le (Nat.mul_ne_zero (by omega) (by omega)) c
  have hex := (traceNorm_exp_programOnData_sub (show 0 < R by omega) hK t).1.trans_le
    ((excess_le hn hd _).trans (hN₃ _ hNN₃))
  rw [← hP] at hex
  have hDE : D = V ∘L sparseInsert n R d ⟨0, by omega⟩ := hD
  rw [hDE, ← add_halves ε]
  exact traceNorm_transfer hV hVP key hex

/-- The evolution of the word Hamiltonian of `K` on the range of the comparison map converges in
norm to the evolution of `K`, uniformly for `|t| ≤ T₀`. `module: sparse-word-limit.evolution` -/
theorem exists_norm_exp_wordHamiltonian_comp_sub_le {T₀ ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n R d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 2 ≤ R) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R) (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K)
      (_ : ‖K‖ < (n * R : ℕ)) (t : ℝ) (_ : |t| ≤ T₀),
      let H := wordHamiltonian (programOnData (by omega) K)
      let D := wordComparison (d := d) (n := n) (show 0 < R by omega)
      ‖NormedSpace.exp (((t : ℂ) * Complex.I) • H) ∘L D -
        D ∘L NormedSpace.exp (((t : ℂ) * Complex.I) • K)‖ ≤ ε := by
  obtain ⟨N₁, hN₁⟩ := exists_dim_threshold
  obtain ⟨n₀, hn₀⟩ := Selector.tendsto_selector_evolution one_pos (T₀ := T₀) hε
  refine ⟨max N₁ n₀, fun {n R d} _ _ hn hR hN hd K hK hKN t ht ↦ ?_⟩
  intro H D
  obtain ⟨hh, hκ, hB, c, hhop, hker, hD⟩ := exists_chart hn hR hK hKN
  obtain ⟨-, -, -, hQE, -⟩ := programOnData_energy (show 0 < R by omega) hK
  have key := hn₀ _ _ ((le_max_right _ _).trans hN) (fun _ ↦ LinearIsometry.id)
    (fun _ ↦ LinearIsometry.id) (n * R - 1) le_rfl (branch n R d) (fun _ ↦ c)
    (fun _ ↦ exists_midpoint) () (1 : ℂ) (1 : ℂ) norm_one rfl (fun f _ _ ↦ ⟨f, by simp⟩)
    (fun q hq ↦ (hq rfl).elim) (fun _ ↦ 1) (fun _ ↦ norm_one) _ hh 1 (by simp) hhop _ hκ
    (fun _ ↦ programOnData _ K) hker _ (hN₁ hn hR ((le_max_left _ _).trans hN) hd) hB
    (-t) (by rwa [abs_neg])
  rw [average_programOnData hn hR hK] at key
  simp only [Complex.ofReal_neg, neg_neg] at key
  have hDE : D = (c.idleEmbedding (1 : ℂ) 1 ∘L inclAdj n R d) ∘L
      sparseInsert n R d ⟨0, by omega⟩ := hD
  rw [hDE]
  refine norm_comp_sub_comp_le (opNorm_le_one_of_adjoint_comp (sparseInsert_isometry _).1) ?_ key
  exact exp_comp_eq_comp_exp (by rw [smul_comp, hQE, comp_smul])

/-- The band output of the selector limit for the word Hamiltonian. -/
private theorem exists_band_instance {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n R d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 2 ≤ R) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R) (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K)
      (_ : ‖K‖ < (n * R : ℕ)),
      let Q := programOnData (show 0 < R by omega) K
      let H := wordHamiltonian Q
      ∃ Φ W : ↥(⨅ k, branch n R d k) →L[ℂ] Words n R (Fin d),
        wordComparison (show 0 < R by omega) =
          Φ ∘L inclAdj n R d ∘L sparseInsert n R d ⟨0, by omega⟩ ∧
        let W' := adjoint (𝕜 := ℂ) (E := ↥(⨅ k, branch n R d k)) (F := Words n R (Fin d)) W
        W' ∘L W = 1 ∧ Commute H (W ∘L W') ∧
        ‖W - (Φ ∘L inclAdj n R d) ∘L incl n R d‖ ≤ ε ∧
        ‖W' ∘L H ∘L W - inclAdj n R d ∘L Q ∘L incl n R d‖ ≤ ε ∧
        ∀ x ∈ W.rangeᗮ, (((n * R : ℕ) : ℝ) ^ 2) ^ 18 / 4 * ‖x‖ ^ 2 ≤ RCLike.re ⟪x, H x⟫_ℂ := by
  obtain ⟨N₁, hN₁⟩ := exists_dim_threshold
  obtain ⟨n₀, hn₀⟩ := Selector.exists_selector_band one_pos hε
  refine ⟨max N₁ n₀, fun {n R d} _ _ hn hR hN hd K hK hKN ↦ ?_⟩
  intro Q H
  obtain ⟨hh, hκ, hB, c, hhop, hker, hD⟩ := exists_chart hn hR hK hKN
  have hav := average_programOnData hn hR hK
  have key := hn₀ _ _ ((le_max_right _ _).trans hN) (fun _ ↦ LinearIsometry.id)
    (fun _ ↦ LinearIsometry.id) (n * R - 1) le_rfl (branch n R d) (fun _ ↦ c)
    (fun _ ↦ exists_midpoint) () (1 : ℂ) (1 : ℂ) norm_one rfl (fun f _ _ ↦ ⟨f, by simp⟩)
    (fun q hq ↦ (hq rfl).elim) (fun _ ↦ 1) (fun _ ↦ norm_one) _ hh 1 (by simp) hhop _ hκ
    (fun _ ↦ programOnData _ K) hker _ (hN₁ hn hR ((le_max_left _ _).trans hN) hd) hB
  rw [hav] at key
  obtain ⟨W, hW⟩ := key
  exact ⟨_, W, hD, hW⟩

/-- The word Hamiltonian of `K` has an invariant band, the range of an isometry `W` of the sparse
code. On it the matrix elements are those of the program operator up to `ε`, and above it there is a
gap of `N ^ 36 / 4`. `module: sparse-word-limit.band` -/
theorem exists_wordHamiltonian_band {ε : ℝ} (hε : 0 < ε) :
    ∃ N₀ : ℕ, ∀ {n R d : ℕ} [NeZero n] [NeZero d] (_ : 2 ≤ n) (hR : 2 ≤ R) (_ : N₀ ≤ n * R)
      (_ : d ^ n ≤ n * R) (K : SpinWords n d →L[ℂ] SpinWords n d) (_ : IsSelfAdjoint K)
      (_ : ‖K‖ < (n * R : ℕ)),
      let Q := programOnData (show 0 < R by omega) K
      let H := wordHamiltonian Q
      let X := sparsePrefixSpace n R (Fin d) (n * R)
      haveI : CompleteSpace X := FiniteDimensional.completeSpace ℂ _
      ∃ W : X →ₗᵢ[ℂ] Words n R (Fin d),
        (∀ x, H (W x) ∈ LinearMap.range W.toLinearMap) ∧
        ‖W.toContinuousLinearMap ∘L X.orthogonalProjectionOnto ∘L sparseInsert n R d ⟨0, by omega⟩ -
          wordComparison (by omega)‖ ≤ ε ∧
        (∀ x y : X, ‖⟪W x, H (W y)⟫_ℂ -
          ⟪(x : EuclideanSpace ℂ (Fin (n * R) → Option (Fin d))), Q y⟫_ℂ‖ ≤ ε * ‖x‖ * ‖y‖) ∧
        ∀ x ∈ (LinearMap.range W.toLinearMap)ᗮ,
          ((n * R : ℕ) : ℝ) ^ 36 / 4 * ‖x‖ ^ 2 ≤ (⟪x, H x⟫_ℂ).re := by
  obtain ⟨N₀, hN₀⟩ := exists_band_instance hε
  refine ⟨N₀, fun {n R d} _ _ hn hR hN hd K hK hKN ↦ ?_⟩
  intro Q H X
  obtain ⟨Φ, W, hD, hW, hcomm, hnear, hcompr, hgap⟩ := hN₀ hn hR hN hd K hK hKN
  have hpow : (((n * R : ℕ) : ℝ) ^ 2) ^ 18 = ((n * R : ℕ) : ℝ) ^ 36 := by rw [← pow_mul]
  rw [hpow] at hgap
  obtain ⟨W', h₁, h₂, h₃, h₄⟩ := exists_linearIsometry_band (iInf_branch hn hR)
    (opNorm_le_one_of_adjoint_comp (sparseInsert_isometry _).1) hW hcomm hnear hcompr hgap
  refine ⟨W', h₁, ?_, h₃, h₄⟩
  rw [hD]
  exact h₂

/-- The hypotheses of the heat limit hold for `K = 1` on two bins with one letter, with `c₀ = 0` and
`Mtr = 1`: only the number `R` of sites in a bin grows. -/
example {ε : ℝ} (hε : 0 < ε) : ∃ N₀ : ℕ, ∀ {R : ℕ} (hR : 2 ≤ R) (_ : N₀ ≤ 2 * R),
    let H := wordHamiltonian
      (programOnData (show 0 < R by omega) (1 : SpinWords 2 1 →L[ℂ] SpinWords 2 1))
    let D := wordComparison (d := 1) (n := 2) (show 0 < R by omega)
    traceNorm (NormedSpace.exp (-(1 : ℝ) • H) -
      D ∘L NormedSpace.exp (-(1 : ℝ) • (1 : SpinWords 2 1 →L[ℂ] SpinWords 2 1)) ∘L adjoint D) ≤
        ε := by
  obtain ⟨N₀, h⟩ := exists_traceNorm_exp_wordHamiltonian_sub_le (t := 1) (c₀ := 0) (Mtr := 1)
    one_pos hε
  refine ⟨N₀, fun {R} hR hN ↦ h le_rfl hR hN ?_ 1 (IsSelfAdjoint.one _) ?_ ?_ ?_⟩
  · rw [one_pow]
    omega
  · refine lt_of_le_of_lt (norm_id_le (𝕜 := ℂ) (E := SpinWords 2 1)) ?_
    exact_mod_cast (by omega : 1 < 2 * R)
  · have h₀ : -(0 : ℝ) • (1 : SpinWords 2 1 →L[ℂ] SpinWords 2 1) = 0 := by
      ext
      simp
    exact h₀.trans_le (nonneg_iff_isPositive.2 isPositive_one)
  · have h₁ : NormedSpace.exp (-((1 : ℝ) / 2) • (1 : SpinWords 2 1 →L[ℂ] SpinWords 2 1)) =
        (Real.exp (-(1 / 2)) : ℂ) • 1 := by
      rw [← Algebra.algebraMap_eq_smul_one, ← NormedSpace.algebraMap_exp_comm,
        Algebra.algebraMap_eq_smul_one, ← Real.exp_eq_exp_ℝ]
      ext
      simp
    rw [h₁, toLinearMap_smul, map_smul, toLinearMap_one, LinearMap.trace_one]
    simp [finrank_euclideanSpace, Complex.exp_ofReal_re, -Complex.ofReal_neg]

end CftAnyons.UnitChart
