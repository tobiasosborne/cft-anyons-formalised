# Review 1 of smooth-projective-continuity

Module: `smooth-projective-continuity`. Reviewed text: commit `dff64d80` (branch `t3/smooth-projective-continuity`).
Reviewer: Claude Opus 5.6 (high). Date: 2026-12-23.
Verdict: **ACCEPT** (no blocker, no major, one minor, two nits)

## Findings

1. **minor**, `notes` of `module.toml` (not the statement, not the proof): the notes say "So the condition
   circle-net-projective-continuity is the strong continuity of the literature (Weiner, Section 2.2, p. 6)", and
   `briefs/goals-2026-12-23.md`, line 36, takes the module as that equivalence. The output proves less. Weiner asks for
   a strongly continuous homomorphism Diff₊(S¹) → U(H)/𝕋. The output ends at the numbers |⟨η, U(g)ξ⟩|, for sequences.
   Two steps stay on paper: (a) continuity of all |⟨η, U(g)ξ⟩| is continuity into U(H)/𝕋 with the quotient of the
   strong topology; (b) the C^∞ topology of the group is metrizable, and g_k → g in it exactly if suitable lifts
   converge uniformly with all derivatives. Both are true.
   Repair: say in the notes that (a) and (b) are paper steps, with this argument for (a). Replace U_k by W_k = U*U_k, so
   |⟨η, W_kξ⟩| → |⟨η, ξ⟩|. Fix a unit vector ξ₀ and phases z_k with z_k⟨ξ₀, W_kξ₀⟩ ≥ 0. Then V_k = z_kW_k has
   V_kξ₀ → ξ₀. For a unit vector η ⊥ ξ₀ there are phases c_k, d_k with V_kη − c_kη → 0 and
   V_k(ξ₀+η) − d_k(ξ₀+η) → 0. So d_k → 1 and c_k → 1, and V_k → 1 strongly. The converse is clear.
   When the module is verified, the note "it is not in Lean" of the definition `circle-net-projective-continuity`
   needs the same update.
2. **nit**, `statement` of the interface: it writes one sequence g_0, g_1, … whose member 0 is the limit. The Lean type and
   the Lamport proof have a sequence indexed by all of ℕ and a separate limit. The two are equivalent by a shift of the
   index. The wording of the Lamport statement (g_∞, f_∞) is the better one for the interface.
3. **nit**, step 1: "the Cayley map is a bijection" is `\dref{net-cayley}`, which is neither cited nor an input. It is
   only reached through `circle-turn-point`. In Lean the step is `circleTurnPoint_surjective` and
   `exists_int_of_circleTurnPoint_eq`.

## Checked

**Statement.** The type of the interface elaborates against the present `Defs` (scratch file, proof left out). Clause by
clause it says what the words say: f_k and f_0 are `ContDiff ℝ ∞` on the line; no periodicity or monotonicity is assumed;
`TendstoUniformly` is on all of ℝ and for every i, including i = 0; U is any function, and unitarity is not used. The
quantifiers over ξ, η stand after the sequence, as in the definition. Periodicity is not a hidden hypothesis: step 3
derives it from continuity and membership in the group. The unique integer shift between two lifts does no harm, because
each side of the equivalence is stated for arbitrary lifts. Degenerate cases n = 0, S empty and S a point are harmless.

**Families to sequences (steps 4 to 7).**
- Subsequence: the criterion with n_j → ∞ and any m_j, not required to increase, is right, and is Mathlib's
  `tendsto_of_subseq_tendsto`. The choice of m_j uses only the finitely many i ≤ j.
- Bump: χ(1) = e⁸e⁻⁴e⁻⁴ = 1. The support lies in [3/4, 5/4]; 2^(k−j) is ≤ 1/2 or ≥ 2 for k ≠ j. So F(2^-j, ·) = f_∞ + e_j
  exactly, and also for j = 0.
- Bounds: the product formula over subsets J is right, with 2^i terms. For k ≥ i + 1 all orders i − |J| are ≤ k, so the
  hypothesis on e_k applies, and k² − ki ≥ k. The bound is uniform in all (s, t), so there is no separate problem near s = 0
  or for s ≤ 0, where every term vanishes. The finitely many k ≤ i have no bound, and none is needed: they are smooth.
- Smoothness: the term-by-term argument is complete. `contDiff_tsum_of_eventually` has exactly this form, with the
  bound for each order required only for cofinitely many k.
- S ⊆ ℝ¹ and h: existence of h_s for each s ∈ S is shown, and step 2 makes h_0 and h_(2^-j) independent of the choice.
  F is smooth on the whole plane, so the hypothesis of the definition holds.

**Sequences to families (steps 8 to 11).**
- F(x, t+1) = F(x, t) + 1 is used only for x ∈ S. There F(x, ·) is smooth on ℝ by step 8 and describes h_x, so step 3
  applies. Nothing is claimed for x outside S.
- Step 8: the induction is right, with the neighbourhood depending on the order m. This matches `ContDiffAt ℝ ∞`. The
  convention "0 if not differentiable" agrees with `deriv`, so F_i(x, ·) is `iteratedDeriv i (F x)`.
- Step 9: only continuity of F_i at the points of {s} × [0, 1] is used, and s ∈ V_t gives the second half of ε. The finite
  cover gives one V for all of [0, 1]. Step 10 carries the bound to ℝ by the period 1 of the difference.
- Step 11: S is a subspace of a metric space, so sequences suffice.

Apart from nit 3 every step cites what it uses. There is no literature input, and none is missing.

**For the Lean prover** (no finding). ⟨2⟩1 of step 5 need not go through the sum over subsets:
`norm_iteratedFDeriv_mul_le` gives the binomial sum and the same constant 2^i.
