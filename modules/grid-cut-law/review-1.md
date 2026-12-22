# Review 1 of grid-cut-law
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

Both statements are true as typed and the proof is correct. The findings do not touch the truth of either output.

## Findings
1. **minor**, output `gaps`, for the orchestrator: it does not carry the base case of the moving vacuum by itself. J_0 moves the cut ξ_i to
   x_i − x_0 with radius ρ_0, and `cut-change.change_all` needs |y_i − s − ξ_i| + ρ_0 ≤ r_i, where `moving-vacuum-data` gives only
   ε_0 + ρ_0 ≤ r_i. So the displacement must be at most ε_0. `gaps` at k = 0 bounds the differences of neighbours by 3ε_0, and these can add up:
   for m = q = 18 displacements of 27ε_0 are compatible with its conclusion. The needed fact is ⟨3⟩1 of ⟨2⟩4 in ⟨1⟩3, already proved. Repair,
   either here or as a private lemma of `moving-vacuum`: an output `anchor`, for `h₀`, `hq`, `cutLaw ξ (cutJitter q) 0 x ≠ 0` and a lift s of x 0:
   `∃ y : Fin m → ℝ, (∀ i, (y i : UnitAddCircle) = x i) ∧ y 0 = s ∧ ∀ i, |y i - (s + ξ i)| < cutJitter q 0`.
   Adding it now is cheaper than reopening an accepted interface. The later stages need nothing more, see "Use" below.
2. **nit**, type of `normalised`: `hq` and `hg` are not needed. With `hg`, `hq` follows from `hL`; for g = 0 both sides are 0, since N_k ≥ 1.
   They are harmless and match the statement. If the linter reports one as unused, drop it from the type.
3. **nit**, types: both use `0 : Fin (cutCount m k)` and `i + 1` there, so `Defs/CutLaw` must supply the instance `NeZero (cutCount m k)`.
   The draft `Definitions.lean` has it (`cutCount_neZero`); the entry `cut-count` does not mention it.

## Checked
- **Types in Lean.** Both outputs elaborate against the `lean_form` of the database (`scratch/review-grid-cut-law/Stmt.lean`, with `sorry` as
  proofs). With coercions printed: `1 / q`, `1 / 16`, `3 / (64 * q)` and `cutJitter` are real divisions with q cast first; `i.val / 2 ^ k = j.val` is
  the intended natural division, and j < m always exists since N_k = 2^k m; `∑ … ^ 2 = …` parses as (∑ F²) = L^{N_k}. The offset in `gridPoint` is real.
- **Junk and small cases.** No junk value of a division or a root enters, as ε_j > 0. m = 1: `normalised` has the empty product at stage 0 and, at stage 1,
  i + 1 = i with norm 0, and it holds; `gaps` is vacuous. The gaps of ξ add up to 1 by `next-cut`, so the hypotheses force m ≥ 17 and q ≥ 17, and they are
  satisfiable (m = q = 18, equal gaps). `normalised` needs nothing of ξ.
- **`normalised`, rederived.** One-variable sum with a shift θ in [0,1), including i = −p with θ = 0 and p/L = 1/2; the pairing; 2p ≤ L; the bijection with ℤ/L;
  the sum over the new labels first, whose midpoints need not lie on the grid. Exact brute force in rationals: (m,k,L) = (1,0,64), (2,0,64), (2,0,128), (1,1,256),
  (1,1,512) with random ξ, and the inner sum for 300 random pairs at L = 256. Without divisibility it fails (L = 100, m = 2: 28928/3, not 10000), so `hL` matters.
- **`gaps`, rederived.** Every step of ⟨1⟩3, in particular: the last label at stage 0 and in ⟨3⟩6; that the norm is the forward gap, which rests on 0 < d_i < 1/2
  with 61ε_0 below and 1/16 + 3/1024 above; that 2i and 2i+1 have the same j; the recursion 3 − 2^{-k} + 2^{-k-1} = 3 − 2^{-k-1}. Random and extreme jitters, exact, m = 17 to
  23, k ≤ 5: the bound (3 − 2^{-k})ε_0 always holds, the worst error is 2.966ε_0, so the constant is nearly sharp.
- **Use.** From `gaps`, 2^k·gap lies in [61/(64q), 1/16 + 3/1024). This gives circle cuts of radius ρ_k = 1/(16q2^k), the shoulder conditions of
  `change_all` with x' = x and of `insert_all`, gaps below 1/n_k = 2^{-k}/8, and the test ≥ ¾·2^{-k}/q of R2 with the grid error of R3. In the step from k to k+1 the
  even entries of the lift y are a lift of the old cuts with positive gaps, so no compatibility clause is needed. `normalised` is the normalisation of T_k with
  h = 1/(ng).
- Scripts: `scratch/review-grid-cut-law/check.py`, `base.py`. Not checked: a Lean proof, and the consumers beyond the conditions named here.
