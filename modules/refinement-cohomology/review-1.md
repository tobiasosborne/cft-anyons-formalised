# Review 1 of refinement-cohomology
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). 2026-12-20.
Verdict: ACCEPT

Source: `research/reconstruction/refinement-complex.md` §6 at fcf0e13 (the mass functional, PR108.7 (i)–(iii), ⟨1⟩2–3), and its
review `research/reviews/reconstruction/refinement-complex.md` at fcf0e13 (PR108.7 ⟨1⟩1–3: "the image of coboundaries in ℝ^L is
contained in the line with components N_l − N_{l−1}. The quotient therefore has dimension at least L − 1").

## Findings

1. **nit**, statement of `coboundary` (interface and Lamport): "the numbers Λ_l(X_l)/(N_{l+1} − N_l) agree for all l on every
   coboundary". This holds only at steps with N_{l+1} ≠ N_l. The formal content, Λ_l(X_l) = (N_{l+1} − N_l)dμ(u), is right.
   Add "where N_{l+1} ≠ N_l".
2. **nit**, Remark: "A zero space K_k is excluded by ‖ξ⁻_k‖ = 1, and then all outputs are vacuous." It reads as if the outputs
   were vacuous in general. Say instead: "If some K_k = 0, the hypothesis ‖ξ⁻_k‖ = 1 fails and the outputs hold vacuously."
3. **nit**, unused hypotheses, all harmless. In `coboundary` and `rank`, hξp and hξm are used only at the fine levels
   (mass-functional.exact needs ‖ξ′_±‖ = 1). At k = 0 they follow from matching and V†V = 1 anyway. In `cocycle`, hξm at k = 0
   is unused. Not worth changing.

No blocker or major.

## Part A.3 and B: the statements and the hypothesis `hd`

- **`coboundary`** is the first two claims of (iii): "Λ_l kills map changes" (v enters with coefficient 0 at an exact step) and
  the ratio is dμ(u), the same at every step. The derivation is (9) at E = 0, as in the source's ⟨1⟩3.
- **`hd` as the encoding of strict isolation.** In the source ⟨1⟩2, ⟨ξ_s, Ḋ_n(u)ξ_s⟩ is the derivative of the simple bottom
  b_s(n) by first-order perturbation theory. Simplicity comes from the strict inequalities, which by the upstream review make each
  bottom simple within its puncture. The strict inequalities persist near h, so (5) can be differentiated:
  b₋(n) − b₊(n) = nμ gives (signed difference of expectations) = n·dμ_h(u). `hd` is exactly this identity at every level, with
  one function dμ shared by all levels and all u. That is the "one shared density direction". The Re is harmless, since Ḋ is
  self-adjoint. I judge it faithful and not stronger than what the source derives. Two weakenings, both in the safe direction:
  the ξ^± are any unit eigenvectors, neither bottoms nor simple, and dμ is any function. hd forces dμ to be linear when some
  N_k ≠ 0. Consequence worth knowing, and consistent with the source: hd at u = h gives b⁻_k − b⁺_k = N_k dμ(h). Exactness with
  matching gives b^±_{l+1} = b^±_l. So if w = (N_{l+1} − N_l)_l ≠ 0, then dμ(h) = 0 and b⁻_k = b⁺_k at every level. The
  hypotheses of `rank` with w ≠ 0 thus describe the massless exact tower, as PR108.7 (i) predicts (Λ(E) = (n − m)μ, and E = 0
  forces μ = 0). They are not contradictory: see the instance below.
- **`cocycle`** is the third claim of (iii): X_l = r_l t⁻_l |ξ⁻_{l+1}⟩⟨ξ⁻_l|, J = Π = 0. The source shows only d₂ = 0 through
  V*X = r|ξ⟩⟨ξ|. The interface correctly adds q(X_l) = 0, which needs ξ⁻ in one puncture τ at every level (`hτ`). In the source
  this holds because ξ_− is the bottom of the puncture R_− at both sizes and V preserves punctures. ⟨ξ⁻, ξ⁺⟩ = 0 holds in the
  source because R₊ and R₋ are different punctures. Here it is the explicit `hort`. Exactness is not needed, which is right.
- **`rank`** is "the degree-two cohomology has dimension at least L − 1". The quotient Z²/(Z² ∩ range d₁) with
  Z² = C² ∩ ker d₂ is the source's H²: at an exact tower range d₁ ⊆ Z² (refinement-complex `member` and `exact_second`), so it is
  ker(d₂|C²)/im d₁. Z² consists of all cocycles, not the physical defects, as upstream asked. The cardinal form
  L ≤ rank + 1 is the right way to say dim ≥ L − 1 without finiteness. For w = 0 it is weaker than the truth (L ≤ dim) but
  still true.
- Every requirement of upstream is explicit: one u and one dμ for the whole tower, hE (E = 0), matched bottoms (hVp, hVm,
  |t| = 1, unit vectors, eigen-equations), isolation/splitting through hd, and arbitrary cochains.
- No hypothesis is missing. t_s ≠ 0 follows from |t_s| = 1, and orthogonality and self-adjointness of the projections are fields
  of the tower.
- Degenerate cases. For L = 0, `rank` reads 0 ≤ rank + 1, and the step claims are empty. For U = 0, D_k = 0 and hd forces
  N_k dμ(0) = 0, and both sides of `coboundary` are 0. With all N_k equal, w = 0. For r = 0 the cocycle is 0. An empty ι is
  impossible, since τ : ι is given. A zero K_k makes the hypotheses false. All are true as typed.

## Example instance (Part A.3), checked numerically

L = 2, K₀ = ℂ², K₁ = ℂ³, K₂ = ℂ⁴, ι = {a, b}.
- D₀ = diag(1,1), D₁ = diag(1,1,5), D₂ = diag(1,1,5,7). V₀, V₁ are the inclusions e_i ↦ e_i (V†V = 1, exact: D_{l+1}V_l = V_lD_l).
- P^k_a = |e₁⟩⟨e₁|, P^k_b = 1 − P^k_a at every level (two nonzero punctures at every level; D and V preserve them).
- U = ℝ³, h = (1,0,0), B = ℝ, ∂b = (0,0,b) ≠ 0. N = (1, 2, 4). Ḋ_k(u) = u₁D_k + u₂N_k|e₁⟩⟨e₁| (self-adjoint, diagonal, so it
  commutes with the P's, and Ḋ_k(h) = D_k, Ḋ_k(∂b) = 0).
- ξ⁻_k = e₁, ξ⁺_k = e₂, b^± = 1, t^± = 1, τ = a, dμ(u) = u₂. Then hd reads N_k u₂ = N_k dμ(u), and hort holds.

w = (N₁ − N₀, N₂ − N₁) = (1, 2) ≠ 0. All tower axioms and all hypotheses of `rank` hold exactly (numpy, error 0). Computed over
ℝ: dim Z² = 40, dim range d₁ = 32, range d₁ ⊆ Z², so dim H² = 8 ≥ L − 1 = 1. Λ(range d₁) is the line ℝ(1, 2), and Λ(Z²) = ℝ².
The rank-one cocycle with r = (0.7, −1.3) satisfies all constraints of Z² exactly and has Λ = (0.7, −1.3).

## Part C: the steps

- ⟨1⟩1. The hypotheses of `mass-functional.exact` are checked against its verified type: finite dimension, D′ self-adjoint,
  V†V = 1, D′V = VD (from `T.defect l = 0`), coarse eigen-equations, |t^±| = 1, Vξ = tξ′ and fine unit norms. Its X is
  `(T.d1 c).1 l` with the same association. The regrouping and hd at k = l+1 and k = l were re-derived.
- ⟨1⟩2 re-derived: P_σξ⁻ = P_σP_τξ⁻ = 0 for σ ≠ τ. ⟨ξ⁻, P_σz⟩ = ⟨P_σξ⁻, z⟩ uses self-adjointness of P_σ, which is a field. So
  Σ_σ P′_σXP_σ = X.
- ⟨1⟩3. `mass-functional.prescribed` needs V†V = 1, |t⁻| = 1, Vξ⁻ = t⁻ξ′⁻, ‖ξ′⁻‖ = 1 and ⟨ξ⁻, ξ⁺⟩ = 0 at the coarse level, and all
  are given. Its X is literally the interface's `((r l : ℂ) * tm l) • rankOne ℂ (ξm l.succ) (ξm l.castSucc)`. d₂(X,0,0) = 0 by
  the definition and ⟨1⟩2.
- ⟨1⟩4–⟨1⟩8 and the QED are standard linear algebra: Λ is surjective on Z², Λ(B²) ⊆ ℝw, so Z²/B² surjects onto ℝ^L/ℝw with
  dim ≥ L − 1. The cardinal and universe handling named in the Remark (`LinearMap.lift_rank_le_of_surjective`,
  `Submodule.rank_quotient_add_rank`, `rank_span_le`) is plausible. A Lean prover fills it in.

## Checked

- Re-derived by hand: `coboundary` from mass-functional.exact and hd; q(X_l) = 0 and d₂(X,0,0) = 0 for the rank-one cocycles;
  Λ(X_l) = r_l (the plus term vanishes by hort); the rank argument. Also the consequence b⁻_k = b⁺_k for w ≠ 0 under the hypotheses
  of `rank`.
- Computed: the instance above, with all axioms and hypotheses, dim Z², dim B², range d₁ ⊆ Z², Λ(B²) and Λ(Z²), and one
  cocycle.
- Checked against the source: PR108.7 (iii) and its proof ⟨1⟩3, and the upstream review's reading of it (line in ℝ^L, quotient
  dimension ≥ L − 1, bottoms simple within their punctures).
- Not checked: elaboration of the interface types (taken from the interface note).
