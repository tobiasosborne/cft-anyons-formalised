# Review 1 of selector-path
Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date 2026-12-18.
Verdict: ACCEPT

## Findings
1. **nit**, step <2>8: no difference needs to be reversed. `row_done` already gives
   ‖u_{n−1} − (j⁰⊗1)g‖, in the orientation of the last main-path term of clock-form. Drop the last
   clause.
2. **nit**, step <2>15: clock-gap-spin.gap takes the comparison for the bare pair (i⁰_q, j⁰_q) as its
   hypothesis `hi` and has no compatibility hypothesis. So the citations of clock-gap-spin.comparison
   and clock-gap-spin.compatible are true but play no part. Cite gap with the stated hypothesis
   alone, or say that those two facts are used inside gap.
3. **nit**, step <1>1: self-adjointness is justified correctly from the operator form of
   clockSelector (a real diagonal plus Σ_e R_e*R_e). The listed input selector-sectors.nonneg is
   never cited. Either cite it here, since `0 ≤ C` includes self-adjointness, or say that it is unused.
4. **nit**, <1>3 against <2>7–<2>9: sweeps and branches are numbered from 1 by head offset in <1>3,
   and from 0 by chart index in the fields. <2>7–<2>9 convert between the two correctly. One sentence
   at <1>3 that "sweep s is chart index s − 1" would save the reader the bookkeeping.

## Checked
- **Statement.** Read it against L14 §2 (the kernel is the L10 kernel with the n − 1 branch entries
  appended, each δ times the idle vector, and Z = 1 + (2n−1)δ²) and against the module notes (L10:
  m = 0, Z = 1 + nδ²; L14, L15: m = n − 1). It is the formal one-mark kernel and gap for a simple
  puncture, with the dimension-free constant taken from clock-gap-spin.gap. I believe it is true. The
  only non-simple-puncture content of L7 is excluded, and the notes say so.
- **Edges (check 1).** I re-derived the five transitions from the Lean `Move` and `clockPathWord`
  definitions in both orientations. Source B⁰R occurs in a block only in the idle word, at offset 0.
  It goes to AH, giving sweep index 0, and to PG₁, giving branch index 0, both with weight δ. Source
  HR occurs only in sweep y with y ≤ n−3, and goes to sweep y+1 with weight 1. Source LB¹ occurs only
  in the finished word, at offsets (n−1, 0), and goes to sweep n−2 with weight 1. Source G_{k+1}R
  occurs only in branch k with k ≤ n−3, and goes to branch k+1 with weight 1. In the reverse
  direction, the target pairs AH, LH, HA, PG₁ and DG occur in block words only at the positions that
  undo these moves, and the reconstructed source is the block word just named. No move changes the
  mark site or the candidate, and every move maps a mark to a mark, so mark count and block are
  preserved. I also checked this by brute force (a Python transcription of the Lean
  `Adj`/`Move`/`clockPathWord`/`replacePair`) for n = 2, 3, 4 with two candidates. The legal one-mark
  words are exactly the clockPathWords, and these are pairwise distinct. Every move edge with an
  endpoint among them has both endpoints legal, one-mark and in one (j, q) block. Each block carries
  exactly the 2n − 1 edges idle→sweep₀ (δ), sweep_y→sweep_{y+1}, done→sweep_{n−2}, idle→branch₀ (δ) and
  branch_k→branch_{k+1}, each once. At n = 2, sweep 0 is the target of both the start edge and the
  finished edge, and the clock form ‖u₁−δif‖² + ‖u₁−jg‖² matches.
- **Chart orientation.** Every row field of clock-path-chart has src/tgt as above: row_done has src
  the done word and tgt the sweep with y+2 = n, and row_branch has src the idle word. The norms are
  those of the clock form with n−1 sweep entries and m branch entries. <1>4 therefore gives ⟨b, Cb⟩ as
  the sum over blocks of the clock forms: violationCount vanishes on legal words, and a row with
  neither endpoint in the support reads only zero components.
- **Zeros and orthogonality (check 2).** F₀(q) = {f : i⁰f ∈ ran j⁰} is 0 for q ≠ z by `hq`. For q = z
  it is span{f₀}, by `hz` and `hg₀`, scaling g₀. By clock-gap-spin.kernel and branch, the zeros at
  q ≠ z are only 0: f = 0, then (j⁰⊗1)g = 0 and injectivity give g = 0, and u = w = 0. At q = z the
  zeros are (f₀⊗a, δ i⁰f₀⊗a, δ g₀⊗a, δ f₀⊗a), a ∈ D = ⨅Y. With a = Z^{−1/2}v this is the chart image
  of `kernelVec` term by term, including the branch lift f₀⊗v ∈ F₀⊗Y_k. Since the chart maps are
  unitary and η_j⊗v is supported in block (j, z), ⟨η_j⊗v, x⟩ equals the hypothesis `hx` pairing of
  clock-gap-spin.gap with the zero tuple. This is exactly <2>14.
- **Kernel vectors.** I recomputed ⟨η_j⊗v, η_j⊗v'⟩ = Z^{−1}(1 + (n−1)δ² + δ²‖g₀‖² + mδ²)⟨v, v'⟩, with
  ‖g₀‖ = ‖j⁰g₀‖ = ‖i⁰f₀‖ = 1, so it equals ⟨v, v'⟩ for Z = 1 + (n+m)δ². Distinct j have disjoint
  supports.
- **Kernel claim.** ⟨x, Cx⟩ = ⟨b, Cb⟩ + ⟨d, Cd⟩ by selector-sectors.legal and self-adjointness. Zero
  energy forces d = 0 by selector-sectors.illegal, and forces every block form to vanish. Each block
  is then 0 (q ≠ z) or η_j⊗v_j (q = z). Conversely Σ η_j⊗v_j has zero energy, and Cx = 0 follows from
  the operator form (each R_e x = 0, and the violation diagonal is zero on the support).
- **Gap and m = 0 (check 3).** clock-gap-spin.gap with n' = n − 1 ≥ 1 sweeps has denominator
  8(1+σ)²(n'+m+1)² = 8(1+σ)²(n+m)², and its constant contains no dimension. For m = 0: `absent` makes
  the branch spaces zero, `row_absent` (tgt any branch word) kills idle→branch₀ and branch→branch, the
  clock form and `kernelVec` have no branch terms, Z = 1 + nδ², and the constant is
  δ²σ²/(8(1+σ)²n²). With selector-sectors.illegal (coefficient 1), the minimum Λ bounds
  re⟨x, Cx⟩ ≥ Λ(Σ_blocks ‖x_block‖² + ‖d‖²) = Λ‖x‖².
- **Small cases.** At n = 2 and m = 0 the block form is ‖u₁−δif‖² + ‖u₁−jg‖², with (n+m)² = 4. At n = 2
  and m = 1 it adds ‖w₁−δf‖², with (n+m)² = 9 = (n'+m+1)². Both are as claimed.
