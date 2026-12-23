# Review 1 of static-ring-local
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23. Read at 36aab4a1, source at ef53f4f.

Verdict: ACCEPT

## Findings

1. **minor**, statement of **terms** against its type. The type asks for the bound κ for all `i : ℕ`, the words say "at every
   site", and \dref{chain-bond-matrix} restricts a site to 0 ≤ i < R. The hypothesis of the type is stronger only for R = 1 and S
   nonempty, where i = 1 forces κ ≥ 2. The result is true in both versions, since ⟨1⟩3 uses only i = j mod R. Repair: write
   "for every i ∈ ℕ", as in finding 1 for `static-ring-code`.
2. **nit**, ⟨1⟩1. The bound ‖x‖ ≤ c from bounds of all blocks is `norm_le_of_blocks` in
   `lean/CftAnyons/Results/Fusion/SiteSpinLift.lean:96`. It is public, and its module is already an input.
3. **nit**, the common setting fixes N = nR ≥ 2, and **code** takes N ≥ 1. Say "here N ≥ 1 is enough", or introduce N per output
   as the interface does.
4. **nit**, type of **terms**. `h : 2 ≤ n * R` follows from `h3 : 3 ≤ n * R`. The type can use `(by omega)` in its place. It is
   harmless.

No blocker and no major.

## Checked

**Statements.**
- **terms**: the elements x_j are chosen before the puncture, so this is one element of the stage algebra with the right block
  at every puncture, as the words say. N ≥ 3 and m > 0 give 2m < Nm, the only place where they are used. The start is `i.val * m`
  modulo M, and for i = N - 1 the arc crosses the seam. The bound does not depend on the puncture. The hypotheses are consistent,
  and the size condition of `static-ring-code.bound` is rightly absent.
- **period** holds for m = 0 (M = 0, where the rotation of the sites and its powers are the identity), for n = 1 (the full turn,
  which need not be the identity) and for R = 1. It needs no Hermitian matrices and no unit copies.
- **nonneg** holds for every M. Self-adjointness is part of the conclusion and follows from the real form on a complex space.
- **code** holds for n = 1, R = 1, m = 0 and for any maps b. The operator W is constrained on a basis, so it is unique. For copies
  b it exists by `static-ring-code.words`, and in general because the word space has finite dimension.
- Against the source: "range at most 2m" and "period Rm" in A20.2 are **terms** and **period**. R ≥ 4, n ≥ 3 are not needed here.

**Steps.** I derived all of them again.
- ⟨1⟩2: `site-spin-lift.gate` with a = 1, 2 gives arcs of m and 2m sites with the start j·m. Its element serves all punctures.
  `stage-algebra.mono` wants the larger arc proper, 2m < M, and the inclusion of arcs with the same start.
- ⟨1⟩3: `static-ring-code.terms` applies with B = Y^m, the nested solution (standard by `nested-block-bend.standard`) and the
  half-braiding and solution of the puncture. The proofs of 1 + (N - 1) = N do not matter.
- ⟨1⟩4, ⟨1⟩5: Ω is unitary on both sides, so norm and self-adjointness pass from T_{j,p} to the block.
- ⟨1⟩6 to ⟨1⟩8: U^{m}Ω = ΩU_B gives U^{Rm}Ω = ΩU_B^R. Conjugation takes the start j to j + R, and the period of the arc
  operators brings it back below N although U_B^N is a twist. R divides N, so j mod R, and with it the term, is unchanged. ⟨1⟩8
  uses ΩΩ* = 1, that is, that Ω is onto.
- ⟨1⟩9, ⟨1⟩10: blocks off the diagonal vanish, finite sums are dense in the Hilbert sum over any index set.
- ⟨1⟩11 to ⟨1⟩14, the order of the indices: `chainInsert` puts x_{j/R} at the j with j mod R = 0. `staticCode` puts the pair (x_i, 0)
  on the block 0 of the group i, and `groupCode` reads x at the image of i in ℤ/n. `group-words.regroup` with s = m, a = R uses
  h(j div R, j mod R), the same order. Its last map is the identification n·R·m = n·(R·m), the one in `siteRegroup` for
  `Nat.mul_assoc n R m`. The register set of the code has one element, so the sum in `group-code.apply` has one term with
  amplitude 1. `NeutralRing` uses the same pairing `exactPairingUnit` as the type of **code**.
- The hypotheses of all other cited outputs are met. All citations are declared.

**Numerics.** In the graded model described in the review of `static-ring-code` the R-th power of the rotation of blocks commutes
with H up to 1e-15 relative, at punctures with and without a twist. The regrouping and the static code I checked by hand only.
