# Review 1 of static-site-hamiltonian
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23. Read at 2d76f896, sources at cft-anyons ef53f4f.
Verdict: ACCEPT

The statement is true as typed, given its inputs, and not vacuous. The order of the choices is right, and the norm 2R^36 of the terms
is proved. No blocker, no major.

## Findings

1. **minor**, notes of the interface: two parts of A21.1 are left out without a word: the real-time estimate
   sup_{|t|≤T} ‖e^{itH}C - Ce^{itK}‖ ≤ ε, which is half of (1), and the covariance of C under the rotation by one group. No field of
   `static-vacuum-model` asks for them. Repair, one sentence in the notes: "Not claimed: the real-time estimate of A21 (1), which
   follows from the band by `band-heat.main` with the bound (|t|+2)ε, and the covariance of the code. The source has n ≥ 3 and ε < 1,
   here n ≥ 2 and any ε > 0."
2. **nit**, step <1>5: it says only that some e makes L nonnegative with kernel, but <1>14 uses the property of <1>1 for the same e.
   Nothing is wrong, since e is the lowest eigenvalue of H_R and so unique. Write "Let e be the number of <1>1 for R." In Lean,
   destructure <1>1 once.
3. **nit**, step <1>7: `static-ring-local.terms` wants l with 2m + l = M. Say l = M - 2m, possible since M = Nm ≥ 6m.

## Checked

**Statement.**
- Order: Y, n, d, K, ε, G, T, a, then τ and R₀, then R, m, b, then S. P, Q, κ and c_Y are chosen before R₀ and do not see R, m, b.
- a ≤ 0: no m > 0 satisfies the bound, since 1 + log(nR) > 0. The statement is empty there, as the remark says.
- a > 0: not empty. The number of letters is fixed before R, so for Y = 1⊕1 in Hilbert spaces copies exist as soon as 2^m is at least
  that number, and such m are allowed for all large R. If Hom(1,Y^m) is always too small, there are no copies b.
- d = 1: K = 0 is the only K, and the claim holds. n = 2: allowed by all inputs, and N = nR ≥ 6 because R₀ ≥ 3, so the arcs of 2m sites
  are proper. T = 1, ε > 1 and any sign of G are harmless.
- The seven properties are those that `StaticVacuumModel` (static, nonneg, exists_ground, terms, period) and `HasBands` ask of the
  Hamiltonian, with the same types. The bound on m is the one of `static-schedule`, whose a is fixed before R₀.
- The change from a central object to any Y with a standard solution is sound: no input asks more of Y.

**Dimension against heat, <1>3 and <1>15.** From 1 + log x ≤ x, n(Rm)+1 ≤ a₊n²R²+1 for all allowed m at once. The exponent
(a₊n²R²+1)log c_Y - ¾R^30/T does not contain m and tends to -∞. The dimension bound is for Hom(1,Y^M), exponent M+1, as used.

**The constant, <1>2, <1>5, <1>6.** κ bounds both matrices for all R ≥ 1 at the fixed P, Q. `ground` gives |e| ≤ N·2κR^32, so
|c| ≤ 2κR^32. Then R^36 + 2κR^32 + |c| ≤ R^36 + 4κR^32 ≤ 2R^36 from 4κ ≤ R^4, and N(2κR^32+|c|) ≤ 4nκR^33 ≤ ½R^36 from 8nκ ≤ R^3. These are
the hypotheses of `static-ring-local.terms`, `static-ring-code.bound` and `.nonneg` as typed. Nc = e exactly.

**The hypotheses of static-spin-band.main for F = neutral ring, <1>11 to <1>14.** H_1W = WL is `words` with Nc = e. The regrouping Ω is
unitary, so S_1W' = W'L, and y ⊥ ran W' gives Ω^*y ⊥ ran W. The bound there is ½R^36 ≥ ¾R^30, since R^6 ≥ 3/2. S_1 ≥ 0 is the block of a
nonnegative family. The stage projection is the block at `Puncture.unit`, whose solution is the one of `static-ring-local.code`, so
W'ιI = C as typed. The kernel vector of L gives ω with S_1ω = 0.

**Heat.** ½ε from static-spin-band and ½ε from the dimension term, for t ≥ 1/T.

**Computed.**
- The ring Hamiltonian from the Lean definitions for the trivial category, B = C^5 with 4 letters and one unused state, n = 2, R = 3
  (15625 words). The coupling was 0.05 instead of R^{-16}, which this algebra does not see. In units of R^32: H is Hermitian and
  leaves code and complement invariant. With c = e/N the lowest energy on the code is 0. The complement starts at 81.0
  (bound: 57.0). The terms have norm 81.0 (bound: 85.0, and 162 for 2R^36). H commutes with the rotation by R blocks and
  not with that by one block.
- The threshold of <1>3 for five sets of numbers, up to n = 2^40 and κ = 10^30, one with a < 0: all three conditions hold at R₀ and at the
  next 2000 values of R, with the largest allowed m.

Not checked: the proofs of `static-ring-code` and `static-ring-local`, which are open and have their own reviews. I read them and compared
their statements with the use made of them here. Through `static-spin-band` the result rests on `link-interaction` and `static-chain`,
which have no Lamport proof here yet.
