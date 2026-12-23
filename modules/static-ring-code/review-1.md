# Review 1 of static-ring-code
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6. 2026-12-23. Read at 36aab4a1, source at ef53f4f.

Verdict: ACCEPT

## Findings

1. **minor**, statements of **terms**, **bound** and **nonneg** against their types. In `bound` and `nonneg` the type asks for
   the bound κ for all `i : ℕ`. The words say "at every site", and \dref{chain-bond-matrix} restricts a site to 0 ≤ i < R. The
   two readings differ only for R = 1 and S nonempty. There the spin matrix at i = 0 may be small, but i = 1 contributes the
   entry 2, so κ ≥ 2 and the size condition nR(2κR³² + |c|) ≤ R³⁶/2 fails. For R ≥ 2 the site i = 1 already gives κ ≥ 2, and the
   hopping matrix at i ≥ R has norm 1. Both versions are true, since the proof uses only i = j mod R. Repair: write "for every
   i ∈ ℕ" in the two statements. `static-spin-band.matrices` supplies exactly this, so the type can stay.
2. **nit**, type of **code**. `[IsStandard z.1 a']` is not used: the action on words needs only the unitary half-braiding and
   the standard solution of B (`unit-code-ring.arc`). It may be dropped. Every user has it.
3. **nit**, ⟨1⟩9. State that the family in `unit-code-sector.sector` is indexed by all letters, so that its projection
   1 - Σ_l b_l b_l† is 1 - e_i - v_i. The introduction of the proof says it, the step does not.

No blocker and no major.

## Checked

**Statements.**
- All constants: the site term contains -c on each of the N = nR blocks, so the shift of the chain Hamiltonian is Nc. Its sign
  enters only through |c|. R³⁶ + 2κR³² + |c| is the triangle inequality for four summands of norm at most R³⁶, κR³², κR³², |c|.
- **terms** has N independent of R and any i ∈ ℕ. It is true for R = 0 as well (the coupling and all weights vanish, x = -c).
  The word length 2 on N = 2 blocks is allowed (`l₂ = 0`), and the two bond terms at j = 0 and j = 1 are different operators.
- κ ≥ 0 follows from its hypothesis, X or S empty is harmless, and c may be negative.
- The hypotheses of **bound** and **nonneg** are consistent. For S nonempty they need R ≥ 2 and roughly N ≤ R⁴/(4κ). For n = 1,
  R = 2, κ = 2, c = 0 there is equality. For R = 1 with S empty they hold with κ = 0 and N|c| ≤ 1/2. They are not superfluous:
  with R = 1, n = 2, c = 0.3 the minimum on the complement of the words is 0.4 R³⁶.
- The words of the outputs agree with the types (finding 1 apart). The direction of the matrices agrees: the first index of
  `chainSite`, `chainBond` and `wordGate` is the input, and `chainAt` puts t(input, output) in the row of the output.
  `ZMod.finEquiv` is the identity on 0, …, N-1. **words** has W independent of P, Q and c, as the words say.
- Against the source: §2 has one global subtraction, here c on every block, which the upstream review allows in item 4. The
  source estimates the sum of all terms by O(R³⁴) for n ≤ R. Here this is the explicit condition on N, κ and c.

**Steps.** I derived all of them again.
- ⟨1⟩3: also for R = 1, where the site i = 0 has both types of entries.
- ⟨1⟩6: `finRotate M ^ (-j)` in `unit-code-ring.arc` puts the letter a of the arc at the position j + a, across the seam too.
- ⟨1⟩10, ⟨1⟩11: 1 - e_i splits into the unused part and the forbidden letters. The second is dropped as nonnegative. The kernels of
  the P_j over ℤ and over 0 ≤ j < N have the same intersection, by the period.
- ⟨1⟩12: invariance of the complement needs the self-adjoint H, hence Hermitian P and Q. **bound** does not.
- ⟨1⟩13: the quadratic form in `all-puncture-lower-bound.code` is ⟨φ, Lφ⟩ with t(u,w) = ⟨w, Lu⟩.
- ⟨1⟩15: the conjugate equations and the trace condition at h = 1 give |r| = |r'| = 1.
- The hypotheses of all ten cited outputs are met: unitary half-braiding, both standard solutions, unit copies, `1 + n = M`.

**Numerics.** I built the ring in graded vector spaces over ℤ/2, B with all letters, one unused even state and one odd state,
with random orthonormal b and random Hermitian P, Q. The punctures were the four pairs of a degree and a sign, so that the
rotation has a twist and Hom(z, 1) = 0 for degree one. Ten choices with (n,R) in (2,1), (3,1), (1,2), (2,2), (1,3), |X| ≤ 2,
|S| ≤ 1 and both signs of c at all four punctures, and two with (n,R) = (1,4) at the neutral one without the odd state: every
term is self-adjoint and within the bound of **terms**, the minimum on the complement is at least R³⁶/2 whenever the hypothesis
of **bound** holds, and HW = WL up to 1e-15 relative at the punctures of degree zero. In four more runs, |S| ≤ 2, with c the
lowest eigenvalue of the chain divided by N, the lowest eigenvalue of H in the sector of degree zero was zero up to rounding, as
**nonneg** says.
