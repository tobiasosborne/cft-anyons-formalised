# Review 1 of eventual-support-algebra

Reviewer GPT-6.2 Sol. Prover unspecified. 2026-12-21.

Verdict **ACCEPT WITH MINORS**.

## Findings

1. **Minor**, ⟨1⟩7–⟨1⟩8 and the corresponding prose. Cite the matrix-coefficient characterization of WOT for the closed commutation equations and the continuous coefficient tests. The adjoint test follows by swapping the two vectors and conjugating.
2. **Minor**, ⟨1⟩11–⟨1⟩12. Cite `complementary-circle-arc`, already reachable through `circle-net-haag-dual`, for disjointness and involutivity. Both facts have project proofs in `ProperArc.lean`.
3. **Nit**, ⟨1⟩5 and the corresponding prose. Write (z=s^{-2}\cdot(x_k^*x_k)) with real scalar multiplication to make the division by (s^2) unambiguous in the stage algebra.

## Proposed database entries

- The WOT coefficient characterization in `Mathlib/Analysis/InnerProductSpace/WeakOperatorTopology.lean:47,74` is the same proposed entry as in the `wot-compact-ball` review.

## Checked

- Compared all three types with L42 §3 and its independent review at `a19ec78`, and the audited `Local`, `Represents` and `eventualSupport` forms. Locality uses only the tower and carry-compatible homomorphisms. Two commutant reversals after the common-stage comparison give locality of the bicommutants. The argument includes arcs that wrap around the coordinate cut.
- Two interpolations leave room for both the representative and the fixed eventual support arc. One threshold works for all (l\ge k) once (k) is sufficiently large, by the uniform quantifiers of `eventually_carry_mem`. The binomial-series calculation gives the uniform bound: the scalar coefficient recurrence yields the square (1-t), the series at (z) converges absolutely, and the positive-square identity after applying `σ k` proves the operator norm bound.
- The representative and adjoint errors both tend to zero on every physical input vector. The common WOT cluster point lies in the bicommutant by the closed coefficient equations, and both limit equations hold at it. They give reduction by (P) and compression to (a). Applying `compression-closed.main` to (S(I)'\cup\{P\}) makes inner continuity applicable.
- Complementary reducing lifts give (YJ=Jb) and (J^*Y=bJ^*). These are enough to pass commutation with any (X\in M(I)) to its compression. Haag duality at the complementary arc supplies the upper inclusion, yielding both equalities in (5).
