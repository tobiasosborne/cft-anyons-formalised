# Review 1 of moving-sector
Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, proof preamble. State lift independence explicitly. Two lifts differ by an integer, so period one of $R$ gives the same $a^s$, and period $2\pi$ of the projective rotation gives the same $I^s$. The induction already quantifies over each lift.

## Checked

- The five M3 statements in `Statements.lean` match the Lamport outputs. The covariant statement is pointwise in the input vector, which is equivalent to the operator identity. The two intertwining statements quantify over every pasted family satisfying the stated conditions. This is the conditional transport of the reference isometry used in L62/L68.
- Re-derived gate covariance and strong continuity from the ordered lists of two-slot gates. Filling commutes with the rotation tensor powers because the fixed net vacuum fills the new slots. The even label of zero is zero, so the anchor survives refinement and the induction for the vacuum identity holds.
- Traced both gate inductions through the exact existence, change, insertion, rotation and lift-uniqueness outputs. The two moving-vacuum intertwining citations supply only existence of the target pasted family. The rotation citation supplies the formula for the rotated pasted family before its separate vacuum clause. Checked the wraparound gap, inclusive displacement bound and nesting of the old and new middles.
- In the last step, $a^s\in A(I^s)$ by covariance of the net. Multiplying the covariance identity for $U'$ by the unitary on the right and composing with the reference intertwiner gives the required identity. This uses only the sector data, including when the source Hilbert space is zero.
