# Review 1 of unit-spin-lift

Reviewer: GPT-6.2 Sol (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.

Verdict: ACCEPT

## Findings

1. **minor**, interface notes. With the column-multiplication convention, the action on the code is by `t.transpose`. To realise a specified column matrix `A`, use coefficients `t = A.transpose`.
2. **minor**, <1>1, <1>2–<1>4 and <2>1. Cite the ambient additive, conjugate-linear and monoidal dagger laws where used. The regrouping in <1>3 is `tensor-power-iso`, which can be cited for its recursion.

## Checked

- Whiskered word orthogonality gives the insertion inner products in the trace form on the common source. The projection bounds the sum of squared extracted norms. Expanding each coefficient in an orthonormal basis reduces the estimate to the scalar transpose bound against the Euclidean operator norm of `t`.
- At length zero the unique word is the identity and the lift is scalar. Unitary rotation powers handle all integer starts, with identity rotation at `M = 0`. Additivity, scalar conjugation and swapping indices give the adjoint for arbitrary letter morphisms.
