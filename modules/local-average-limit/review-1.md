# Review 1 of local-average-limit

Reviewer: GPT-6.2 Sol (high). Prover: Claude Opus 5.5 (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **Minor**, interface `limit`. Write `(M.S.J i).toContinuousLinearMap` as the first operand of `∘L`. The existing stage embedding `J i` has type `H i →ₗᵢ[ℂ] 𝓗`, which Lean does not coerce to a continuous linear map at this composition. Keep the circle integral at period 1, where Mathlib's volume and normalised Haar measure agree.

## Checked

- Compared with R1 §3, Step 4 and its review at `213a115`. Normalising the coefficients by the sup norm gives the uniform bound \(K=4RC^2(2\pi R)^3\), with a single eventual set for every \(g\). The phase at site \(l\) is the character of index \(sk\) evaluated at \(l/N_i\). The third difference has weights \((-1,3,-3,1)\) at \(0,1,2,3\) and its limit is \(6\delta_{k,0} B\) on the domain by the accepted Ward calculation.
- For the constant character, testing against \(B\xi\) gives \(6\|B\xi\|^2\le K\|B\xi\|\|\xi\|\). The zero-vector case and the case \(K=0\) are covered. The extension from the dense domain preserves its bound. The two comparison errors from replacing lifts by stage adjoints go to zero separately. The Fourier characters have mean zero off index zero, both signs enumerate every character, and the uniform three-variable estimate makes each of the three approximation errors arbitrarily small. The cited density result matches the continuous functions and sup norm here.
- `limit` supplies the nontrivial filter in both the statement and the type. It is used in the fourth-difference input and when passing the norm bound to the limit. The stage identities and estimates use no uniqueness of limits.
