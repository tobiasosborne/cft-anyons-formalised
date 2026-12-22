# Review 1 of exponential-cells

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6 (orchestrator). Date: 2026-12-22.

Verdict: ACCEPT

## Findings

None.

## Checked

I compared the interface, prose and Lamport proof with the database and Lean
definitions, including `IsExponential` on `t3/ultralocal-merge1`. The output is
the finite orthogonal sum argument in the free-field proposal, §2.5. The type
uses the closed submodule of `H` as the factor space `E`, with its induced
inner product and completeness from closedness. For each fixed-point tuple
`f`, the tuple `x` of exponential vectors exists in that subtype by inclusion
in the span and then its closure. Its underlying vectors determine it
uniquely. The two premises on `x` and `f` therefore express the written rule.
The projection and unitary predicates give the stated identities for the
Hilbert adjoint.

- **<1>1 and <1>2.** Each `uᵢ fᵢ` is fixed by `Qᵢ`. Moving the left projection
  across the inner product gives `Qᵢ* Qⱼ = Qᵢ Qⱼ`, so the cross terms vanish.
  The diagonal terms reduce by `uᵢ* uᵢ = 1`. With conjugate linearity in the
  first slot, expanding the two sums and taking the exponential gives the
  factors in the same slot order as `inner_ptmul`.
- **<1>3.** For each replacement, the preimage of the closed span under the
  bounded linear insertion of that slot is a closed subspace containing every
  `e(f)` with `P f = f`. It contains their closed span in `E`. At the last
  slot this gives every product vector, whose span is dense by
  `dense_span_ptmul`.
- **<1>4 through QED.** The choice `fᵢ = P uᵢ* h` is fixed by `P` and gives
  `uᵢ fᵢ = Qᵢ h`, so the sum is `h`. Gram equality preserves the norms of
  finite linear combinations, which makes the linear extension well defined.
  Completeness of `H` gives the extension by continuity. Completeness of
  the tensor power makes its isometric image closed. That image contains the
  total family `e(h)`, so the isometry is onto.
- **Degenerate cases.** For `n = 0`, `ptmul` of the empty tuple is the scalar
  unit (in the universe lift of ℂ). The sum condition gives `K = {0}`, and
  `e(0)` is a unit vector spanning `H`. For `n = 1`, `Q₀ = 1` forces
  `P = 1` and hence `E = H`. Under the one-factor identification, the rule
  sends `e(f)` to `e(u₀ f)`. When `P = 0`, all the `Qᵢ` vanish and the
  sum condition again gives `K = {0}`. Each factor is the line spanned
  by `e(0)`.

The review was by hand against the source definitions. Lean elaboration,
compilation and downstream uses were outside this check.
