# Review 1 of spherical-trace

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface: the statements of `partial_left` and `partial_right` do not say that the remaining solutions are arbitrary (both in the first, the one for `W` in the second). The types, `lamport.tex` and Lean do. Add "for arbitrary solutions".
2. **nit**, interface: the Lean names `transpose_identities` and `traceForm_pos` do not exist on `main` yet. Each is the conjunction of two existing theorems, see the table. They must be added when the module reaches Lean.
3. **nit**, step <1>14: `\dref{standard-solution}` only names Mathlib's `ExactPairing.tensor` for the nested solution. The two displayed formulas are its definition with associators and unitors suppressed (`tensor_evaluation_eq`, `tensor_coevaluation_eq`). Say so.
4. **nit**, notation: the transpose is written `f^\vee` without a macro. The database has only `\dual`, with the same shape, for fusion rings. An orchestrator may add an entry for the transpose.
5. **nit**, steps <1>5 and <1>15: "For arbitrary pairings for X" and "For arbitrary pairing for X" should read "For an arbitrary pairing for X".

No blocker, major or minor.

## Interface, Lamport statement and Lean

| Output | Solutions that must be standard | Lean on `main` | Difference |
|---|---|---|---|
| `transpose` | `X`, `Y` | `transpose_comp_evaluation`, `dagger_evaluation_comp_transpose` | Lean has the first identity for arbitrary pairings. `lamport.tex` says this too, the interface does not. |
| `cyclic` | `X`, `Y` | `trace_comp_comm` | none |
| `positive` | none | `traceForm_self_nonneg`, `traceForm_self_eq_zero_iff` | none; `0 ≤ z` is the order of `ComplexOrder`, so it includes that `z` is real, as `lamport.tex` says |
| `partial_left` | none | `trace_tensor` | none |
| `partial_right` | `X`, not `W` | `trace_tensor_dual` | none |
| `nested` | `X`, `Y` | `isStandard_tensor` | none |
| `swap` | `X` | `isStandard_daggerSwap` | none |

Lean proves `partial_left`, `partial_right`, `nested`, `swap` and the first identity of `transpose` without linearity or positivity. This comparison is by reading and is not the Lean review.

## Checked

- Source. The outputs cover (T) and (P) of input (S) in `annulus-lattice.md`, with positivity, faithfulness and cyclicity of the trace, for given standard solutions. Existence is left to standard-duals-exist.
- I rederived every step with sources and targets.
- <1>2 to <1>4. Both transpose identities from the defining composite, then injectivity and surjectivity of the transpose. No standardness is used.
- <1>5 to <1>7. Positivity uses clause (ii) of the positive adjoint for `u : I → X' ⊗ Y`, faithfulness uses clause (i) and the triangle on `X`.
- <1>8, <1>9. The hypotheses on `d` and `s` are well typed. The adjoints of the identities for `g*` and `f*` are the ones used.
- <1>10. This is the one step with an idea. `M` is additive, and `M(M(f)) = f` uses standardness of both `X` and `Y`, once each. For `h = M(f) - f` one has `M(h) = -h`, so the trace form of `h` is minus that of `h*`, and both are nonnegative. The exchange of `X` and `Y` in <1>8 is done correctly. The argument is not circular: cyclicity is proved afterwards, in <1>12.
- <1>13 to <1>17. Both expansions of the nested trace. <1>15 uses standardness of the second factor only, so in <1>17 the solution for `W` is arbitrary and `X'` is standard by <1>13.
- Numerical check in finite-dimensional Hilbert spaces (`scratch/spherical-trace/check.py`), with random pairings on dimensions 2 and 3, standard or not in all four combinations. Every output and steps <1>2, <1>8, <1>9 and <1>15 hold where claimed. In this model the second identity of `transpose`, `cyclic` and `nested` fail as soon as one of the two solutions is not standard, and `partial_right` and `swap` fail when that of `X` is not. So the standardness hypotheses cannot be dropped.
- `prose.tex` gives the same argument.
