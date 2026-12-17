# Lean review of spherical-trace

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/fusion-lean-results`. Reviewed commit: `3591af4`.

Verdict: PASS

## Semantics

- `transpose` gives the evaluation identity for the right adjoint mate and its corresponding identity for the adjoint of the evaluation. The conjunction takes standard pairings for both objects. The separate evaluation identity holds for arbitrary pairings. Agrees.
- `cyclic` equates the trace of `g ≫ f` on `Y` with that of `f ≫ g` on `X`, with both pairings standard. Agrees.
- `positive` applies to any pairing of `X`. Its trace form is the unit scalar of the trace of `f ≫ f†`. The complex order makes the diagonal value a nonnegative real, and it vanishes exactly for the zero morphism. Agrees.
- `partial_left` uses the tensor pairing of two arbitrary given pairings. It inserts the adjoint of the evaluation of `X` to the left of `Y`, applies the endomorphism with `X'` whiskered on the left, and contracts with the evaluation before tracing over `Y`. Agrees.
- `partial_right` uses the tensor pairing of `W` with `X'`, with the latter equipped with the adjoint pairing. It inserts the adjoint of the evaluation of `X` on the right of `W`, applies the endomorphism with `X` whiskered on the right, and contracts with the evaluation before tracing over `W`. Only the pairing of `X` must be standard. Agrees.
- `nested` compares the two traces for Mathlib's tensor pairing with dual `Y' ⊗ X'`. Both given pairings must be standard. Agrees.
- `swap` compares the two traces for the pairing of `X'` with `X` whose coevaluation and evaluation are the adjoints of the original evaluation and coevaluation. Only the original pairing must be standard. Agrees.

Compared with `main`, every moved named theorem retains its statement and attributes. The two new conjunctions expose facts previously available separately. The examples removed from `Tests.lean` are covered by the named results and the remaining positivity example. The four results on tensor and adjoint pairings retain their general dagger monoidal setting, which includes unitary fusion categories. Positivity and faithfulness stay in `Defs/UnitaryFusion/Trace.lean`, and the imports under `Defs/` respect the layer boundary.

## Refactored

Documented `transpose_sub`.

## Left as is, with the reason

`isStandard_tensor` supplies standardness by instance search for the specific nested pairing determined by its two input pairings. `daggerSwap` supplies a choice of pairing where explicitly requested.
