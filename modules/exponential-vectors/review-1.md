# Review 1 of exponential-vectors
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

No blocker, no major, no minor.

## Findings

1. **nit**, output `unitary`, Lean type. `X : Type*` under the existential is a universe parameter of the theorem, so formally each universe of `X` has its own `Γ`. Nothing is lost: `Γ` is determined by `Γ u (e f) = e (u f)` (step <1>5), so two instances
   agree. A consumer that needs `X` in two universes at once uses that uniqueness. `obtain ⟨Γ, h₁, h₂⟩` followed by `h₂` at `X = ℝ` elaborates without help. No repair needed.
2. **nit**, output `exists`, Lean type. `Type u` needs `universe u` in the Lean file. `H` lies in the universe of `K`, which the statement does not mention. It is what the construction gives (`HilbertTensorPow E n : Type u` for `E : Type u`), and
   `K = TurnL2 : Type` gives `H : Type`. No repair needed.
3. **nit**, step <1>4, for the Lean prover. The rational combinations can be skipped: `IsSeparable` passes to the image under the continuous `e` (`TopologicalSpace.IsSeparable.image`), to the span (`TopologicalSpace.IsSeparable.span`) and to the closure.

## The definition exponential-map

Text and Lean form say the same.

- `⟪f, g⟫_ℂ` in Mathlib is conjugate linear in the first entry and linear in the second, as `\ip` is. The order of the entries is the same on both sides of `inner_apply`.
- `Dense (Submodule.span ℂ (range e) : Set H)` is the density of the complex span in `H`.
- Neither form asks for completeness of `K` or `H`, and `continuous` and `separable` are stated and proved without it. `exists` provides `CompleteSpace H`. `unitary` assumes both, as its statement does.
- There are no junk values: the structure is a proposition about a given `e`. `H = 0` is excluded, since `‖e 0‖ = 1`. For `K = 0`, `H` is the line of `e 0`.
- The remark in the notes that `(H, e)` is unique up to a unitary for Hilbert spaces is right, by the argument of <1>6.

## Interface

The four types elaborate against the present library, with `IsExponential` as in `lean_form`. Each says what its `statement` says, and the statements in `lamport.tex` are those of the interface.
In `unitary` the group homomorphism `→*`, the rule on exponential vectors and the strong continuity are all present, and `u` is an arbitrary family, not a homomorphism, in both forms.
All cited definitions are declared as inputs. The Hilbert sum is Mathlib's `lp _ 2` and stays inside the proof.

## Checked

I re-derived every step.

- <1>1: `ip f^(n) g^(n) = (ip f g)^n` including `n = 0`, by `inner_ptmul` with a constant family. `Σ ‖f‖^(2n)/n!` is finite, and the inner product of the sequences is the exponential series with the argument `ip f g`, not its conjugate. A closed subspace of a complete space is complete, and the span
  stays dense in the subspace.
- <1>2, <1>3: the expansion, and the value 0 at `f = g`. Neither uses completeness.
- <1>4: the closure of the rational span is a complex subspace that contains `e(K)`.
- <1>6: well defined on the span because norms of differences are preserved. The hypotheses of `exists_linearIsometry_of_inner_eq` are met: dense span of the first family, equal inner products, complete target.
- <1>7, <1>8: `Γ(uw) = Γ(u)Γ(w)` in this order, so `Γ` is a homomorphism and not an antihomomorphism. The isometry `Γ(u)` has the two-sided inverse `Γ(u*)`, which is therefore its adjoint.
- <1>9: the set `D` is a closed subspace. The estimate uses only `‖Γ(u(x))‖ ≤ 1` and no property of `X`.
