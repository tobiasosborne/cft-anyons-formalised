# Review 1 of hardcore-ring-bound

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, definition `hardcore-move`, Lean field: `finRotate a ∉ A` does not type. `finRotate` takes the size first, so write `finRotate n a ∉ A`. With that the target has `k` elements for every `n`, including `n = 1`, where there are no moves.
2. **nit**, step ⟨1⟩3: "a term vanishes if `a^+ ∈ A`" uses `a^+ ≠ a`, since the hop formula with equal sites gives the occupation number. It holds because `n > k ≥ 2`. Say so, Lean will ask for it.

## Checked

- **Statement against L10 §2 (2) at d907147.** The source names the exact minimum and then the bound `4k(k²-1)/(3n²)`. Only the bound is claimed, for complex amplitudes and `n ≥ 2` instead of `n ≥ 4`. This is what (1) and (2) need. The exact minimum is dropped, as the notes declare.
- **Seam sign.** With `J = A`, `j = n-1`, `k = 0` in `fock-dgamma.hop`, the sites strictly between are the other `k-1` occupied ones, since `0 ∉ A`. The wedge sign `(-1)^{k-1}` times `γ = (-1)^{k-1}` is 1. For the adjoint on `B` with `0 ∈ B`, `n-1 ∉ B`, the count is again `k-1`. Off the seam the interval is empty.
- **Conventions of the inputs.** `twisted-shift` puts `γ` on `n-1 → 0`, as used. `laplacian_eigen` needs `γ = exp(-2πi j)`. The choice `α = 0` for odd `k` and `α = 1/2` for even `k` gives `γ = 1` and `-1`. `plane-waves.onb` with initial label `-⌊n/2⌋ + α` gives the labels of ⟨1⟩6, and `|j_r| ≤ n/2` holds in all four parity cases, with equality at `n` even, `α = 0` and at `n` odd, `α = 1/2`.
- **Form identity ⟨1⟩5.** Re-derived, with the conjugate linear first slot.
- **⟨1⟩8, ⟨1⟩9.** Re-derived `d_i - d_{i+1} = 2(1 - cos h)s_i`, the telescoped sum `n s_m - m`, the sum of squared differences `k²(k²-1)/12` and the final constant `16/n² · k(k²-1)/12`.
- **Degenerate cases.** `k = 0`, `k > n`, `k = n` and `k = 1`. At `n = 2` the two moves between `{0}` and `{1}` count twice, so the form is `2|ψ_1 - ψ_0|²` for `k = 1`. For `k = 2` it is 4 against the bound 2.
- **Numerics.** For `2 ≤ n ≤ 9` and all `k` the bound holds and the minimum of the form equals the sum of the `k` smallest one-body energies with seam `(-1)^{k-1}`, to 1e-14. For `n ≤ 6` the matrix of `dΓ_k(D)`, computed from minors, equals the hard-core form.
- **Lean type.** `bound` elaborates and says the statement. All casts are to `ℝ` before the subtraction in `k ^ 2 - 1`, so `k = 0` is harmless.
