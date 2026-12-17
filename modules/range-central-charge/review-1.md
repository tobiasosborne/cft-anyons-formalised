# Review 1 of range-central-charge

Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, interface `range_one` and `range_two`: `f` occurs in `hf1`, `hf2` before it is explained, and only in a comment, and `b` is not given. Put `κ`, `L`, `f`, `b` as `let`s after `c` and make the two limits antecedents of the conclusion. That form elaborates.

## Checked

- **Statement against R3 at 213a115.** Same phase, κ, θ, orientation of `b_r` and constants. Real `c` is replaced by complex `c`, self-adjointness of `h` is dropped, and the norm and range bounds are needed only for large N. The proof never uses that `b_r` is imaginary, so these are true generalisations. Completeness of `H_N` is not used. With N ≥ 1 the ring `ℤ/N` is nonempty, so a negative `C` makes the hypotheses contradictory and is harmless.
- **⟨1⟩1.** Re-derived the double sum, the reindexing `j = l + r`, oddness `b_{-r} = -b_r`, and the support of `b` from the definition of commutator range. The `2R` classes `±1, …, ±R` are distinct because `2R < N`. The cases `R = 0` and `m = 0` hold. `ω^{smr} - ω^{-smr} = 2is sin(rmθ)` holds for `s = ±1` only, as assumed.
- **⟨1⟩2.** The identity `f(2) = 2cosθ f(1)` needs no division.
- **⟨1⟩3.** Re-derived `P_N`, `Q_N`, the power series bounds with `(2k)! ≥ 2^k`, `κ²Nθ³ = 2π`, `P_N → -24πis`, `Q_N/N² → is/π`, the limit `(c/2)/(-24πis) = ic/(48πs)`, the bound `2C²` on `b_2`, `K = 2π + 16π²C²` and `|c| ≤ 96πC²`.
- **Numerics.** The Fourier formula holds on rings of 3, 5 and 7 qubits with random non-self-adjoint densities of range 1 and 2, both signs of `s` and `m ∈ {-2, 0, 1, 2, 3, 9}`. `P_N/(-24πi) - 1` scales as `N^{-2}`.
- **Lean types.** `fourier`, and `range_two` in the form of finding 1, elaborate against `CftAnyons.Defs.LatticeMode` with the intended coercions. `range_one` was not elaborated separately. It shares the hypotheses of `range_two`.
