# Review 1 of coherent-mark-gap

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol.
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, interface `ground`: the type omits the claim that `n^{-1/2} ∑_j p^j δ_j` is a unit vector. Add the conjunct `‖∑ j : Fin n, p ^ (j : ℕ) • δ_j‖ = √n`, or drop "unit" from the statement. The source uses the normalised vector in (3).
2. **nit**, interface `gap`: `LinearMap.ker (W - 1)` does not elaborate for a continuous linear map `W`. Write `(W - 1).ker`. The rest then elaborates as meant.
3. **nit**, step ⟨1⟩8: unitarity of the shift is proved in `plane-waves.shift_unitary_det`. The definition only mentions it. Either declare that input or say that `\tsh{θ}` maps the orthonormal site basis to an orthonormal basis.

## Checked

- **Statement against L10 §2, after (2), and (3), at d907147.** With `T = \tsh{θ_z}` (forward shift, wrap coefficient `θ_z`) and `p_z = exp(-2πi t_z/n)`, `p_z^n θ_z = 1`. `ground` gives the vector of (3), and `(p_z T)d = d` gives the rotation by `p_z^{-1}`. `gap` applied to `p_z T` tensored with the spin identity gives the lowest value `b_n = 2(1 - Z^{-1})` and the gap `16/(Zn²)`.
- **⟨1⟩1, ⟨1⟩2.** `J - b = Z^{-1}(1 - W)^*(1 - W)` uses `W^*W = 1`. Re-derived. `n = 1` gives `W = 1` and equality.
- **⟨1⟩3 to ⟨1⟩5.** Re-derived the discrete Fourier decomposition without the spectral theorem, the orthogonality and `x_0 = Πx`. The zero space is included.
- **⟨1⟩6, ⟨1⟩7.** Re-derived the sine bound and the reduction to `q = min(r, n-r) ≤ n/2`. At `n = 2` the constant is attained, since `|1-(-1)|² = 4 = 16/n²`.
- **⟨1⟩9, ⟨1⟩10.** Re-derived `W^ℓ δ_j`. Each site wraps once in `n` steps. The fixed vector equations are `c_j = p c_{j-1}` and `c_0 = pθ c_{n-1}`, consistent because `p^nθ = 1`. `n = 1` is included.
- **Numerics.** Both outputs hold for `1 ≤ n ≤ 11` with random `p` and `Z ∈ [1,4]`, with slack above -1e-15.
- **Lean types.** Apart from findings 1 and 2 both types say the statement. In `gap` all scalars are real and `∀ x, … ↔ …` parses as intended.
