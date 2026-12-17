# Lean review of plane-waves

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. 2026-12-17.
Branch `t3/formalize-plane-waves-shift-wedge`, reviewed head `89fd851`.
Verdict: PASS

## Semantics

Definition `planeWave n j y` — Lean checked that it equals `n^(-1/2) * exp (2πi j y / n)` for real `j` and integer `y`. `n = 0` gives a junk value, and every output assumes `NeZero n`.

Definition `planeWaveVec n j` (new) — The vector of `EuclideanSpace ℂ (Fin n)` with coordinates `planeWave n j y`, `y = 0, …, n - 1`.

Definition `twistedShift n γ` — Lean checked that the entry in row `x` and column `y` is `0` unless `x = y + 1` in `Fin n`, and is then `γ` for `y = -1` and `1` otherwise. `-1 : Fin n` has value `n - 1` for every `n ≥ 1`, also for `n = 1`, where the matrix is `(γ)`. For `n = 3` it is `!![0, 0, γ; 1, 0, 0; 0, 1, 0]`. So site `y` goes to `y + 1` and only `n - 1 → 0` carries `γ`, as in the database.

`quasi_periodic` — `planeWave n j (y + n) = exp (2πi j) * planeWave n j y` and `planeWave n (j + n) y = planeWave n j y` for all real `j` and integers `y`. Agrees.

`onb` — The first clause gives an `OrthonormalBasis (Fin n)` whose `k`-th vector is `planeWaveVec n (j + k)`. The second gives one with vectors `planeWaveVec n (j + m i)` for every `m : Fin n → ℤ` with pairwise incongruent values modulo `n`. The labels may be negative or outside `0, …, n - 1` (instantiated at `n = 2`, `m = (-1, 4)`). Agrees.

`shift_eigen` — `twistedShift n (exp (-2πi j)) *ᵥ planeWaveVec n j = exp (-2πi j / n) • planeWaveVec n j`. Both exponents are negative. Agrees. `twistedShift_toEuclideanLin_planeWave` is the same equation in `EuclideanSpace`.

`laplacian_eigen` — `n² (2 - T - Tᴴ)` with `T = twistedShift n (exp (-2πi j))` has the eigenvector `planeWaveVec n j` with eigenvalue `4 n² sin² (π j / n)`. The numeral `2` multiplies the identity matrix. Agrees.

`shift_unitary_det` — `det (twistedShift n γ) = (-1)^(n - 1) * γ` for every complex `γ`, zero included, and `twistedShift n γ` lies in the unitary group if `‖γ‖ = 1`. As `n ≥ 1`, `n - 1` is the true difference. Lean gives `γ` at `n = 1` and `-γ` at `n = 2`. Agrees.

## Refactored

By ruling of the advisor, no public statement uses a file-local notation. `wave` and `waveVec` are gone, replaced by the database definition `CftAnyons.planeWaveVec` with the simp lemma `planeWaveVec_apply`. It replaces `planeWave_toLp_apply`. Phases are written `Complex.exp (-2 * π * I * j)`.

The proofs of `planeWave_step` and `shift_eigen` work with `Complex.exp` directly, which removed a `change`.

The docstring of `twistedShift` says that `-1 : Fin n` is the last site.

## Left as is, with the reason

The local notation `phase` for `x ↦ exp (x * I)` with real `x` remains in private lemmas and proofs, where conjugation and modulus need a real exponent.

`onb` states the existence of an `OrthonormalBasis` with given vectors. This contains orthonormality and spanning, and later modules get the basis by `obtain`.
