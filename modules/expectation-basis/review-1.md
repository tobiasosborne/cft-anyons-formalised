# Review 1 of expectation-basis

Reviewer GPT-6.2 Sol (high). Prover Claude Opus 5.6 (xhigh). Date 2026-12-22.

**Verdict** ACCEPT

## Findings

1. **nit**, remark after the QED. The repetitions are used in ⟨1⟩15.1 to prove reconstruction. The normalization in ⟨1⟩13 follows from `mh = t` and cancellation by `h`, whose injectivity follows from `E(t) = D` and Schwarz. Credit the repetitions to reconstruction and refer to a *maximal* orthogonal family when describing the design's method.

## Checked

- **Interface.** The five outputs match their Lean types and the definitions of expectation, basis and normality. The module supplies the operator-algebraic steps in route D, §3.3, of `modules/bridge-rigid/design.md`. Its existence argument is established within the module. The L94 source is context for the application.
- **⟨1⟩1–⟨1⟩8.** Positivity of `E((x − E(x))*(x − E(x)))` gives Schwarz, and monotonicity gives contractivity. The index bound gives the pointwise estimate and faithfulness. The product of countably many copies of separable metric `H` is second countable, so the image of the unit ball has a countable dense subset. First countability gives a sequence approximating each product coordinate, and the common norm bound extends convergence to every vector. The repeats can be placed at the indices of a pairing bijection, so for each fixed `i` their indices are unbounded. Both `u` and its partial sums belong to `M`, since the terms do and the bicommutant is norm closed. Right multiplication by each `s_n` picks one term, and norm contractivity passes the vanishing pairings from the partial sums to `u`, including `E(u) = 0` by adjoint preservation at `z = 1`.
- **⟨1⟩9–⟨1⟩13.** The series for `S` is norm absolutely convergent in `N`. The kernel of `S` reduces every `a ∈ N′`, since both `a` and `a*` preserve it, so its orthogonal projection `g` belongs to `N`. `D = S + g` is injective by projecting `Dξ = 0` onto the kernel first. Also `gs_n = 0`, so the eigenvalue `4⁻ⁿ` on the range of `s_n` is unchanged. This works with a nonzero range complement. Bimodularity and linearity give `E(t) = D`, and Schwarz gives `D*D ≤ E(t*t)`. The real functional calculus gives the positive square root `h` in `N` by commutation with `N′`. Its kernel is zero by that inequality, and its self-adjointness gives dense range. The index bound dominates `‖tξ‖` by `c⁻¹ᐟ²‖hξ‖`, hence `hξ ↦ tξ` extends uniquely with that norm bound. Commuting the extension with `M′` on `hH` proves `m ∈ M`. Then `h(E(m*m) − 1)h = 0` by bimodularity. Injectivity cancels the left `h`, and dense range cancels the right one.
- **⟨1⟩14–⟨1⟩16.** For the reconstruction residual `z`, normalization and bimodularity give `E(m*z) = 0`, then `E(t*z) = 0`. Multiplying on the left by `s_n*` and dividing by `2⁻ⁿ` gives `‖E(y_n*z)‖ ≤ 2⁻ⁿ ‖E(z)‖`. Using arbitrarily late occurrences of the same `d_i` kills `E(d_i*z)`. The series for `u` then gives `DE(z) = 0`, hence `E(z) = 0`. After taking adjoints the remaining pairings are `E(z*x_i) = 0`, so only fixed left multiplication needs to preserve strong convergence. The products `z*x_{i(l)}` and their limit `λz*z`, with `λ = (1 + ‖z‖)⁻¹`, all lie in the radius-`‖z‖` ball of `M`. The declared bounded-ball continuity of `E` applies directly and gives `E(z*z) = 0`. The bound gives `z = 0`.
- **⟨1⟩17–⟨1⟩25.** With a basis, Schwarz and `x*mm*x ≤ ‖m‖²x*x` give faithfulness. `F(x) = E(fx)` for `f = F(m)m*` follows from reconstruction and both maps' bimodularity. Testing `q = fb − bf` against `q*` gives `q = 0`; irreducibility and unitality give `f = 1`. Multiplicativity uses `mγ(b) = bm`, and the sandwich `a ↦ m*am` is strongly continuous and maps the radius-`r` ball into the radius-`‖m‖²r` ball. Reconstructing `1` gives `mw = 1`, which yields the isometry and the intertwiner identity by bimodularity. Reconstructing both bases gives `mv = m₂` and `m₂v* = m`, and applying `E` to the corresponding products gives `v*v = vv* = 1`. These steps use the basis and the stated expectation properties, with bounded-ball normality used only for `hom` here. All arguments of `E` and `F` belong to `M`, including the two limit arguments in `exists`.
- **Degenerate cases.** On `H = 0` the identity is the zero operator, the isometry equations hold, and `m = 0` gives all the conclusions. When `N = M`, the expectation is the identity on `M`; the construction has `u = 0`, `t = h = D ≥ 0` and `m = 1` whenever the isometries exist. In positive finite dimension every isometry is surjective, so the two orthogonal isometries already required by `exists` are impossible. If a basis is given in finite dimension, the bijection `b ↦ mb` from `N` to `M` forces equality by dimension. For scalar `M` on a nonzero space, `N = M` and the `exists` premise on the isometries is impossible, though scalar unitaries are bases for the identity expectation.

## Non-tracial matrix example

Take `K = ℓ²(ℕ)`, `p = 1/3`, `q = 2/3` and `E(X) = (pX₁₁ + qX₂₂) ⊗ I₂`. This is a normal expectation by strong continuity of the block compressions. For `X ≥ 0`, write `J₁,J₂` for the two coordinate inclusions. Weighted Cauchy–Schwarz gives

$$
\|X^{1/2}(J_1\xi_1+J_2\xi_2)\|^2
\le (p^{-1}+q^{-1})\bigl(p\langle\xi_1,X_{11}\xi_1\rangle+q\langle\xi_2,X_{22}\xi_2\rangle\bigr)
\le (pq)^{-1}\langle\xi,E(X)\xi\rangle.
$$

Use the isometries `s_n = R_n ⊗ I₂` with `R_n e_k = e_{(2k+1)2ⁿ}`. Their ranges span the complement of `e₀`, so `D_K` on `K` multiplies each range by `4⁻ⁿ` and fixes `e₀`. For `φ(B) = pB₁₁ + qB₂₂`, an orthonormal basis for `φ(B*C)` is `f₀ = I₂`, `f₁ = e₁₂/√q`, `f₂ = e₂₁/√p`, `f₃ = diag(√(q/p), −√(p/q))`. Include the three contractions `I_K ⊗ f_j/‖f_j‖` for `j > 0` in the dense sequence. Each is centered, so each occurs among the `y_n` at unbounded indices.

Write `y_n = ∑_{j=1}³ B_{jn} ⊗ f_j` and let `U_j = ∑_n 2⁻ⁿ B_{jn} R_n*`. The actual `t` in the proof has coefficient column `A = (D_K,U₁,U₂,U₃)ᵀ : K → K⁴`. Orthonormality gives `E(t*t) = A*A ⊗ I₂`. The first component makes `A` injective. For a vector `η ∈ ker A*`, applying `R_n*` to `A*η = 0` gives

$$
0 = 4^{-n}R_n^*\eta_0 + 2^{-n}\sum_{j=1}^3 B_{jn}^*\eta_j.
$$

At the repeated indices for `I_K ⊗ f_j/‖f_j‖`, this gives `‖η_j‖ ≤ 2⁻ⁿ ‖f_j‖ ‖η₀‖`. Thus all three centered components vanish, and `D_Kη₀ = 0` kills the remaining one. Consequently the polar part `W : K → K⁴` of `A` is unitary. If `W_j` are its four components, the formula `m = ∑_j W_j ⊗ f_j` gives exactly `mh = t`. Directly, the coefficient of `E(m*m)` in `B(K)` is `W*W = I_K`. For `x` with coefficient column `B`, the coefficient of `E(m*x)` is `W*B`, so the coefficient column of `mE(m*x)` is `WW*B = B`. The relative commutant contains `I_K ⊗ M₂`, so the irreducibility hypothesis in `unique` fails here. Changing the weights produces a different expectation.
