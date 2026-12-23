# Review 1 of one-particle-borchers

Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

## Findings

1. **minor**, steps 5, 6, 7, 2.2, 2.3: these steps reprove `standard-subspace-modular.invariant`, an output of a module that this
   one already uses. Declare that output as an input. Step 7 is then the output for K. Step 6 is the output for the symplectic
   complement, with `standard-subspace-modular.complement` at −s. Steps 5, 2.2 and 2.3 can go. The proof is correct as it stands,
   so this only saves Lean work. The author names the redundancy in the remark.
2. **nit**, conventions: the elements of Φ(V) are functions on Σ, while the input `strip` gives functions on ℂ with `DiffContOnCl` on the open
   strip and a bound on the closed one. The two agree on Σ, because the closure of the open strip is Σ. In Lean, use `DiffContOnCl` and the
   bound on `im ⁻¹' Set.Icc 0 (1 / 2)` throughout.

No blocker and no major.

## Checked

**Statement.** The TeX statement, the interface and the Lean statement in the worktree agree. The type in the interface is the Lean type
word for word. Against Longo, Theorem 2.2.1 (pp. 30–31): the source has Δ^{it}U(s)Δ^{−it} = U(e^{∓2πt}s) for ±P > 0, so the sign for a positive
generator is the one here. The relation JU(s)J = U(−s) of the source is not claimed, and the remark says so. The remark on the
printed proof is right: the function there has Δ^{i z̄} in the first slot, but its boundary value at t + i/2 is written with
Δ^{−1/2}Δ^{−it}, which belongs to Δ^{−i z̄}.

**Sign of the modular unitary.** By the definitions Ug_X(t) = X^{−it}, so D(t) = ((1 − X)/X)^{it}. With 2X = P + Q (Rieffel and Van Daele)
this is Δ^{it}. Numerical test with a random standard subspace of ℂ³: D(t)K ⊂ K to 1e-15, and D(−t − i/2)y lies in the symplectic
complement to 1e-15 for y in K. With the opposite sign of the exponent it misses by order 1. So the input `strip` has the right sign too.

**Sign of the exponent, on an explicit example.** H = L²(ℝ₊, p dp), K the closure of the Fourier transforms of real functions supported in
x > 0, D(t)f(p) = e^{−2πt}f(e^{−2πt}p), T(a) = multiplication by e^{iap}. By hand D(t)T(a)D(−t) = T(e^{−2πt}a). I computed F by quadrature at
seven points of Σ, on both boundary lines and inside. It is real and constant to the six digits printed. With e^{−2πt} in the place of
e^{2πt} in F the values on the real line differ (0.184, 0.237, 0.059).

**Weakened hypotheses.** The same example with T(a) = multiplication by 1/(1 − iap). It is a contraction for Im a ≥ 0, T(−a) = T(a)*, and
T(a)K ⊂ K for a ≥ 0, but it is neither unitary nor a group. The conclusion holds by hand, and F is again constant in the
numerical test. In the proof I looked for a hidden use of the group law or of unitarity of T and found none: T enters only through S,
the bound 1, T(−a) = T(a)* and T(a)K ⊂ K for a ≥ 0.

**Steps.** Re-derived all of them.
- Step 4 and 2.1: the two conjugations cancel, and r preserves Σ and its interior. The sign of the first term is right.
- Step 5: at Im z = 1/2 the bound is M e^{−λ/2}, and on the real line f = 0. Phragmén–Lindelöf applies since f is bounded.
- Steps 8 and 2.4 to 2.7: Im(e^{2πz}a) ≥ 0 on Σ, and > 0 inside for a > 0. Strong continuity and strong holomorphy of S with the bound 1 suffice,
  because the difference quotient is split so that S(w(z)) acts on fixed vectors or on vectors that tend to 0. No norm holomorphy is used.
  For a = 0 the point w = 0 is on the boundary, and the constant function is treated separately.
- Steps 10 and 11: reality on both lines. On the lower line it uses T(e^{2πt}a)K ⊂ K and steps 6 and 7. On the upper line e^{2πz}a = −b with b ≥ 0,
  S(−b) = T(b)*, h(−t + i/2) ∈ K and g(t + i/2) in the symplectic complement.
- Steps 12 and 13: exp(±iF) is bounded and has absolute value 1 on both lines. The hypotheses of both Mathlib truths hold.
- Steps 14 to 16, 2.8 and 2.9: both density arguments, the substitution, a = 0 (D(t) commutes with T(0)) and the adjoint for a < 0.

**Inputs.** The outputs of `standard-subspace-modular` used here are open. I took them as given. None looks false: `unitary`, `add`
and `complement` are the standard facts for ((1 − X)/X)^{it}, and `strip` is Δ^{1/2}K ⊂ K′ with the boundary values in the right order, as in the
numerical test.
