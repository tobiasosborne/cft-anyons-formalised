# Review 1 of ramond-mobius-representation
Reviewer: Claude Opus 5.6 (high), fresh context. Prover: Claude Opus 5.6 (high). 2026-12-23. Read at commit b43c2413.
Verdict: ACCEPT

No blocker, no major, no minor, 3 nits. `ramond-one-particle.function`, `ramond-vacuum-orbit.exists` and `mobius-cover-cocycle.exists` are
taken as given. The review of `ramond-vacuum-orbit` (branch `t3/ramond-orbit`) is an ACCEPT that itself rests on outputs of `fermion-virasoro`
that were not proved when it was written. This module inherits that.

## Findings
1. **nit**, steps <1>2 and <1>6 ff.: `\rho(t)` is the length of `g v(t)` in <1>2, and `\rho` is a rotation everywhere else. Another letter in
   <1>2 (and in the first paragraph of the prose) avoids the clash.
2. **nit**, step <1>7: the claim is continuity of `γ ↦ r(γ)y`, and <2>2 shows it for the inverses first. One could say at the start why: `r(γ)⁻¹`
   is `S_γ` without an inverse, so the continuity of the inversion in the group is not needed.
3. **nit**, for Lean, step <1>3: `IsRamondAction` has "almost every `t : ℝ`", while the elements of `TurnL2` are classes on `AddCircle 1`. The
   transfer needs that null sets of the circle pull back to null sets of the line, under `t ↦ t` and under `t ↦ f t`. <2>1 contains the argument.

## Checked
The statement was read alone first and compared with the database and with the Lean definitions (`IsRamondAction`, `IsRamondVector`, `mobiusCover`,
`rot`, `cayleyA`, `cayleyB`, `discAct`, `IsFockRep`, `IsEvenPart`). Every step was re-derived by hand. The numerical checks are my own code, with
`r(γ)` computed from the definition by Fourier transform and random elements of the cover with lifts outside the principal branch.

1. **Order.** The definition gives `y ↦ y'` with `k = S_γ k'`, so the function of the *image* is composed with the lift, and `r(γ)` is `S_{γ⁻¹}` on
   functions. `(S_{γ₁}S_{γ₂}k)(t)` contains `k(f₂(f₁(t)))`, and `f₂∘f₁` is the lift of `γ₂γ₁` for the product `(gg', f∘f')`. So `S` reverses the order
   and `r` is a homomorphism. Numerically `r(ab) − r(a)r(b)` is 7e-15 on modes below 8. The control `r(b)r(a)` is off by 1.1.
2. **Rotation.** `k₁(t) = k(t−x)`, the coefficient gets `exp(−2πinx)`, its conjugate `exp(+2πinx)`. Numerically 2e-14, with the opposite sign
   off by 2. With the factor √2, `δ_n` and `iδ_n` for `n ≥ 1` belong to `√2 cos 2πnt` and `√2 sin 2πnt`, as in <1>7.
3. **<1>11 and <1>12.** All five conditions of `fock-representation` hold for `(c₂∘r(γ), ω(γ))`: the map is real-linear, self-adjointness is inherited,
   the square uses the isometry, and the vacuum condition is literally (c) of the orbit, with `r(γ)(iy)` and not `i r(γ)y`. For cyclicity, `r(γ)` is
   onto, so the algebra is that of all `c₂(y)`. The projection onto the cyclic subspace commutes with self-adjoint generators, and irreducibility is
   applied to `(c₂,Ω₂)`, so there is no circle. `functor` asks for a complex-linear isometry `u` between the one-particle spaces only. With
   `u = 1` and the second representation `c₂∘r(γ)` the hypotheses are met. `r(γ)` is really not complex linear (commutator with `i` about 0.16 for a sample).
4. **Phase.** The factor of the first vector is conjugated, `conj exp(−λ/8) = exp(−conj λ/8)`, which gives (ii). With
   `λ(γγᵢ,0) = λ(γ,wᵢ) + λ(γᵢ,0)` and (e) of the cocycle, `conj λ(γ,w₁)` and `λ(γ,w₂)` cancel exactly. The divisor
   `⟨ω(γ₁),ω(γ₁γ₂)⟩` is an exponential, hence not zero, and `χ` stands in the linear argument. (iii) holds to 1e-15 on 300 random triples.
   Independently of `Φ` and `λ`, the modulus of the overlap of the two vacua, computed from the complex structures `r(γ)i r(γ)⁻¹` by the Gaussian
   determinant, agrees with (ii) to 2e-15. The points `γ⁻¹·0` in place of `γ·0` are off by 9e-3.
5. **1/16.** The rotation has `α = exp(iπx)`, `β = 0`, so `exp λ = conj α = exp(−iπx)`, in agreement with `λ = −iπx`, and `−λ/8 = 2πix/16`. The modulus check in 4 fixes
   the size 1/8 of the exponent without `Φ`. On a Fock space with 8 modes, with `Φ` from the exponential series of `L₋₁`, the operators `U(γ)` built from `ω(γ)` and
   products of fields satisfy the vacuum condition (8e-16 on modes 0, 1, 2), `U(a)U(b) = U(ab)` without a phase (4e-14 on modes 0, 1, 2) and
   `U(rot x) = exp(2πix(ΣS + 1/16))` on all occupied sets (2e-15). The full turn is `exp(+2πi/16)` (4e-15).
6. **Index set.** `basis` for the Hilbert basis `(δ_n)`, `n ∈ ℕ`, gives all finite `S ⊆ ℕ`, the mode 0 included, with the factor 1 for `n = 0`. The even ones are
   in the range of `j₂`, the odd ones orthogonal to it, so the `b_S` are complete in `K`. Examples: `S = ∅` has weight 1/16, `{0,1}` has 1 + 1/16, and
   `{0}` is excluded. The basis is chosen before `x`, as (c) needs.
7. **The vector iδ₀.** The vectors of functions are exactly those with real `y₀`, and with `ℝ iδ₀` they span `ℓ²(ℕ)` over the reals. The definition fixes `r(iδ₀) = iδ₀`
   explicitly, so uniqueness follows from real linearity. Without that clause it would fail. The output says "if and only if", and both directions are in <1>5.
8. **Topology.** It is induced by `(g, f(0))`. `g → g₀` gives `f' → f₀'` uniformly by the formula of <1>2, and `f(0) → f₀(0)` then gives `f → f₀` uniformly on `[0,1]`.
   The step from continuous functions to all vectors uses only that the maps are isometric. For `U`, `‖c₂(y)‖ = ‖y‖` and the continuity of `ω` suffice.

Also re-derived: `f' = |g v|⁻²` with the signs of the two determinants, `A(g) = CgC⁻¹`, `|α|² − |β|² = 1`, the parity argument of <1>15 (two signs cancel,
and `Pω(γ) = ω(γ)` because `ω(γ)` is in the range of `j₂`), and the passage to `K` in <1>16. The interface agrees with the text, and its inputs are the ones the proof cites.

## Addendum: output whole
Read at commit 23852220, only the output `whole`, step <1>19 and the input `fock-representation-rules.even_part`. Verdict: ACCEPT. No blocker, no major,
no minor, 3 nits.

Findings:

1. **nit**, <1>19, <2>QED: `P₀U(γ) = U(γ)P₀` stands only inside the proof of <1>15. Put it in the claim of <1>15, so that it can be cited.
2. **nit**, `prose.tex` has no paragraph on `whole`. One sentence is enough: `U`, `(a_S)` and `PU(γ) = U(γ)P` are there already. The letter `ρ(t)` of nit 1
   above is also still in its first paragraph.
3. **nit**, the remark after the proof says "(c)" and means (c) of `exists`. In `whole` the rotations are (d).

Checked:

- **The statement is true, and the type agrees with the text.** The type has the quantifiers of (a) to (d), the homomorphism into the unitaries of `F₂` and a basis over `Finset ℕ`
  chosen before `x`. In (b) `r` is any map with `IsRamondAction`, which by the output `action` is `r(γ)`. In (c) `P` is complex linear and bounded, as in the text.
- **The fixed even part.** In <1>9 to <1>17 the pair `(K, j₂)` is arbitrary. It enters through `Φ`, through "`ω(γ)` is in the range of `j₂`" (<1>10, used in <1>15), and
  through the parity claims of <1>15 and <1>17. `U` and `a_S` live on `F₂`. The statement of `whole` does not mention `(K, j₂)`, so choosing one by `even_part` is legitimate. That
  output is verified, has only the hypothesis `IsFockRep`, and gives `K` in the universe of `F₂`, which the orbit allows. There is no circle: <1>19 does not use `exists`.
- **(c) for every such P.** `P` moves through a product of `m` fields with the sign `(−1)^m` and fixes `Ω₂`. So it is determined on the products of fields applied to `Ω₂`, whose span
  is dense, and by boundedness everywhere. Hence `P = P₀`; self-adjointness and `P² = 1` follow and need not be assumed. Because `P` is unique, it does not matter which operator the
  existence statement supplies in <1>15.
- **Index set and energies.** `basis` gives all finite `S ⊆ ℕ`, and <1>17 proves the formula for both parities before the restriction. The factor `exp(iπx/8)` comes from `Ω₂` and is
  the same for all `S`, so the energies are `ΣS + 1/16` for odd sets too. The lowest weight 1/16 occurs twice, for `∅` and `{0}`, once in each parity.
- **Numerically**, the checks in 5 above were made on all of `F₂` (8 modes): the formula for the rotation on all 256 sets of both parities (2e-15), `U(a)U(b) = U(ab)` on all sets of the
  modes 0, 1, 2 (4e-14), and `U(γ)` commutes with the parity (exactly).
