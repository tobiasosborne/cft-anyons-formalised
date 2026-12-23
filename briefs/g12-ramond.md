# G12, part 2: a sector of spin 1/16 of the even part of one real free fermion

*sectors*, 2026-12-23. **Paper proof, not reviewed, nothing of it is in Lean.** The statements elaborate with `sorry` (`scratch/sectors/G12/Statements.lean`, on top of
the definitions of *law* for G11). Numerical checks are marked [N].

## 1. Answers

- **The zero mode does not fail.** The construction gives an irreducible sector, not a doubled one (§4).
- **1/16 is not put in.** It is half of `‖L₋₁Ω‖² = 1/8`, and the representation of the cover of the Möbius group with exactly this full turn is built (§6, §7). By *law*'s uniqueness it is the only one.
- **Your alternative for the zero mode is the construction.** The second zero mode `η` makes the one-particle space at energy 0 a complex line, so the library's Fock space of `ℓ²(ℕ)` can be used as it
  is, with energies `n ≥ 0`. The cut to an irreducible part is the even part, which the library also has. My first idea (two fermions rotated into each other) is needed only as a device for §3.
- **The sign flip localised in an arc does not work.** A flip with a jump is not implemented: across the jump the kernel of the commutator with the complex structure is `~ 1/(x − y)`, which is not
  Hilbert–Schmidt. With one real function there is no smooth way from `+1` to `−1`. So this sector is not an automorphism of that kind, and no such claim is made.
- No Lie algebra is integrated and no type I factor is used. Everything else is second quantisation that is verified already.

## 2. Setting

`F, c, Ω` is the Fock representation of `ℓ²(ℕ)` with one-particle energies `n + 1/2`, `H` its even part and `A` the net. A vector `x` is a real function `F` on the line with `F(t+1) = −F(t)`.

`F₂, c₂, Ω₂` is **the same kind of Fock representation of `ℓ²(ℕ)`, read with the energies `n`**. A real function `G` with `G(t+1) = G(t)` has the vector `y` with `y₀ = Ĝ(0)` and `y_n = √2 conj Ĝ(n)`,
`n ≥ 1` (`IsRamondVector`). The vectors of functions are `T = {y : Im y₀ = 0}`. The vector `η = i δ₀` is orthogonal to `T` for the real part of the inner product, and belongs to no function. `K` is the even part of `F₂`.

*Cut at a.* For a real `a` let `B_a x = y` if `G = F` on `(a, a+1)` (`IsRamondCut`). `B_a` is a real-linear isometry of `ℓ²(ℕ)` onto `T`. Let `I` be an arc, and let the points of the turns `a, a'` be outside
`I`. Then `B_a = ±B_a'` on `M(I)`, because `(a, a+1)` contains exactly one lift of `I`. Products of two fields do not see the sign.

**The sector on generators:** `c(x)c(x') ↦ c₂(B_a x) c₂(B_a x')` for `x, x' ∈ M(I)` and any `a` outside `I`.

## 3. Local normality and localisation: one unitary for every arc

**Claim.** For `I` and `a` as above there is a real-linear isometry `S` of `ℓ²(ℕ)` onto itself with `S = B_a` on `M(I)` and a Hilbert–Schmidt antilinear part (`Σ‖S e_i + i S(i e_i)‖² < ∞`).

1. *Rotation.* Let `s` be a smooth real function with `s(t+1) = −s(t)`, `|s| ≤ 1`, `s = 1` on the lift of `I` in `(a, a+1)` and `s = 0` near `a`; and `κ ≥ 0` smooth of period one with `κ² + s² = 1`. On pairs
   (periodic `G`, antiperiodic `F`) let `Q(G, F) = (κG − sF, sG + κF)`, and `Q = 1` on `η`. This is orthogonal and onto. Its antilinear part is Hilbert–Schmidt: the entries that mix positive and negative
   modes are Fourier coefficients of `κ` and `s`, and the sum of their squares is at most a constant times `Σ (|m|+1)|û(m)|²` over `u = κ, s`, `m ∈ ½ℤ`. For `x ∈ M(I)`: `Q(B_a x, 0) = (0, x)`.
2. *Absorption.* `hilbert-schmidt-absorption.absorption` turns real-orthonormal pairs `g_n, g'_n` with `Σ‖i g_n − g'_n‖² < ∞` into an orthogonal Hilbert–Schmidt map `E : ℓ² → ℓ² ⊕ ℓ²` with `E x = (x, 0)` for
   every `x` orthogonal to the pairs.
   (a) For the antiperiodic side take the pairs of `split-rotation.pairs` in disjoint arcs in the complement of `I`: `E_N` with `E_N x = (0, x)` on `M(I)`, after exchanging the summands.
   (b) For the periodic side take the images `B g_n, B g'_n` of such pairs in disjoint arcs `K_n` inside one arc `L` whose closure is in the complement of `I` and does not contain the point of `a`. Here `B = B_a`. That they are almost complex pairs follows from step 1
   for `L` in place of `I`: with that `Q`, `Q(i B g_n, 0) − i Q(B g_n, 0)` is square summable, `i Q(B g_n, 0) = (0, i g_n)`, and `(0, g'_n) = Q(B g'_n, 0)`. So `Σ‖i B g_n − B g'_n‖² < ∞` (the sum over a real-orthonormal family is at most twice the sum over a Hilbert basis). This gives
   `E_R` with `E_R y = (y, 0)` on `B_a M(I)`.
3. `S = E_R⁻¹ Q⁻¹ E_N`. On `M(I)`: `x ↦ (0, x) ↦ (B_a x, 0) ↦ B_a x`. The antilinear parts compose (`hilbert-schmidt-absorption.comp`, `.symm`). ∎

By `shale-stinespring.exists` there is a unitary `U : F → F₂` with `U c(x) = c₂(Sx) U`. It is even or odd (`implementer-continuity.even_or_odd`). If it is odd, replace it by `U c(g)` with a unit vector `g ∈ M(I')`: this
changes the sign of `c(x)`, `x ∈ M(I)`, and not of products of two. So there is a unitary `W_I : K → H` with
`W_I · [c₂(B_a x)c₂(B_a x')] · W_I* = [c(x)c(x')]` for `x, x' ∈ M(I)`.

**Definition.** `π_I(a) = W_I* a W_I` for `a ∈ A(I)`. Then `localisable` and normality hold by construction. *Compatible:* for `I ⊆ J`, `π_I = π_J` on `A(I)` says that `W_J W_I*` commutes with `A(I)`. It commutes with
the generators.

## 4. Irreducibility

Let `T₀ ∈ B(K)` commute with all `c₂(y)c₂(y')`, `y, y' ∈ B_a M(I)`, `I` any arc, `a` outside `I`.

1. It commutes with `c₂(y)c₂(y')` for all `y, y' ∈ T`. Cover the circle by three arcs, any two of which meet. For `y, y'` with support in `I₁` and `I₂` write
   `c₂(y)c₂(y') = c₂(y)c₂(e)·c₂(e)c₂(y')` with a unit vector `e` with support in `I₁ ∩ I₂`. The functions with support in one of the three arcs span `T`, the constants included.
2. Extend `T₀` to `S₀` on `F₂` by `c₂(e) T₀ c₂(e)` on the odd part, `e ∈ T` a unit vector. By 1 `S₀` commutes with `c₂(y)` for all `y ∈ T`, and with the parity `P`.
3. `D = S₀ c₂(η) − c₂(η) S₀` anticommutes with `c₂(y)`, `y ∈ T`, and with `c₂(η)`. So `PD` commutes with all fields and `D = zP` (`fock-representation-rules.irreducible`). `D` is odd and `P` is even, so `D = 0`.
4. `S₀` commutes with all fields, so it is a scalar. ∎

On all of `F₂` the commutant is larger: `P c₂(η)` commutes with the fields of `T` and exchanges the even and the odd part. Hence the odd part of `F₂` gives the same sector once more, not a new one.

## 5. The logarithm on the cover

For `g = (A, f)` in *law*'s cover let `α = ½(a+d + i(b−c))`, `β = ½(d−a + i(b+c))`, so `g` acts by `z ↦ (αz+β)/(β̄z+ᾱ)` on `z = e^{2πit}`. Define for `|w| < 1`

`λ(g,w) = log|α| − i(π f(0) + Arg(1 + β̄/ᾱ)) + Log(1 + β̄w/ᾱ)`.

It is continuous, `exp λ(g,w) = β̄w + ᾱ`, `λ(gh,w) = λ(g,hw) + λ(h,w)`, `λ(rot x, w) = −iπx`, and
`Log(1 − conj(gw)·gz) = Log(1 − w̄z) − conj λ(g,w) − λ(g,z)`. [N] all four, 4000 random pairs.

*Proof.* For `w = e^{2πit}`, `Im λ(g,w) = π(t − f(t))`: both sides are continuous in `t`, have the same exponential up to the modulus, and agree at `t = 0`. For the cocycle, both sides are continuous on the closed disc with the
same exponential, so they differ by a constant in `2πiℤ`. At `w = 1` both imaginary parts are `−π f_g(f_h(0))`. The last identity: the same argument on the connected set of pairs `(w, z)`, with equality at `w = z`, where all
imaginary parts vanish. ∎ (*law*'s lemma on φ: `φ(g) = −Im λ(g, 0)`.)

## 6. The orbit of the vacuum, and where 1/16 comes from

Modes: `ψ_n = a(δ_n)`, `ψ_{−n} = a*(δ_n)` for `n ≥ 1`, `ψ₀ = c₂(δ₀)/√2`, so `ψ_kψ_l + ψ_lψ_k = δ_{k+l,0}`. For a function `G` let `𝔠(G) = √2 Σ_k Ĝ(k)ψ_k`. This is `c₂(y)` if `G` is real with vector `y`. With
`z = e^{2πit}`, `𝔠(zⁿ) = √2 ψ_n`. The vacuum is killed by `𝔠(zⁿ)`, `n ≥ 1`, and by `𝔠(1) + i c₂(η)`.

`L₋₁ = Σ_{m≥1} (m − ½) ψ_{−m}ψ_{m−1}`, a finite sum on every vector used, and `L₁` its adjoint. These are the operators of *arcs* (G13) for integer modes, and I take them from there.
`[L₋₁, ψ_k] = −(k − ½)ψ_{k−1}` and `[L₁, ψ_k] = −(k + ½)ψ_{k+1}`.

1. **The number.** `L₋₁Ω₂ = ½ψ₋₁ψ₀Ω₂`, and `‖L₋₁Ω₂‖² = ¼⟨Ω₂, ψ₀ψ₁ψ₋₁ψ₀Ω₂⟩ = ¼ψ₀² = 1/8`. The commutator `[L₁, L₋₁]` acts on `ψ_k` as `−2k`, so on a product of modes of total energy `n` applied to `Ω₂` it is `2n + 1/8`. That is
   `[L₁, L₋₁] = 2L₀` with `L₀ = (energy) + 1/16`. The factor ½ in front of `ψ₋₁ψ₀` is the weight ½ of the field, and `ψ₀² = ½` is the zero mode. No other constant satisfies the relation.
2. Hence `‖L₋₁ⁿΩ₂‖² = n!·(1/8)(1/8+1)…(1/8+n−1)`. [N] So `Φ_w = Σ_n wⁿ L₋₁ⁿΩ₂/n!` converges for `|w| < 1` and `⟨Φ_w, Φ_z⟩ = Σ_n (1/8)_n (w̄z)ⁿ/n! = (1 − w̄z)^{−1/8}`. [N]
3. *What kills `Φ_w`.* `Σ_{k≤N} (ad L₋₁)^k(ψ_n)/k! · L₋₁^{N−k}/(N−k)! = L₋₁^N ψ_n/N!`. Sum over `N` with `w^N`: for `n ≥ 1`, `𝔠(E_n)Φ_w = 0` with
   `E_n = Σ_k (−w)^k binom(n−½, k) z^{n−k} = (1 − w/z)^{−1/2}(z − w)ⁿ`, and `(𝔠(E₀) + i c₂(η))Φ_w = 0`, because `L₋₁` commutes with `c₂(η)`.
   The set of all `G` with `𝔠(G)Φ_w = 0` is closed in `L²`. So it contains `(1 − w/z)^{−1/2}(z − w) q(z)` for every `q` that is analytic on a neighbourhood of the closed disc.
4. *The Möbius action on functions* is `(ρ_g G)(z) = |(g⁻¹)'(z)|^{1/2} G(g⁻¹z)`, and `ρ_g η = η`. Let `w = g·0 = β/ᾱ`. Then `g⁻¹z = (ᾱ/α)(z−w)/(1−w̄z)` and `|(g⁻¹)'(z)|^{1/2} = |α|^{−1}(1−w/z)^{−1/2}(1−w̄z)^{−1/2}`, so
   `ρ_g(zⁿ) = |α|^{−1}(ᾱ/α)ⁿ (1−w/z)^{−1/2}(z−w)ⁿ(1−w̄z)^{−n−1/2}`. For `n ≥ 1` it is in the set of 3. For `n = 0`, `ρ_g 1 = E₀·κ(z)` with `κ(z) = |α|^{−1}(1−w̄z)^{−1/2}` and `κ(w) = |α|^{−1}(1−|w|²)^{−1/2} = 1`. So
   `ρ_g 1 − E₀ = E₀(z−w)q(z)` is in the set too, and `(𝔠(ρ_g 1) + i c₂(η))Φ_w = 0`. [N] all of these, with the wrong signs as a control.
5. So `c₂∘ρ_g` is a Fock representation with the vacuum `Φ_{g0}/‖Φ_{g0}‖`. It is cyclic because the fields are irreducible. ∎

## 7. The representation of the cover

By 6.5 and `fock-representation-rules.functor` there is exactly one unitary `V(g)` of `F₂` with

`V(g) c₂(y) = c₂(ρ_g y) V(g)`, `V(g)Ω₂ = e^{−λ(g,0)/8} Φ_{g0}`.

The vector on the right is a unit vector: `|e^{−λ/8}| = |α|^{−1/8} = (1−|w|²)^{1/16}`.

**`V` is a homomorphism.** `V(g)V(h)` and `V(gh)` have the same relation with the fields, so `V(g)V(h) = χ(g,h)V(gh)` with a phase. From `V(g)* = conj χ(g⁻¹,g)·V(g⁻¹)`
`⟨Ω₂, V(g)V(h)Ω₂⟩ = χ(g⁻¹,g)⟨V(g⁻¹)Ω₂, V(h)Ω₂⟩`. The Gram function is invariant by the last identity of §5, so with the cocycle the inner product on the right is
`⟨Ω₂, e^{−λ(gh,0)/8}Φ_{gh0}⟩ = ⟨Ω₂, V(gh)Ω₂⟩ = e^{−λ(gh,0)/8} ≠ 0`. So `χ(g,h) = χ(g⁻¹,g)` for every `h`. For `h = 1` the left side is 1. ∎

**The full turn.** `λ(rot x, 0) = −iπx`, so `V(rot x)Ω₂ = e^{iπx/8}Ω₂ = e^{2πix/16}Ω₂`, and on the occupied modes `S`: `V(rot x) b_S = e^{2πix(ΣS + 1/16)} b_S`. The weights are `1/16 + n`, the least one is `1/16`.

`V(g)` is strongly continuous (on products of fields applied to the vacuum), and even, because `Φ_w` is even. So it acts on `K`.

**Covariance.** Let `r_g` be the same weighted composition on antiperiodic functions. It is complex linear and local, so `U(g)[c(x)c(x')]U(g)* = [c(r_g x)c(r_g x')]`. Functions that agree on `(a, a+1)` have images that agree on
`(f(a), f(a)+1)`, so `B_{f(a)} r_g = ρ_g B_a`. For `a ∈ A(I)` the relation `V(g)π_I(a)V(g)* = π_{gI}(U(g)aU(g)*)` says that `U(g)* W_{gI} V(g) W_I*` commutes with `A(I)`. It commutes with the generators. ∎

## 8. Modules

| Module | Output | Rests on | Size |
|---|---|---|---|
| `ramond-one-particle` | `B_a`, its range, the sign | majorana-one-particle | small |
| `ramond-local-equivalence` | §3: `S`, then `W_I` | the one above, split-rotation, hilbert-schmidt-absorption, shale-stinespring, implementer-continuity | large |
| `ramond-irreducible` | §4 | ramond-one-particle, fock-representation-rules | small |
| `mobius-cover-cocycle` | §5 | *law*'s definition of the cover | medium |
| `ramond-vacuum-orbit` | §6 | *arcs*: `[L_m, ψ_k]`, adjoint, `[L₁, L₋₁] = 2L₀` | large |
| `ramond-mobius-representation` | §7 up to continuity | the two above, fock-representation-rules | medium |
| `ramond-sector` | `IsMobiusSector`, weight 1/16, trace-class heat, formula on generators | all above, majorana-even-net, *law* | medium |
| `ramond-sectors-realised` | the main theorem for the list {odd part, this sector} at the punctures (8, χ), (1, χ) of ℤ/16 | ramond-sector, cyclic-punctures.sixteen, *law*'s conformal-weight and odd part | small |

New definitions, for one independent reader: `ramond-vector`, `ramond-cut`, `ramond-action` (Lean forms `IsRamondVector`, `IsRamondCut`, `IsRamondAction`), and the Cayley coefficients of a matrix, unless *law* wants them.
Three groups can start at once: {one-particle, irreducible, local-equivalence}, {cocycle}, {orbit}. The Lean form of the last module waits for *law*'s form of the main theorem with conformal weights.

## 9. What is claimed, and what is not

- "A sector of spin 1/16 of the even part of one real free fermion", with a representation of the cover of the Möbius group with positive energy, and least weight 1/16.
- It is inequivalent to the vacuum and to the odd part, because the weights differ (*law*, `mobius-sector-unique.class`).
- **Not claimed:** that these three are all sectors (literature), the fusion rules, the dimension √2, an Ising category, a realised Z(𝒞), or that the lattice reproduces fusion or braiding. ℤ/16 only carries the twists.
- The matching of the spins with punctures stays a visible hypothesis of the main theorem. Here `cyclic-punctures.sixteen` supplies it.

## 10. Weak points, for the reviewer

1. §3, step 1: the Hilbert–Schmidt sum with the mode 0, where the complex structure pairs `δ₀` with `η`. It is one row and one column, each square summable.
2. §6, step 3: the exchange of the two sums. The coefficients `binom(n−½,k)` are bounded in `k`, and `Σ|w|ⁿ‖L₋₁ⁿΩ₂‖/n! < ∞`.
3. §7: that `r_g` on antiperiodic functions is the map in the hypothesis on `U(g)` in `majorana-even-net`. The library has this weighted composition for lifts of diffeomorphisms
   (`exists_diffeoLift_representation` in `Results/Nets/SpinorDiffeos/HalfDensity.lean`), with locality and, for Möbius maps, complex linearity. The formula itself is private there and has to be made
   public. The coefficients `α, β` of §5 are the private `coeffA`, `coeffB` of `SpinorMobius/TurnRepresentation.lean`, and have to be made public too.
