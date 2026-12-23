# The periodic fermion and the action on the disc (G12, part 2): independent reading of six definitions

Reader: Claude Opus 5.6, 2026-12-23, without the author's context. Read at commit a8a1231d of `t3/ramond-defs`.
Read: `db/definitions/ramond.toml`, the three Lean files, the entries they rest on, `briefs/g12-ramond.md`, the interfaces
`modules/ramond-*` and `modules/mobius-cover-cocycle`, and the spinor action of the net in the library.

## Verdict: no blocker, no major, one minor, four nits

| Entry | Verdict |
|---|---|
| `cayley-alpha` | accept |
| `cayley-beta` | accept |
| `disc-action` | accept (nits 3, 4) |
| `ramond-vector` | accept with changes: one word in the notes (finding 1) |
| `ramond-cut` | accept (nit 5) |
| `ramond-action` | accept (nit 2) |

No declaration and no statement has to change. "Lean" below means proved by me in a scratch file, now removed, or by a named
theorem of the library. "Paper" means argued by hand only. "Numerics" is a floating-point check of the formulas, not of the Lean terms.

## Findings

### Minor

**1. `ramond-vector`, notes: "The vector i δ₀ is orthogonal to it" holds for the real part of the inner product only.**
δ₀ is the vector of the constant function 1, and ⟨iδ₀, δ₀⟩ = −i ≠ 0. With `inner ℂ`, the inner product of ℓ²(ℕ), the sentence is false. The
anticommutator c₂(y)c₂(iδ₀) + c₂(iδ₀)c₂(y) = 2 Re⟨y, iδ₀⟩ sees the real part, so the use in `ramond-irreducible` is right.

*Repair.* Replace the sentence by:
> The vector i δ₀ is orthogonal to it for the real part of the inner product, and belongs to no function.

The same word stands in the notes of `ramond-one-particle` and in §2 of the brief.

### Nits

- **2.** `lean/CftAnyons/Defs/RamondAction.lean:16` has 101 characters, and the linter warns. Break the line before "to no".
- **3.** `disc-action` says that the formula is a group action for |w| ≤ 1. `discAct_mul` has the hypothesis `‖w‖ < 1`. Its proof uses only
  `‖w‖ ≤ 1` (Lean). *Repair:* weaken the hypothesis to `‖w‖ ≤ 1` and write `hw` for `hw.le`.
- **4.** `disc-action`, notes: add "−g acts as g, so the action depends on the Möbius map only." It is true for every w (Lean).
- **5.** `ramond-cut`, notes: the cut depends on the real number a, not only on its point. The cut at a + 1 is −y for every x, localised or
  not. *Repair:* add "The cut at a + 1 is −y for every x."

## 1. Words, `lean_form` and declaration

All six `lean_form` entries agree with the declarations, compared by a script up to the local notation `SL`. I read the three `Prop`
definitions with their coercions printed.

| Point | Result |
|---|---|
| `∀ᵐ t` in `IsRamondVector` | t in ℝ/ℤ, for `volume`, the measure of `TurnL2`, of total mass one |
| `∀ᵐ t : ℝ` in the other two | Lebesgue measure of ℝ |
| `k t` for real t | the class of t in ℝ/ℤ. Null sets of the circle and of an interval of length one correspond, so the choice of representatives does not matter |
| `k' (g.1.2 t : ℝ)` | f(t) is taken in ℝ and then modulo one. f and its inverse are smooth, so null sets go to null sets |
| `fourierCoeff k n` | ∫ e^{−2πint} k(t) dt for `haarAddCircle`, which is `volume` for period one. This is the text |
| `y 0 = fourierCoeff k 0` | the index is the integer 0 |
| `Set.Ioo a (a + 1)` | leaves out one point of the circle, a null set |
| `Real.sqrt`, `deriv` | f'(t) = 1/\|g v(t)\|² > 0 exists for every t, so neither has a junk value |
| `lp.single 2 0 1` | exponent 2, coordinate 0, value 1 in ℂ; it is δ₀ |
| `g.1.2` | the lift f. The matrix is `g.1.1`, as the interfaces use it |
| `discAct` | division by zero gives 0, only at w = −ᾱ/β̄, and there \|w\| > 1 |

## 2. Are they what they are meant to be? Yes

**Matrix.** With v₁ = (w + w̄)/2 and v₀ = (w − w̄)/2i, the coordinate of gv is v₁(d + ib) + v₀(c + ia) = αw + βw̄ with the α and β of
the entries (Lean). For real vectors z = w/w̄, so z ↦ (αz + β)/(β̄z + ᾱ). For the vector of a finite x it is (1 + ix)/(1 − ix), the Cayley map
of the net (`netCayley_smul`). (sin πt, cos πt) has w = e^{πit} and z = e^{2πit}.

**Vectors.** For real k the coefficient at −n is the conjugate of the one at n. Parseval gives ‖k‖² = k̂(0)² + 2Σ_{n≥1}|k̂(n)|² = ‖y‖², and
polarisation the real inner product. Every y with real y₀ occurs, once: k̂(0) = y₀, k̂(n) = ȳ_n/√2, k̂(−n) = y_n/√2 (paper).

**Cut.** x determines f, and f determines k on (a, a+1), hence almost everywhere. k is real because e^{πit}f(t) is, and ‖k‖ = ‖f‖. For the
range take f(t) = e^{−πit}k(t) on (a, a+1) with period one. It satisfies f̄ = e^{2πit}f there, and both sides have period one. So the
cut is an isometry onto the vectors with real y₀ (paper).
An arc I that does not contain the point of a has exactly one lift in (a, a+1). For a' the lift differs by an integer m, and F(t + m) = (−1)^m F(t).
So the sign depends on I, a and a' only (paper).

**Action.** k'(s) = k(f⁻¹(s))√((f⁻¹)'(s)) is determined by k. Substitution gives ‖k'‖ = ‖k‖, and the inverse of (g,f) gives the inverse map.
Every vector is y + s·iδ₀ with real y₀ and real s, so r is unique, and it exists as a real isometry onto (paper).
- *Direction.* (k∘f_h⁻¹)∘f_g⁻¹ = k∘(f_g f_h)⁻¹, so r(gh) = r(g)r(h). It is a homomorphism. Numerics confirm this, and the opposite order fails.
- *Localisation.* k' lives on f of the support of k. The library's action for the net sends F to F∘f⁻¹·√((f⁻¹)') as well
  (`spinWeight_coe`, `turnFun_spinRep`), so both move forward with the same weight.
- *With the cut.* f maps (a, a+1) onto (f(a), f(a)+1), so B_{f(a)} r_g = ρ_g B_a, with no sign (paper and numerics).
- *Rotations.* rot(x) gives k'(s) = k(s − x), so δ_n goes to e^{2πinx}δ_n, as in `ramond-mobius-representation.action`.
- *Vacuum.* c₂(y) + i c₂(iy) belongs to the function √2 zⁿ for y = δ_n, n ≥ 1. Its image vanishes at z = g·0 to the order n. This is the
  point in `ramond-vacuum-orbit.exists` (c), so `discAct g 0` and `IsRamondAction` go the same way.
- *Cocycle.* `discAct_denom_mul` has the order of `mobius-cover-cocycle.exists` (c). For rot(x) the denominator is e^{−iπx}, as in (d).

## 3. Degenerate cases

| Case | Result |
|---|---|
| k = 0 | y = 0 (Lean), and r0 = 0 |
| k = 1 | y = δ₀. The factor 1 at n = 0 is right; √2 would break the isometry. r moves δ₀ unless β = 0 |
| β ≠ 0 | r fixes iδ₀ and moves δ₀, so it is not complex linear. For β = 0 it is |
| a an integer or half an integer | nothing special; the point of a is 0 or ∞ |
| a and a + 1 | y and −y |
| full turn (−1, t + 1) | α = −1, β = 0; it is the identity on the disc and on the periodic vectors. On the antiperiodic vectors it is −1, which agrees with the cuts at a and a + 1 |
| −g | α and β change sign and `discAct` does not (Lean). In the covering group the lift changes by an odd integer, and r stays the same |
| w = 0 | β/ᾱ, inside the open disc |
| \|w\| = 1 | the denominator is not zero and the value is on the circle (`norm_sq_denom_sub`) |

## 4. The notes

True, apart from finding 1. I checked in particular "codimension one", "depends on the Möbius map only", "its antilinear part is what moves
the vacuum", and "f is differentiable". That products of two fields do not depend on a needs the sign to be the same for both vectors, and it is.

## 5. No duplicate found

- Library: searched for the coefficients, disc actions, half densities and periodic functions. `TurnRepresentation.lean` now uses `cayleyA` and
  `cayleyB`; its private `turnMap` and `denom` are the action on the circle. `spinUnitary` is the action on antiperiodic functions, with
  another weight. `lifted-mobius-map` has a lift without a matrix, in radians.
- Mathlib: `Analysis/Complex/UnitDisc` has only the action of `Circle`. A text search for SU(1,1) and for a Cayley transform found nothing to use.

## What was run

- Lean: the coordinate formula, `discAct (-g) = discAct g`, `discAct_mul` for ‖w‖ ≤ 1, `IsRamondVector 0 0`. No errors.
- Numerics, 60 random pairs of matrices, those with norm at least 4 left out of the checks of r: errors below 3·10⁻¹² for the coordinate, the circle, the product, the isometry, the homomorphism
  and B_{f(a)} r_g = ρ_g B_a. The controls with the opposite order and the opposite sign fail by at least 0.5.
- `python3 scripts/db.py check`: ok.

Not checked: the proofs in the brief, beyond the signs above, and the numerical claims marked [N] there. The interfaces were read only for how they use the six definitions.
