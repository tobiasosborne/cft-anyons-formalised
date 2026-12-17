# Lean review of coherent-mark-gap

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/coherent-mark-gap-proofs`, reviewed at commit `eda7e4a`.
File: `lean/CftAnyons/Results/Carrier/CoherentMarkGap.lean`.
Definition used: `twistedShift` in `lean/CftAnyons/Defs/PlaneWave.lean`
(db: `twisted-shift`), verified.

Verdict: PASS

## Semantics

Conventions. In the `Gap` section, `H` carries
`[NormedAddCommGroup H] [InnerProductSpace ℂ H] [FiniteDimensional ℂ H]`;
operators are `H →L[ℂ] H` with multiplication the composition (as a monoid),
`star W` the adjoint (`ContinuousLinearMap.star_eq_adjoint : star W =
W.adjoint`, checked in `lean/scratch/ReviewC.lean`), `≤` the Loewner order
(db: `loewner-order`: `S ≤ T ↔ (T - S).IsPositive`), and `W ∈ unitary
(H →L[ℂ] H)` Mathlib's unitary group membership, i.e. `star W * W = 1` and
`W * star W = 1`, which is the Lean form db: `unitary` names for an
endomorphism. For an operator `T`, `(T).ker` is its kernel as a submodule
(via the coercion to a linear map), and `K.starProjection` is
`Submodule.starProjection K`, the orthogonal projection onto `K`
(db: `projection-onto-subspace`).

### The definition `twistedShift` against db: `twisted-shift`

The database says: "`\tsh{γ}` on `ℂ^n` has `\tsh{γ} δ_y = δ_{y+1}` for
`y < n - 1` and `\tsh{γ} δ_{n-1} = γ δ_0`" and fixes the orientation "positive
rotation moves a particle one site up". The verified definition is the matrix
`((finRotate n)⁻¹).permMatrix ℂ * Matrix.diagonal (fun y ↦ if y = -1 then γ
else 1)`, pinned by its `@[simp]` lemma
`twistedShift_mulVec_rotate : (twistedShift n γ *ᵥ v) (finRotate n y) =
(if y = -1 then γ else 1) * v y` for every site `y`, where `-1 : Fin n` is
the last site `n - 1` and `finRotate n y` is the cyclic successor of `y`.
Unfolded: the output coordinate at the successor of `y` is the input
coordinate at `y`, multiplied by `γ` exactly when `y` is the last site and
by `1` otherwise. As `y` runs over all sites this gives the whole action,
and applied to `v = δ_y` it reads `\tsh{γ} δ_y = δ_{y+1}` for `y < n - 1`
(successor `y + 1`, weight `1` applied at the domain site `y`) and
`\tsh{γ} δ_{n-1} = γ δ_0` (successor of the last site is `0`, weight `γ`).
So the shift goes *up* (`y ↦ y + 1`, not down), and the seam weight `γ` sits
on the column of the last site — it is charged when *leaving* site `n - 1`
for site `0`, not on arrival at site `0` from anywhere else and not on any
other column. I checked the three successor components and the three
successor values concretely at `n = 3` in `lean/scratch/ReviewC.lean`. This
is the orientation and weight position the `ground` output depends on: with
`W = p • \tsh{θ}` the fixed-space recursion is `c_j = p c_{j-1}` for
`1 ≤ j < n` and `c_0 = pθ c_{n-1}` (Lamport `⟨1⟩10`), whose solution is
`c_j = p^j c_0`, the vector `∑ p^j δ_j` below — with the opposite shift
direction or the weight on a different site, the exponents would come out
as `p^{-j}` or shifted, and the registered conclusion would be false, not
merely differently phrased.

### Output `gap`: `CftAnyons.CoherentMark.finite_order_unitary_gap`

Interface, quoted (type): "`[FiniteDimensional ℂ H] (n : ℕ) (hn : 1 ≤ n)
(W : H →L[ℂ] H) (hW : W ∈ unitary (H →L[ℂ] H)) (hWn : W ^ n = 1) (Z : ℝ)
(hZ : 1 ≤ Z) : (2 * (1 - Z⁻¹)) • 1 + (16 / (Z * n ^ 2)) •
(1 - (W - 1).ker.starProjection) ≤ (2:ℝ) • 1 - Z⁻¹ • (W + star W) ∧
∀ x, ((2:ℝ) • 1 - Z⁻¹ • (W + star W)) x = (2 * (1 - Z⁻¹)) • x ↔ W x = x`";
statement: with `b = 2(1 - Z^{-1})`, `J = 2·𝟙 - Z^{-1}(W + W†)` and
`Π =` the projection onto `ker(W - 𝟙)`, `J ≥ b𝟙 + (16/(Zn²))(𝟙 - Π)`, and
`Jx = bx ↔ Wx = x`.

Lean, unfolded: the registered theorem has exactly the binders above
(`H` from the section variables) and the conjunction of

1. `(2 * (1 - Z⁻¹)) • 1 + (16 / (Z * (n : ℝ) ^ 2)) • (1 - (W - 1).ker.starProjection)
   ≤ (2 : ℝ) • 1 - Z⁻¹ • (W + star W)` in the Loewner order on `H →L[ℂ] H`, and
2. `∀ x : H, ((2 : ℝ) • 1 - Z⁻¹ • (W + star W)) x = (2 * (1 - Z⁻¹)) • x ↔
   W x = x`,

where `Z⁻¹` is the real inverse of `Z`, `(n : ℝ)` the cast of `n`, every `•`
a real scalar multiplication (of operators in 1, of the vector `x` in the
equation in 2), `1` the identity operator, and `(W - 1).ker` the submodule
`{x | (W - 1) x = 0}`.

Agreement, point by point:

- *The two sides and the order of the inequality.* The left side is
  `b • 1 + c • (1 - Π)` and the right side is `J := (2:ℝ) • 1 - Z⁻¹ • (W +
  star W)`, and Lean asserts `left ≤ right`. In the Loewner order this is
  `J - (b𝟙 + c(𝟙 - Π))` positive, i.e. the statement's `J ≥ b𝟙 + (16/(Zn²))(𝟙
  - Π)`. The inequality is not reversed: the gap term sits on the smaller
  side, added to the bottom level `b•1`, and `J` alone is on the larger side.
  (Sanity in the other direction: on a fixed vector `x`, `Πx = x` and
  `Jx = bx`, so both sides agree there; the content is off the fixed space.)
- *The constant `16/(Z n²)`.* Lean writes `16 / (Z * (n : ℝ) ^ 2)`: the whole
  product `Z * (n^2)` is the denominator, `(n : ℝ)^2` is the square of the
  real cast of `n` (not of `Z * n`, and no natural-number division anywhere —
  `16 / ·` is real division of the real number `16`). There are no junk
  values: `hn : 1 ≤ n` gives `(n : ℝ)^2 ≥ 1` and `hZ : 1 ≤ Z` gives `Z ≥ 1`,
  so the denominator is positive and the coefficient is the stated positive
  real; likewise `Z⁻¹` is a genuine inverse. (In the proof the constant
  arises as `Z⁻¹ * (16 / n²)`, and `Z⁻¹ * (16/n²) = 16/(Z * n²)` is the ring
  identity used at the end; the registered form is the interface's.)
- *The projection.* `(W - 1).ker.starProjection` is the orthogonal projection
  onto `ker(W - 1)`, and `x ∈ (W - 1).ker ↔ W x = x` (checked in
  `lean/scratch/ReviewC.lean`), so this is `Π =` projection onto `ker(W - 𝟙)`
  — onto the fixed space of `W`, not onto `ker W` and not onto the
  orthogonal complement. Consequently `1 - Π` in the gap term is the
  projection onto the orthogonal complement of the fixed space, which is
  where the statement puts the gap. One formality: the `starProjection` in
  the registered statement was elaborated under the section's
  `local instance : CompleteSpace H := FiniteDimensional.completeSpace ℂ H`.
  I restated the whole conclusion in a fresh finite-dimensional context with
  the ambient instances (and with `W.adjoint` in place of `star W`) and
  derived it from the registered theorem by `simpa only
  [ContinuousLinearMap.star_eq_adjoint]` in `lean/scratch/ReviewC.lean`, so
  the projection a consumer sees is the usual one and the local instance
  does not leak into the meaning.
- *`J` and `b`.* `(2:ℝ) • 1 - Z⁻¹ • (W + star W)` is `2·𝟙 - Z^{-1}(W + W†)`
  with `star W = W†` as above, the `+` inside being operator addition (not
  composition); `2 * (1 - Z⁻¹)` is `b`, and in conjunct 2 the right side
  `(2 * (1 - Z⁻¹)) • x` is `bx` as a scalar multiple of the vector `x`, so
  conjunct 2 is `∀ x, Jx = bx ↔ Wx = x`, both directions of the `↔` being
  stated (the `∀ x` is over all of `H`, matching the statement's `(x ∈ H)`).
  Consistency check: for `Wx = x` unitarity gives `W†x = x` and `Jx = 2x -
  2Z^{-1}x = bx`; the Lean claim includes this direction, it is not
  one-sided.
- *Edge cases.* `n = 1`: allowed (`1 ≤ n`); then `W^1 = 1` forces `W = 1`,
  `ker(W - 1) = ⊤`, `Π = 1`, the gap term is the zero operator regardless of
  the coefficient `16/Z`, `J = b•1`, and conjunct 2 is `bx = bx ↔ x = x` —
  exactly the degenerate case the Lamport proof treats in `⟨1⟩2`, and the
  statement asserts it rather than excluding it. `dim H = 0`: also allowed;
  `H` is the zero space, `W = 1 = 0`, every operator in sight is `0`, both
  sides of the inequality are `0`, and the only `x` is `0`, for which
  conjunct 2 holds trivially. No dimension, rank or trace appears, so there
  is nothing to divide by `dim H` and nothing vacuous to exploit: for
  `dim H ≥ 1` and `n ≥ 2` the conclusion has the full stated content. `Z = 1`
  gives `b = 0` and coefficient `16/n²`, as it should. The hypotheses are
  neither more nor fewer than the interface's: unitarity is the two-sided
  `unitary` membership (not a one-sided isometry condition — on a
  finite-dimensional space they coincide, but Lean states the registered
  form), `W ^ n = 1` is the `n`-th power in the operator monoid with the
  same `n` as the gap constant, and finite dimensionality of `H` is assumed,
  as in the statement.

### Output `ground`: `CftAnyons.CoherentMark.twistedShift_coherent_ground`

Interface, quoted (type): "`(n : ℕ) [NeZero n] (p θ : ℂ) (hp : ‖p‖ = 1)
(h : p ^ n * θ = 1) (let W := p • toEuclideanLin (twistedShift n θ)) :
W is unitary ∧ W ^ n = 1 ∧ (W - 1).ker = span {∑ j : Fin n, p ^ (j : ℕ) • δ_j}
∧ ‖∑ j : Fin n, p ^ (j : ℕ) • δ_j‖ = √n`"; statement: "`W = p\,\tsh{θ}` on `ℂ^n`
is unitary, `W^n = 𝟙`, and `ker(W - 𝟙)` is the line spanned by the unit vector
`n^{-1/2} ∑_{j} p^j δ_j`."

Lean, unfolded: for `(n : ℕ) [NeZero n] (p θ : ℂ)`, `hp : ‖p‖ = 1` (the
complex norm, i.e. `|p| = 1`) and `hphase : p ^ n * θ = 1`, with
`W := p • Matrix.toEuclideanCLM (twistedShift n θ)`, where
`Matrix.toEuclideanCLM` is the continuous linear map on
`EuclideanSpace ℂ (Fin n)` given by the matrix and `p • ·` complex scalar
multiplication of operators, the conjunction of

1. `W ∈ unitary (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin n))`,
2. `W ^ n = 1`,
3. `(W - 1).ker = Submodule.span ℂ {∑ j : Fin n, p ^ (j : ℕ) •
   EuclideanSpace.basisFun (Fin n) ℂ j}`,
4. `‖∑ j : Fin n, p ^ (j : ℕ) • EuclideanSpace.basisFun (Fin n) ℂ j‖ =
   √(n : ℝ)`, with `Real.sqrt` of the cast of `n`.

Agreement. The hypotheses are the interface's on the nose: `[NeZero n]` is
`n ≥ 1`, `‖p‖ = 1` is `|p| = 1`, and `p ^ n * θ = 1` is `p^nθ = 1` with `p`
raised to the `n` of the ring size and multiplied by `θ` on the right
(commutative scalars, so this is also `θ p^n = 1`; what matters is that it
is not `(pθ)^n = 1` or `p^n = θ`, and it is neither). `W` is the type field's
`p • toEuclideanLin (twistedShift n θ)` under the current Mathlib name
`Matrix.toEuclideanCLM` for the matrix's action on `EuclideanSpace ℂ (Fin n)`
(db: `euclidean`, the standard inner product), so conjuncts 1 and 2 say `W`
is unitary (both `W†W = 𝟙` and `WW† = 𝟙`, as in db: `unitary`) and `W^n = 𝟙`
as an operator power, with the same `n`.

For conjunct 3: `(W - 1).ker` is `ker(W - 𝟙)`, the fixed space of `W` as in
`gap`. The spanning vector is `v := ∑ j : Fin n, p ^ (j:ℕ) • δ_j` where
`EuclideanSpace.basisFun (Fin n) ℂ j` is the `j`-th standard basis vector
`δ_j` (db: `site-vector`) and `(j : ℕ)` is `j.val ∈ {0, …, n-1}`, so `v` is
`δ_0 + p δ_1 + ⋯ + p^{n-1} δ_{n-1}` with the coefficient at site `j` equal to
`p^j` — increasing powers in the site index, which is the solution of the
fixed-space recursion for the shift direction and seam position verified
above. `Submodule.span ℂ {v}` is the set of scalar multiples of `v`.

The statement instead displays the *unit* vector `n^{-1/2} v`; Lean splits
this into conjunct 3 (span of the unnormalised `v`) and conjunct 4
(`‖v‖ = √n`, with `√` the real square root of `(n : ℝ) ≥ 1`, no junk value).
Both directions: given Lean's form, `u := ((√n)⁻¹ : ℂ) • v` — the scalar the
statement writes `n^{-1/2}` — has `‖u‖ = (√n)⁻¹ · √n = 1` (using
`√n > 0` from `[NeZero n]`), `u ≠ 0`, and `span {u} = span {v}` since the
scalar is nonzero, so `ker(W - 𝟙)` is the line spanned by the unit vector
`u`; I derived exactly `(W - 1).ker = span {u} ∧ ‖u‖ = 1 ∧ u ≠ 0` from the
registered theorem in `lean/scratch/ReviewC.lean`. Conversely, the
statement's form gives `span {n^{-1/2} v} = span {v}` and
`‖v‖ = √n ‖n^{-1/2} v‖ = √n`. Note conjunct 4 is what makes the word "line"
honest: `‖v‖ = √n ≥ 1` gives `v ≠ 0`, so the span is one-dimensional, not
the zero submodule that conjunct 3 alone would permit. Edge case `n = 1`:
`Fin 1` has the single site `0`, `twistedShift 1 θ` is the `1 × 1` matrix of
`θ` (site `0` is the last site, its successor is itself, weight `θ`), `W` is
multiplication by `pθ = 1` by `hphase`, `v = p^0 • δ_0 = δ_0`,
`ker(W - 1) = ⊤ = span {δ_0}` — the whole one-dimensional space, spanned by
the unit vector `1^{-1/2} δ_0 = δ_0` — and `‖v‖ = 1 = √1`, as registered.
There is no `n = 0` case on either side (`[NeZero n]`), so no empty-sum or
`Fin 0` reading is possible.

One further check ties the two outputs together: `gap` is quantified over
*any* unitary `W` with `W^n = 1` (more general than the concrete `p • \tsh{θ}`
of `ground`, exactly as the interface and the module notes intend), and
`ground`'s conjuncts 1–2 supply its hypotheses for the concrete operator
with the same `n`, so a consumer can feed one into the other; neither output
is a special case smuggled in place of the registered one.

## Refactored

Nothing. The registered statements match the interface and db: `twisted-shift`
as they stand; the checks above were done in `lean/scratch/ReviewC.lean`,
which is not part of the library.

## Left as is, with the reason

- The `Gap` section's `local instance : CompleteSpace H :=
  FiniteDimensional.completeSpace ℂ H` is the one place an instance diamond
  could have hidden. It does not: it is `local` (no global instance is
  declared), its value is the canonical finite-dimensional completeness, and
  the ambient-context restatement in `lean/scratch/ReviewC.lean` shows the
  `starProjection` in the registered statement is the one a consumer with
  the standard instances gets. No other instances are declared in the file.
- The proof of `gap` here goes by semisimplicity of `W` and a bound on
  `‖1 - z‖` for roots of unity (`root_gap`, via `z.arg` and Jordan's
  inequality `Real.mul_abs_le_abs_sin`) rather than by the Lamport proof's
  Fourier decomposition and sine-increment argument. That is a different
  route to the same registered statement, with the same constant `16/n²`
  at the level of `‖1 - z‖²`; the Lean review checks statements, and the
  build checks the proof, so I left the route as is and recorded the
  difference here.
- `finite_order_unitary_gap` keeps the finite-dimensionality hypothesis of
  the interface although the argument (spectral bound from `W^n = 1`) is
  finite-dimensional in an essential way in this form (semisimplicity via a
  separable annihilating polynomial, eigenvector basis of the difference);
  generalising is not a reviewer's change.
- The `change` tactics in `displacement_gap` and `finite_order_unitary_gap`
  rewrite between `star (W - 1)` as a continuous-linear-map product and its
  action as `adjoint (W - 1) ∘L (W - 1)`, and unfold the local `D`, `K`, `L`;
  each target is definitionally the goal and kernel-checked. No `erw`, no
  non-terminal `simp` findings, no `sorry`/`axiom`/`native_decide` (also
  gate-checked). Imports split into `public` (what the statements mention:
  `PlaneWave`, unitary/star algebra, matrices on Euclidean space, positivity
  for the Loewner order) and private proof imports, as the module system
  wants.
