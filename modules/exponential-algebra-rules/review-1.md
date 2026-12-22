# Review 1 of exponential-algebra-rules
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). Date: 2026-12-22.

Verdict: ACCEPT

No blocker and no major. The one minor is in the text of the definition `exponential-algebra`, not in the proof.

## Findings

1. **minor**, `db/definitions/examples.toml`, `exponential-algebra`. The first sentence calls the algebra the bicommutant of the set `S` of all such `T`. The bracket at the end, and the Lean form, take the bicommutant of `S ∪ S*`. For a projection and an exponential map these agree (step <1>8), but the entry allows any map `e`
   and any `P`, and there they differ. Example: `K = ℂ`, `H = ℂ²`, `P = 2·1`, `e(1) = (0,1)`, `e(-1) = (1,-1)`, `e(h) = 0` otherwise. Then `f = g = 0` is forced and `S = {T}` with `Te(h) = e(-h)`, that is `T = [[1,1],[0,-1]]`. The bicommutant of `{T}` is the span of `1` and `T`,
   which is not closed under adjoints. The bicommutant of `{T, T*}` is all of `B(ℂ²)`.
   The output `conj` is stated for this generality, and its proof (<1>14) uses `S ∪ S*`, as Lean does.
   *Repair*, text only: "The exponential algebra is the bicommutant of the set of all `T` … for every `h ∈ K`, together with their adjoints. It is a von Neumann algebra." and drop the bracket. The Lean form stays.
2. **nit**, notes of the same entry: "without them the definition may give only the scalars". It may also give everything: for `e = 0` every `T` qualifies. *Repair*: "without them the definition has no meaning of its own (for `e = 0` it gives all of `B(H)`)".
3. **nit**, preamble of the proof: "From <1>3 on, except in <1>14, `e` is an exponential map". Step <1>3 has no `e`. *Repair*: "From <1>4 on".
4. **nit**, for the Lean prover. The first line for each algebra is `StarSubalgebra.coe_centralizer_centralizer`, which gives `(expAlgebra e P : Set _) = (S ∪ star S).centralizer.centralizer`. The field `centralizer_centralizer'` follows from it and `Set.centralizer_centralizer_centralizer`.
   `Set.image_centralizer` wants a `MulEquiv`: take `U.conjStarAlgEquiv` in <1>9 and `Unitary.conjStarAlgAut` in <1>14.

## The definition exponential-algebra, text against Lean

- *Sets not closed under adjoints.* `StarSubalgebra.centralizer ℂ s` is the commutant of `s ∪ star s`. The inner one is therefore `(S ∪ S*)'`. This is closed under adjoints, so the outer one adds nothing, and the result is `(S ∪ S*)''`. I proved this in Lean for the given form, without `sorry`. See finding 1 for the text.
- *Junk.* No partial function occurs. If no `T` qualifies the result is the scalars, if all qualify it is `B(H)`. Both are von Neumann algebras. No output uses such a value except `conj`, which holds for them.
- *Inner product.* `⟪g, h⟫_ℂ` is linear in `h`, as `\ip g h` is, and as `T e(h)` needs: with `P = 1`, `T` is `e(h) ↦ ⟪e g, e h⟫ e(f)`.
- *Well defined.* `P` need not be a projection for the form to elaborate, and `K` need not be complete. Completeness of `H` is needed for `VonNeumannAlgebra H`.

`exponential-map` was read in `modules/exponential-vectors/review-1.md`: text and Lean form agree.

The other four new entries, `turn-space`, `arc-projection`, `turn-translation` and `ultralocal-net`, are not used in this module. I read them against their Lean forms and elaborated these (with the measurability lemma of `arc-projection` assumed). I found no difference: `volume` on `AddCircle (1 : ℝ)` has total mass one
(checked in Lean), `f (t - x)` does not depend on the representative because translations preserve null sets, and `ultralocal-net` has the three conditions of its text.

## Interface

All seven types elaborate against the present library with the two definitions as in `lean_form`. Each says what its `statement` says.

- `factor`, the rule for `U`. `x` and `y` run over the two closed subspaces, with `(x : H) = e f` and `(y : H) = e g`. For `P f = f` the vector `e f` lies in the first subspace, so there is exactly one such `x`, and likewise `y`. So the rule is equivalent to `U(e(f) ⊗ e(g)) = e(f+g)` for all admitted `f, g`. It is not vacuous, and it
  spares the reader the membership proofs. The rule determines `U`, by <1>5.
- `factor`, the algebras. `U.conjStarAlgEquiv T = U ∘ T ∘ U.symm`, which is `U T U*`. `map a 1` acts on the first factor, the span for `P f = f`. Both are equalities of sets with a range over all bounded operators on the subspace, so both inclusions are claimed.
- `commutant` is an equality of von Neumann algebras. `VonNeumannAlgebra.commutant` is the plain commutant, because the algebra is closed under adjoints.
- `mono`: `≤` is inclusion of the sets, and `Q * P = P` is `QP = P`. `add` and `centre`: `Set.centralizer` is the plain commutant of the union. The union is closed under adjoints.
- `conj` has no hypothesis on `e` or `P`, as stated. `noncommutative` has `P ≠ 0`, which is needed: for `P = 0` the algebra is the scalars.

## Checked

I re-derived every step by hand. Points that could have failed:

- <1>2: `j*(z ⊗ w) = ⟨ω,z⟩ w`, and `(θ_{x,ω} ⊗ 1)ζ = x ⊗ j*ζ`. The commutation is used only for `x ∈ X`, with `ω ∈ X`. The closed spans `H₁`, `H₀` are complete, so the adjoints exist.
- <1>5: the cross terms vanish because `P` is self-adjoint. `U` is onto because `h = Ph + (h - Ph)`.
- <1>6, <1>7: `⟨g, Ph⟩ = ⟨g,h⟩` for `Pg = g`, and `⟨g, h - Ph⟩ = ⟨g,h⟩` for `Pg = 0`. For `1 - P` the vector is `e(f + Ph)`, as the definition asks.
- <1>9 before <1>10 before <1>12: no circle. <1>12 uses <1>10 for `R = 1 - Q` and the equality of `cmt G(R)` and `cmt ExpAlg(R)`.
- <1>11: `Pf' = PRf' = 0` and `⟨g, f' + h - Rh⟩ = ⟨g,h⟩`. The formula is symmetric in the two operators, so they commute.
- <1>13: the operators for `(Pf,Pg)` and `(Qf,Qg)` exist by <1>6, and `Pf + Qf = f` holds because `(P+Q)f = f`.
- <1>14: `V* e(h) = e(u* h)`, the pair becomes `(uf, ug)`, and the reverse inclusion uses `u* P' u = P`. No density is used, so any map `e` is allowed. The adjoints are carried along, as finding 1 requires.
- <1>15: `add` for `P` and `1 - P`, then `commutant` for the projection `1`. `ExpAlg(0)` is the bicommutant of `{1}`, the scalars, because `B(H)` has a trivial commutant.
- <1>16: `ab e(0) = e(f)`, `ba e(0) = e(0)`, and the norms differ for `f ≠ 0`.
- Degenerate cases: `P = 0`, `P = 1` and `K = 0` satisfy `factor`, `commutant` and `centre`.
- Numerically, on the Fock space of `ℂ³` with 26 levels per mode, for random vectors and two orthogonal projections: the generator formula, its adjoint with `f` and `g` exchanged, the product formula of <1>11 and the commutation hold to about `5e-16`.
