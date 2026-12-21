ACCEPT WITH CHANGES

**A1.** Put the strong operator topology on the source of `normal`. In the draft, `ContinuousOn` uses the
operator-norm topology of `H →L[ℂ] H` restricted to the displayed set. The codomain of
`toPointwiseConvergenceCLM` has the SOT, given by evaluation at each vector. Every unital *-homomorphism
on a local von Neumann algebra is norm contractive and passes the drafted field. For example, take the
character on diagonal `ℓ∞(ℕ)` given by a free ultrafilter. The tail projections tend strongly to zero
on `ℓ²(ℕ)`, but their images are all 1. This also gives a net example by assigning the diagonal algebra
to arcs containing a fixed point and scalars to all other arcs. The following field elaborated in
[Check.lean](../scratch/review-local-rigidity/Check.lean).

```lean
  normal : ∀ I ∈ S, ∀ r : ℝ,
    ContinuousOn
      (fun X : H →Lₚₜ[ℂ] H ↦
        (show K →Lₚₜ[ℂ] K from π (show H →L[ℂ] H from X)))
      {X : H →Lₚₜ[ℂ] H | (show H →L[ℂ] H from X) ∈ A.algebras I ∧
        ‖(show H →L[ℂ] H from X)‖ ≤ r}
```

For consumers, expose the checked `locallyNormal_tendsto_apply` rule. If an eventually bounded filter
in one local algebra converges at every vector to an operator in that ball, its image converges at
every vector in the target space. This matches the `∀ ξ, Tendsto …` style of
`vector-limit` and the finite families of test vectors of `kaplansky-density.selfadjoint`. Pass
agreement through the bounded approximants for self-adjoint elements, then take real and imaginary parts.
For *-homomorphisms bounded SOT continuity is equivalent to normality by Proposition 2.1(1,5), using
agreement of SOT and ultrastrong topologies on bounded sets on both sides and contractivity (rescale
the unit ball). The equivalence is absent from the Lean proofs and is unregistered.
[On von Neumann algebras inside uniform Roe algebras, §2.2](https://math.hawaii.edu/~rufus/11-vNA_of_uRa_12_20_2022.pdf#page=9)

**B1. Proposed database entries and rules.** Supply the bounded arc characterization in both directions
(`eq_ofIoo_of_infty_mem_interior_compl` gives one), common bounded superarc, restriction to a smaller
family of arcs, bounded strong convergence and agreement rules, identity, enlargement, composition and
preservation of the union. Record which proofs use contractivity or Kaplansky density. The five draft
definitions already have entries with `lean_status = "todo"`. The three public example theorems lack
`db:` citations and corresponding rules in `trivial-circle-net`, which can cite the new predicates.
Projections belong to their parent entries. Put basic rules in `Defs/` and rules needing a module
in `Results/Nets/` with `rules` and declared dependencies. Cite Mathlib's `PointwiseConvergenceCLM`
in the representation entry. See [Lean architecture](../lean/ARCHITECTURE.md).

**B2.** State the separability convention on the supplied space. One bounded arc and its criterion
unitary give `H ≃ₗᵢ[ℂ] K`, so a separable `K` forces separable `H`. The current predicate is vacuous for
nonseparable `H`. For the intended separable theorem, ask for separability of `H` and quantify over
`π : B(H) → B(H)`: conjugate an arbitrary `π` by one criterion unitary, then compose the resulting
summand isometry with that unitary. This also eliminates the same-universe restriction, which is harmless
for the finite tensor power here. An unrestricted nonseparable version would have a wider scope than the
blessed representation results. Amplifying the counterexample below by an uncountable Hilbert
multiplicity gives a vacuously true instance of the draft that fails that unrestricted version.

**C1.** The three trivial-net examples elaborate with the replacement field and use only
`propext`, `Classical.choice` and `Quot.sound`. The first two work for any net. For rigidity, use a
criterion unitary as the isometry `S`. Every operator on `ℂ` is scalar, so unitality and linearity give
the intertwining identity. Use `ρ = η = id` and `R = 1`. The DHR criterion itself also implies correct
local normality by choosing a localisation disjoint from the tested interval. For the output endomorphisms,
transport into such an interval gives the same conclusion. Thus A1 changes the standalone predicate and its use
in proofs, even though the other clauses of local rigidity force normality of its maps on bounded arcs.

## Definition checks

**Bounded arc.** Excluding infinity from the closure gives exactly the images of finite open intervals.
The forward implication uses the existing proper arc theorem on the interior of the complement. The reverse
follows by enclosing the interval image in the compact image of its closed interval. Bounded arcs admit
common bounded superarcs, checked in the scratch file. The positive half-line is a non-example.

**Locally normal representation.** The algebraic fields are the required unital *-homomorphism laws on
each arc. A single function gives literal agreement on intersections, which works on the directed bounded
arcs. For nondirected circle families, KLM Appendix B starts with an isotony-compatible family, so any use
of a single function there needs agreement on concrete overlaps. L38 §1 assumes normality and §3 constructs
normal maps. The free-ultrafilter example in A1 fails the corrected predicate.

**Localised endomorphism.** KLM §3 and Appendix B pp. 37–38 use the complement of the open interval.
Endpoint contact is allowed. Under line duality, for bounded `J ⊇ I`, the image of `A(J)` commutes
with each complementary algebra by multiplicativity in a common hull and the identity on that algebra.
Taking commutants gives the drafted `endo`. For any input in a bounded `A(J)`, use `endo` in a bounded
hull of `I ∪ J`. The checked `localised_mapsTo` rule ensures that `ρ (η a)` and `λ (η a)` use only
specified values. Enlargement to a bounded superarc preserves localisation. Two localised maps compose
in any bounded arc containing both localisations: in a common hull the maps are endomorphisms and preserve
bounded strong convergence, by contractivity. The point-algebra flip below fails localisation in any
bounded arc missing the point.

**Transportable endomorphism.** KLM Appendix B separates localisation and the possibility of moving
it, and takes both when it says “localized endomorphism.” The draft is a transportability predicate on a
candidate map. Keep an `IsLocalisedIn` witness where an already localised endomorphism is needed.
If two localisations lie in a bounded `L`, their intertwiner commutes with the complementary union.
Taking the commutant of `line-interval-duality.line_dual` gives `u ∈ A(L)` once that open output is
available. Neither `interval` nor `line_irreducible` is needed. The single-cell interface needs only a
unitary on `H` with the conjugation identity on the enlarged cell, since `ι` is defined on all `B(H)`.
The transporter commutes with each full middle algebra since both actions there are the identity.
On `ℂ³` take a point algebra `ℂp + ℂ(1-p)` with rank-one `p`, and scalars off the point.
The flip localises in arcs containing the point, but fails transportability to an arc missing it:
intertwining there would conjugate the rank-two projection `1-p` to the rank-one projection `p`.

**Local rigidity.** With separability, proper infiniteness and the duality and additivity hypotheses of
Appendix B, the derivation is as follows. `klm-complete-rationality` supplies Definition 8, including bounded
line duality. `klm-modular-pct` supplies (4) and half-line duality for (21). The directed union
of bounded local algebras is a *-algebra and the compatible contractive maps extend to its norm closure.
Each single criterion unitary agrees on all the generators of its complementary C*-algebra, hence
implements the DHR criterion there. Then `klm-dhr-line-restriction` (Proposition 50) extends this very
representation to a locally normal, localizable circle family by normal extension across the chart cut.
Corollary 51 identifies the sector and generated von Neumann algebra. Circle extension enters
the disintegration route of Appendix C, whereas `klm-sector-decomposition` (Corollary 39) already
takes the DHR line representation as input. Corollary 59 and Lemma 13/Corollary 14 handle the type I
reduction, and Theorem 33/Proposition 36 rule out irreducibles of infinite statistical dimension.
Multiplicity is the number of copies of a summand, which can be countably infinite on a separable space.
Take one nonzero irreducible summand and compose its inclusion with the unitary identification of its
transportable localised representative `ρ` from `klm-dhr-line-restriction`, giving `S`. The truth
`klm-pct-sector-conjugates` gives the reflected conjugate and an isometry in `(id, ρη)`.
Use `klm-dhr-charge-transportability` to place the conjugate in each `C`. Transporting by `u` replaces
the isometry by `ρ(u)R`, with `u` in a bounded hull algebra. The remaining bridges are the directed-union
completion, normality versus bounded SOT, the local range and restriction arguments above, and
conversion of unitary equivalence and summand inclusion to the displayed isometry equations.
These are absent as separate blessed entries. This derivation takes complete rationality, (4) and
the Appendix B hypotheses as given. KLM Proposition 15 supplies separability in that setting.

L38 §3, equation (3), and its review give local normality on all circle arcs before taking a vacuum slice.
L76 §3 and L62 §2 use `type-iii-normal-representation-equivalence` on the single circle complement of
each bounded arc. The finite tensor power is nonzero and separable, and every bounded disjoint arc
lies in that complement, even with endpoint contact. This gives exactly one criterion unitary per arc.
For `single-cell-transport` take its `ρ` to be `η`, use localisedness in the chosen core, and transport
off the enlarged cell for `huK`. Strong additivity, the copy map and the three chart conditions on
`λ` are separate premises. For `vacuum-from-conjugate` take `𝒜` to be the bounded local union.
`localised_mapsTo` gives `hη`. Single-cell transport gives `hTlam` and unitary preservation gives `hT`.
The conclusion supplies `hSlam`, `hRρ`, `hS` and `hR` exactly. The required order is `ρ (η a)`.
One `ρ,S` works for every core, and both `η,R` may depend on the core. The last circle extension of
the vacuum intertwiner is a separate use of normality and generation, as in L76 §3.

For a non-example, take `H = ℓ²(X)`, with `X` the finite subsets of the rational chart points.
Let `A(J)` be all bounded diagonal functions of `x ∩ J`. Represent it on the subspace indexed by
sets of square cardinality. The compression is normal. For each bounded `I`, fixing the subset
outside `I` leaves countably infinite fibres in both index sets, giving the criterion unitary.
If `ρ` were localised in `I` with a summand isometry, apply `S` to basis elements with empty inside
pattern. By `endo`, their images have one fixed inside pattern (the joint character of `A(I)`
selected by `S e_∅`). Locality of `ρ` fixes all coordinates outside the closure. The two endpoints can
add at most two sites. Choose the exterior cardinality so that all three possible sizes miss the squares.
The image must vanish, contradicting isometry. The paper derivation gives rigidity in the stated KLM class.

## Not checked

No project build, formalisation of the literature chain, or proof of the open consumer interfaces.
The audit takes the stated KLM results as blessed and does not re-prove the disintegration theorem.
