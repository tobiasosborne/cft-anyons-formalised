# Review 1 of rigidity-from-finite-index

Reviewer: Claude Opus 5.6 (independent, without the prover's context). Prover: Claude Opus 5.6 (xhigh). 2026-12-22.

Verdict: ACCEPT

No blocker, no major, no minor. `decoupled-representation.localised` is taken as its interface states it; the theorem stands or falls with it.

## Findings

1. **nit**, `notes` of `module.toml`. "Neither its author nor its reviewer found the statement in the literature" will be read as a statement of
   this review. I made no search. The search was that of `modules/bridge-rigid/review-1.md`, which calls itself limited. Say "the review of the
   design found no source, after a limited search". In the same note "no property of the vacuum" should be "of the vacuum only that it is a unit
   vector", as in the remark after the proof; ⟨1⟩9 needs that much.
2. **nit**, inputs. `unitary` is declared and not cited. Cite it in ⟨1⟩6 or drop it.
3. **nit**, for the Lean prover. ⟨1⟩8 is already in the library: `IsLocalisedIn.comp` gives both composites, and `.rep.mono` restricts them to
   `{M}`. ⟨1⟩2 is worth a lemma of its own, for an arbitrary `σ` on one arc.

## Checked

**Statement.** The TeX and the Lean type agree. `HasChargeCancellation` asks for `ρ(η(a))T = Ta` on the bounded arcs, `T*T = 1`, `η` transportable
and localised in some bounded arc that may depend on `ρ`. ⟨1⟩11 gives this order, with `C` to the right of `I`. All eight module inputs are
literally the output types of their modules (compared by script).

**The five points of the brief.**

- *⟨1⟩2.* `P` commutes with `σ(a)` on the arcs that miss `F`: this uses the relation for `a` and for `a*`, and `σ(a*) = σ(a)*`, which holds as
  `A(K) ⊆ A(J)`. `off_finite` is applied twice, to `σ` and `SσS*` and to `τ` and `id`. All four are unital, linear, multiplicative,
  adjoint-preserving and normal on `A(J)`. `τ` is multiplicative only because `P` commutes with all of `σ(A(J))`, and that is proved before
  `τ` is used. No circle.
- *⟨1⟩6.* `twoArcDual` asks for commutation with `A(K)` for bounded `K` disjoint from `I` and from `C`, and exactly this is shown. `u ρ(a) = a u`
  on `A(I)` needs `I` bounded and disjoint from `C`. `γ` has the whole dual algebra as domain, so `γ(u)` is defined. It is unitary because
  `u*` and `uu* = 1` lie there too.
- *⟨1⟩9.* `u`, `a`, `ρ(a)` all lie in the dual algebra for `a ∈ A(I)`, so `γ(u)γ(ρ(a)) = γ(a)γ(u)`. I recomputed both cases. On `A(I)` the step
  `γ(a)w = wa` needs `a` in the smaller algebra, which holds. For `y ∈ A(K)` with `K` disjoint from `I`, `γ(u)*w` lies in `A(I) ∨ A(C)`, and
  `W(A(I) ∨ A(C))W*` commutes with `y ⊗ 1` whether or not `K` meets `C`, because `A(C)` goes to the second factor. The value `y ⊗ 1` of
  `ZηZ*` on such `K` is what the input states, for every bounded `K` disjoint from `I`. The passage to all bounded arcs cuts only at the two
  end points of `I`; an arc that misses them lies in `I` or is disjoint from it.
- *⟨1⟩10.* On an arc that contains `I` and `C` the two composites are compared as normal representations of `A(M)`, and only the pieces between
  the four end points matter. On a piece in `I` the operator `ρ(a)` lies in `A(I)`, not in `A(K)`; the proof uses the first.
- *⟨1⟩1 and multiplicities.* If one arc algebra is scalar, all are, and `η = id`, `T = 1` works since `ρ` is linear and unital on each bounded
  arc. The other case is the exact negation, which is the hypothesis `hA` of the inputs. No step decomposes `ρ` or counts multiplicities:
  only `u` and the range of `ρ` on `A(I)` enter.

**Hypotheses of the inputs.** `I` and `C` are bounded with disjoint closures, so finite index and the spatial split apply. The isometries lie in
`A(I) ⊆ A(I) ∨ A(C)`. `a₀ < b₀ < b₀+1 < b₀+2`. `W`, `E`, `m` are the same in ⟨1⟩4 and in ⟨1⟩7.

**Is the theorem plausible?** Yes, from what I know of the literature, quoted from memory and not looked up now.

- Under the hypotheses of Kawahigashi, Longo and Müger the canonical endomorphism of the two-interval inclusion restricts to
  `⊕ ρᵢ ⊗ ρ̄ᵢ`. After decoupling, `η` is the sum of all sectors, each with infinite multiplicity. It contains a conjugate of every irreducible
  sector, so one `η` for all `ρ` is what one expects, and separable representations are sums of the same finite set of sectors. This covers
  reducible `ρ`.
- Index one: `E = id`, `m = w = 1`, `γ = id`, `η(a) = Z*(a ⊗ 1)Z`. The theorem then says that every transportable `ρ` contains the vacuum. That is the known
  absence of sectors at index one. I checked the formula for `T` directly in this case.
- The `U(1)`-current net has no charge cancellation, but its index is infinite, so it is no counterexample. Virasoro nets with `c > 1` are not
  strongly additive.
- New against the literature is that neither modular PCT nor positive energy is assumed. The proof really does without them. The strength lies in
  `decoupled-representation`: the existence of the representation that is `y ⊗ 1` off `I` and its transportability.
