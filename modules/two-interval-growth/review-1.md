# Review 1 of two-interval-growth

Reviewer: Claude Opus 5.6 (independent, without the prover's context). Prover: Claude Opus 5.6 (xhigh). 2026-12-22.

Verdict: ACCEPT

No blocker, no major. `expectation-basis.unique` was taken as its interface states it.

## Findings

1. **minor**, step ⟨1⟩2 and `module.toml`. The parenthesis "In Lean: `exists_eq_ofTurnIoo` and `closure_ofTurnIoo`" names a theorem of
   another module: `ProperArc.exists_eq_ofTurnIoo` is `arc-lifts.exists_turn_arc` (`lean/CftAnyons/Results/Nets/ArcLifts.lean:41`), which is
   not a declared input. If the Lean file imports it, `db.py check` fails; `ArcGeneration.lean` imports it privately, so it is not
   available through that input either. Repair: add the module input `arc-lifts.exists_turn_arc` and the definition input `turn-arc` before
   acceptance, and cite them in ⟨1⟩2. The rotation argument in the text is correct by itself and needs neither, but the turn arc is the
   shorter way in Lean: the closure of the turn arc (a,b) is the image of [a,b], so F is contained in the image of {a,b}.
2. **nit**, step ⟨1⟩1. "The definition of a von Neumann algebra" is used without `\dref{von-neumann-algebra}`, and the definition is not an
   input. Add both.
3. **nit**, step ⟨1⟩10. The claim names only inner continuity. The proof also uses Haag duality and strong additivity. They are standing
   assumptions of the statement, but as a separate Lean lemma it needs all three.

## Checked

**Outputs**

- `localise`: true as typed, and the TeX agrees with the Lean type. All steps were re-derived, including P₁ = P, one or two common end points,
  Q or Q₁ containing ∞ or ending at ∞, and P₁ in the interior of P. No inner continuity is needed.
- `irreducible`: true as typed, and the TeX agrees. No condition on the arcs is needed: they may overlap, be equal, be unbounded or cover the
  circle up to finitely many points.
- `growth`: true as typed, and the TeX agrees (E₁ is `E'` in Lean). Checked for I = J, C = D, both, and D to the left of J. The conclusions
  use E and E' only on the two dual algebras, where the hypotheses speak about them.

**Points examined most closely**

1. *Step 7.* An arc K ⊆ P₁′ that misses F = cl P ∖ P lies in P′ or in P, because P and P′ are disjoint and open and K is connected. In P′, locality
   puts A(K) in A(P)′, also when K meets Q. In P, K is disjoint from P₁, so the hypothesis on x applies, and c ⊗ 1 = WcW* because c ∈ A(P).
   For P₁ = P the second case is empty. A common end point is not in P₁′. F is finite also for arcs through ∞, by the rotation in step 2.
   `arc-generation.generated` allows any finite F and any proper arc, with no condition on the end points, so step 4 is exactly its use with
   K' = P₁′. The commutation theorem is applied to A(P₁)′ and A(Q₁)′, in the right direction.
2. *Step 5.* The four identities for l_η and r_η, and that the compressions l_η* Z l_η′ determine Z. So {c : c ⊗ 1 commutes with Y} is a
   commutant, as step 4 requires.
3. *Step 10.* An x in the dual commutes with A((p,q)) for all (p,q) disjoint from (a,d). By `line_dual` for (a,d) these generate A((a,d))′,
   which is A(G) by Haag duality. So nothing about the two rays or about ∞ is left to prove here. Conversely the cases "q ≤ a or b ≤ p" and
   "q ≤ c or d ≤ p" give q ≤ a, or d ≤ p, or b ≤ p < q ≤ c, and nothing else. In the first two K is open and misses (a,d), so K ⊆ G.
4. *Step 12.* With a₁ ≤ a < b ≤ b₁ < c₁ ≤ c < d ≤ d₁: an arc in (b,c) that misses (b₁,c₁) lies in (b,b₁) or in (c₁,c). An arc in G that misses G₁
   lies in the closed set [a₁,d₁], so it is bounded, and it misses (a,d), so it lies in (a₁,a) or in (d,d₁). All four intervals are in J off I or
   in D off C, so K ∈ R. If one of them is empty, no arc arises. The closures of (b,c) and G are disjoint because a < b and c < d are
   strict. The exchange of the two pairs in ⟨2⟩2 changes neither the dual algebras nor R.
5. *Step 13.* E₁ restricted to the small dual has its values in the small algebra by `localise` for I ⊆ J, C ⊆ D. All nine fields of
   `IsNormalExpectation` were checked for the restriction; normality passes to a subset (`IsNormalOn.mono`). The hypothesis `hirr` of `unique` is
   the output `irreducible`.
6. *Steps 15 to 19.* f maps the ball of radius r through the ball of radius ‖m‖r of the dual algebra, where E₁ is strongly continuous; this is
   what `normal-map` says, and no more is used. V is a linear subspace, and norm limits stay in it because a convergent sequence is bounded.
   B is closed under sums, scalars, products and adjoints, contains 1 and is norm closed; B ⊆ V since 1 ∈ V. That B contains the small dual
   uses E(m*zm) for zm in the small dual, where E₁ = E, and the right bimodule property over the large algebra. That it contains A(K) uses
   km = mk, ku in the large algebra and E₁(m*m) = 1. By step 12, B′ lies in the commutant of the large dual, so the large dual lies in B″.
   Kaplansky is applied to a norm-closed unital *-subalgebra, a self-adjoint contraction and finitely many vectors, as its interface
   requires. The approximants lie in the unit ball of the large dual, so the continuity of f applies. The reduction to self-adjoint contractions is
   right.

**Attempts to break the statements**

- dim H = 1: every algebra is ℂ and all three outputs hold. H = 0 is excluded by the unit vacuum. Finite dim H > 1 is excluded by the
  spatial split, since H and H ⊗ H would have different dimensions.
- I = J and C = D: R is empty, step 12 is the statement y ∈ Â(I,C)′, and `growth` reduces to `unique`.
- If the two inclusions are equalities, E and E₁ are the identity on the dual algebras, and any basis is a unitary of the algebra, which
  remains a basis for E₁.
- m, x, E(x) or E₁(x) outside the algebras: every argument of E and E₁ in the proof lies in the algebra on which the hypotheses hold.

**Inputs.** The types of `generated`, `irreducible_net`, `line_dual`, `line_irreducible` and `tensor_commutant` were compared with the Lean
declarations, and those of `unique` and `kaplansky` with the interfaces of their modules. All are used with their hypotheses met. Nothing was built.
