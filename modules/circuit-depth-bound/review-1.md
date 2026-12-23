# Review 1 of circuit-depth-bound
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at c9b8e3b2, with the source at a4781da. The three statements are true and not trivial, and the argument is
complete. Enter 1 to 3 before `db.py accept`. The findings on `arc-circuit` and `arc-product-state` are in the review of
`correlation-length-bound`.

## Findings

1. **minor**, title, notes, what is not claimed: a physicist reads "not made by shallow circuits" as a statement on all
   circuits. Here every gate lies in the algebra O_k(K) of a short arc. On the rings of L94 these are natural families, on
   the Ising ring even operators, so only circuits that respect this symmetry are treated. There are also no
   ancilla sites and no measurements, and the initial state has no correlations at all, also between adjacent arcs.
   *Repair*: add to the notes "The gates lie in the algebras of the arcs. For rings with a symmetry or a fusion category these
   are symmetric gates. Other gates are covered only if the theorem is applied to a larger algebra that contains them, with
   isotony and locality and an extension of the state; the representatives stay the same. Ancilla sites, measurements and
   initial states with short-range correlations are not treated." Put the first sentence into `depth` too. The title could
   say "from product states".
2. **minor**, step <2>2 of <1>3: "as in the proof of `correlation-length-bound.length`" cites a proof. No output of that
   module says it, and a Lean file cannot import it.
   *Repair*: write the four inequalities here: with η = (δ′-δ)/2 > 0, b′+δ = b+δ′-η ≤ c-η = c′, d′+δ ≤ a′+1, and both arcs are
   shorter than 1-2δ′+2η < 1. In Lean, one public lemma next to `IsSeparatedBy` that gives I′ and J′ with their
   coordinates serves both modules.
3. **minor**, notes, "The ultralocal net is not checked": see finding 1 of `product-correlations`. The sentence that `rings`
   applies to the fermion net (finding 4 of `correlation-length-bound`) belongs here too.
4. **nit**, `depth`: for M_k = 0 the length ρ/M_k has no meaning in the text, and in Lean it is 0. The claim is 0 ≤ 2ρD then. Say
   "for M_k = 0 nothing is claimed".
5. **nit**, `depth` and `rings` allow δ ≤ 0, where the claim is empty. "Let 0 < δ < δ′" in the text would be easier to read. The
   Lean type may stay as it is.
6. **nit**, step <2>3 of <1>1, last sentence: shorter is d ≤ c + w < t + w < b + w, since c < t.

## Checked

- **Against the source.** V2′ has D ≥ (δ2^m - 1)/(2ρ), here 2ρD ≥ δM for δ below the separation. The direction of the circuit is
  that of the source: ω = ϖ∘Ad W* means ω(x) = ϖ(W*xW).
- **light_cone.** For W = V₁⋯V_m the innermost conjugation is by V₁, as the induction says. In one layer the gates commute, so
  those disjoint from the arc can be moved to the left and cancel. The induction applies <1>1 to the arc
  (a-(i-1)w, b+(i-1)w), and its hypothesis is a - iw > b + iw - 1, which follows from w ≥ 0, i ≤ D and the
  hypothesis on D. A gate that meets the arc in another turn is handled by the integer shift. Numerically, on 8 qubits with
  two layers of random gates on two sites, W*Z₃W has support on the sites 1 to 4, inside the allowed 3 ± 4.
- **depth.** 2s < δ gives disjoint arcs, and each is proper because the other arc and both gaps lie in its complement. I
  checked this by hand and with random rational arcs, together with the arcs of `length`. WW* = 1 is used in <2>4 and holds,
  since W is a product of unitaries. The factorisation is applied to arcs whose gaps are positive.
- **Order of quantifiers.** The index is fixed by the representatives before D, ρ, W and ϖ, in the text and in Lean.
- **Small cases.** D = 0, ρ = 0 or only empty layers give W = 1. Then ω_k = ϖ has no covariance, and the claim δM_k ≤ 0 says
  that this cannot happen for large k if M_k > 0. ϖ = 0 is excluded in the same way. For ρ ≥ M_k and D ≥ 1 the claim is
  true without content. For the trivial net the theorem says nothing, as it must, because W = 1 and product states would
  refute it. The cat state satisfies the hypotheses, and it is known to need a depth of the order M.
- **rings.** `LatticeVacuumModel.loc` has star subalgebras, isotony and locality as fields, and nothing else is used. Product
  functions exist on these rings, for example the vector state of the empty configuration.
- **Interface against Lean.** The types and statements agree word for word (script). I ran no Lean; the source files were read as text.
