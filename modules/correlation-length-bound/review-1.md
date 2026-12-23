# Review 1 of correlation-length-bound
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at c9b8e3b2, with the source at a4781da. All five statements are true, and none holds for a trivial reason. Every
step is right, up to nit 6. The findings concern what a reader takes from the text, and two sentences of the notes that
are not correct. Enter 1 to 4 and those on the definitions before `db.py accept`.

## Findings

1. **minor**, title and `length`: "correlation length" is read as the decay of the two-point functions of operators on a
   few sites. The theorem is about operators on whole arcs, whose size grows with M. The notes say so, the statement
   does not.
   *Repair*: add to `length`, before "Nothing is said on a gap": "The decay is that of operators on whole arcs, whose
   number of sites grows with $M_k$. A state whose operators on boundedly many sites have a short correlation length
   is not excluded."
2. **minor**, notes, last sentence: "Only vacuum-representatives has to be proved for" the critical Ising ring is not
   correct. The two hypotheses on the net are needed too. `product-correlations.fermion` has them for one branch,
   MajSp(I) in ℓ²(ℕ), and the limit of the ring is the even algebra of the two-branch space (`two-branch-space`).
   *Repair*: "Also needed are the two hypotheses on the net of two branches. Cyclicity is `even-algebra-rules.cyclic`,
   because the complex span of the two-branch space of an arc is dense. For three real-orthonormal f, g, h in that space
   at least one of the generators c(f)c(g), c(f)c(h) is not scalar. M counts the 4r Majorana sites, twice the number of
   Ising spins."
3. **minor**, notes, what is not claimed: the goal is called "a conformal vacuum forces criticality". The theorem gives
   less, because its hypotheses are met by the cat state (|0…0⟩+|1…1⟩)/√2 of an ordered phase, with the net A(I) =
   diagonal matrices on ℂ² for every I and Ω = (1,1)/√2.
   *Repair*: "The conclusion is not criticality: long-range order has it too. Nothing is said on power laws, on a central
   charge or on uniqueness of the ground state."
4. **minor**, notes, "The ultralocal net is not checked": it fails the first hypothesis, see finding 1 of
   `product-correlations`. The notes also do not say that `rings` is not empty.
   *Repair*: the sentence given there, and "The even part of the real free fermion is a completely rational vacuum net
   (majorana-completely-rational.realised), so by uniform-inverse-completely-rational it has a lattice vacuum model on
   every unit site, and rings applies to it for any two arcs with disjoint closures."
5. **nit**, `length`, on the constants: c₀ and the first index also depend on δ and δ′, through the arcs I′ and J′. In the
   proof c₀ does not depend on p, and the first index depends neither on C nor on p.
6. **nit**, step <2>4: the norms ‖x_k‖‖y_k‖ may be replaced by B² only after C > 0 is known. First conclude from
   0 < |γ|/2 ≤ C(1+M_k)^p e^{-M_kδ/ξ}‖x_k‖‖y_k‖ that C > 0, then enlarge.
7. **nit**, notes, "the unscaled Hamiltonians and their terms are not bounded": each is bounded. Say "not bounded
   uniformly in k".
8. **nit**, Lean docstring of `not_hasCorrelationDecay`: "no length is a correlation length of all states" is weaker than
   the theorem. Say "a fixed length is a correlation length of only finitely many of them" for κ = ℕ, or "of no state
   far enough along l".

## The five definitions

**separated-arcs: ACCEPT.** For r ≥ 0 it says exactly that the arcs are disjoint with both gaps at least r. Every pair of
disjoint proper arcs is separated by the smaller of its two gaps. It is symmetric, by the shift the note names. If r > 0
both arcs are shorter than 1 - 2r, so r < 1/2.
- **nit**, notes: "For negative r … the definition is not used", but `circuit-depth-bound.depth` admits δ′ ≤ 0. The claim is
  trivial then. Say "is of no interest".

**correlation-decay: ACCEPT.** The Lean text is the statement. The implication from (H5) has the right direction, for
C, p ≥ 0 and linear ω. The property is neither always true nor never: product states have it for every ξ > 0 with C = 0,
and every state on a ring has it with ξ = M/2c and C = 2e^c, because r < 1/2. So a length of the order M is always
allowed, and for p = 0 the bound of `length` has the best possible order.
- **minor**, notes, the comparison of sites and turns is assigned to the wrong case. Let two arcs be separated by r turns.
  For sites as points the positions differ by more than Mr, and more than Mr - 1 sites lie in between. For cells rounded
  inward, as in `lattice-arc`, at least Mr sites lie in between, so nothing is lost for L94. Only outward rounding is
  worse, more than Mr - 2. Also e^{1/ξ} is not bounded for ξ → 0.
  *Repair*: "If only the sites in between are counted, their number is at least Mr for cells rounded inward (lattice-arc)
  and more than Mr - 1 for points. In the second case replace ξ by max(ξ,1) first; then C changes by at most the factor e."
- **nit**: the Lean docstring asks p ≥ 0 and leaves out C ≥ 0. The note should say that ω is linear in the comparison, since
  (H5) speaks of contractions.
- **nit**: for ξ = 0 Lean reads Mr/ξ as 0. The theorems have ξ > 0. One clause in the note is enough.

**vacuum-representatives: ACCEPT.** It is the right hypothesis. It is strong enough: the proofs use one pair of disjoint
arcs. It is satisfied where it should be:
- *L94*: from `local-representatives`, the scaling limit and the convergence of the ground vectors, output `ground_states`.
- *The critical Ising ring*: `majorana-ring-net.limits` (open) gives A_r in the even algebra of the sites in I with norm at
  most 2‖T‖ and V_rA_rV_r* → T strongly, also for the adjoints. With V_rω_r = ω the three limits follow at once, even with
  I′ = I.
- *The source*: see the finding.

- **minor**, notes: two sentences are missing. (a) "Every vacuum scaling limit whose tower represents the net has it for its
  ground states" needs self-adjoint h_k, a heat of the vacuum and surjective π_k, as `ground_states` says. (b) The notes do not
  say how the hypothesis relates to that of the source, and the module carries the row V2.
  *Repair* for (b): "For one local inductive system on the circle with ω_m∘α → ω and A(I) the von Neumann algebra
  generated by π_ω(𝔄(I)), it holds: by Kaplansky there are a_n in the local algebra with ‖a_n‖ ≤ ‖a‖, a_nΩ → aΩ and
  a_n*Ω → a*Ω, and a diagonal sequence of their images represents a. So (H1) and (H2) imply it on the circle. The source
  has intervals of a line."
- **nit**: "then it holds always" for the trivial filter needs non-empty 𝔄_k. For the normed rings of the theorems this is so.
- **nit**: the representative of a may depend on b, and the arcs may overlap. The first makes the hypothesis weaker, the second
  stronger than the proofs need. Both are fine, and one sentence would save the next reader the question.

**arc-circuit: ACCEPT.** Order of the layers, empty layers, m < D and w = ρ/M are right, for cells and for points. For w ≤ 0
or D = 0 the only circuit is 1.
- **minor**, notes: gates lie in the algebras 𝔄(K), so they respect the symmetry that these algebras respect. See finding 1
  of `circuit-depth-bound`.

**arc-product-state: ACCEPT.** On the rings of L94 it is satisfied, for example by the vector state of the empty
configuration on a site that contains the unit.
- **nit**, notes: the function 0 satisfies it too, and ω(1) = 1 is not asked. This does no harm: ω_k = 0 has no covariance.

## Checked

- **Against the source.** Theorem V2 has (δ2^m - 1)/(c₀ + d m log 2), here it is δM/(c₀ + p log(1+M)) for every δ below the
  separation. The -1 disappears for the reason given in the notes. "For all large k" covers "along a subsequence", because c₀
  is chosen before k and ξ. The hypotheses differ on purpose, and the notes say so.
- **length.** I derived the bound independently. M_k = 0 gives 0 ≤ ξc₀. For C ≤ 0 the decay is impossible for the chosen
  pair. For p < 0 the right side can become negative, and then the statement says that no ξ is possible; the proof covers
  it. c₀ hides nothing: it is fixed before k, so the bound has content as soon as M_k → ∞.
- **The remark on the trivial net.** Product states with C = 0 satisfy the decay for every ξ > 0, so the conclusion fails for
  M_k ≥ 1. The remark is right.
- **The example after V2 in the source.** The claim in `correlation-decay` that V2 is false with a bound for bounded supports
  is right, also in our setting, where the source gives only the covariance. Let K₁, K₂ be disjoint closed arcs, P₁, P₂
  the parities of their sites, and the state uniform on P₁ = P₂. On ℂ² put A(I) = diagonal matrices if I contains K₁ or
  K₂, scalars otherwise, and Ω = (1,1)/√2. This is a net on the circle with both hypotheses, and α + βP_i represents
  α + βZ with exact expectations. By enumeration for M = 12 and blocks of three sites, every product of at most three
  spins has expectation 0, while P₁P₂ has 1. The theorem holds for it, because P₁ and P₂ refute our decay.
- **Arcs.** Step <2>2 by hand and with 2·10⁵ random rational arcs: I′, J′ are proper, contain the closures and are separated
  by δ. Distances of sites and turns by enumeration for M ≤ 14: the minimum of (sites in between) - Mr is 0 for cells
  rounded inward and -6/7 for points. Two disjoint arcs never held more than M sites.
- **vectors, ground_states.** The phase drops out, σ_k is a contraction because 𝔄_k is a C*-algebra, and the product needs the
  adjoints of x_k only, which `scaling-limit-products.representatives` gives. The vectors ψ_k need not be units.
  `scaling-limit-vacuum.vacuum` (iii) asks for exactly the hypotheses listed. The adjoint is on the correct side, so the limit
  is ⟨Ω, abΩ⟩ and not ⟨Ω, baΩ⟩.
- **unbounded, rings.** δ/2 < δ is used correctly. The hypotheses of `rings` are fields of `lattice-realisation` or of the net,
  except the two on the net, which stay visible.
- **Interface against Lean.** All types, statements and the five Lean forms agree word for word (script). I ran no Lean; the source files were read as text. The inputs outside
  this group are verified, and their types are unchanged.
