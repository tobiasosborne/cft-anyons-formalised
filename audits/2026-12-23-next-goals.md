# What to prove next: study of 2026-12-23

By *law* (Claude Opus 5.6) with two readers (Opus 5.6, high), for the advisor. Upstream HEAD ef53f4f. No Lean was tried. Line counts and "one day" are guesses, set against files in the library.
Besides theorem T and `majorana-diffeo-covariance`, which are in flight.

**What I checked myself.** L83 with its review, line by line on paper; L78 §§1–4 with its review; the notes of F5 and V2; the two short proofs of goal 6. **Taken from the readers without a second look:** V2 in our setting, L3, A19, A20, and the rejected rows, most of which were read only in the register.

Second version, 09:40: two candidates of the advisor (the bridge from the textbook definition, transfer theorems) added and everything ranked again. Their arguments are mine, on paper, read by nobody else.

## Ranking

| | Goal | Upstream | New modules | Lean lines | One day? |
|---|---|---|---|---|---|
| 1 | **The headline theorem for conformal nets in the usual definition.** One theorem of the literature stays as a hypothesis | no row of its own; it is the reading of L94 §1 | 6 | 1500 | yes, one orchestrator |
| 2 | **From a lattice model to a net.** A local interaction with one bounded heat trace has a subsequence whose limit is a local net with positive energy and finite propagation | L83, L78 §3 | 7 | 2300 | yes, one orchestrator |
| 3 | **The critical Ising ring converges to its free-fermion net.** Fixed nearest-neighbour chain, no design | F5 in part, shorter route | 6 | 2200 | yes, one orchestrator |
| 4 | **Infinitely many examples.** The even part of n real fermions, for every n ≥ 1; then products of nets, and with them a real example of the full case | **no reviewed row** | 4 + 6 | 1000 + 1700 | first half yes, products tight |
| 5 | **A conformal vacuum forces criticality.** Correlation length at least c·M/log M, circuit depth at least c·M | V2, V2′ | 3 | 500 | half a day |
| 6 | **Index and number of sectors.** At most µ disjoint sectors; µ = 4 for the even fermion | **no reviewed row** | 5 | 900–1400 | yes, one orchestrator |
| 7 | **The sectors of an anyon ring are the simple objects of the Drinfeld centre** | L3 | 5 | 1700 | tight |
| 8 | **Any spin Hamiltonian from static nearest-neighbour terms** | A19, A20 | 5 | 2000 | yes; its use for L94 (A21, A22) a second day |

**Recommendation.** Goal 1 first: it is cheap, it belongs to the north star, and it answers the question of Tobias. Beside it 2 and 3, which belong together. L94 designs a lattice model for a given net, and its interaction is computed from the answer. Goal 2 is the other direction, goal 3 is a real model that nobody designed.
Goal 5 goes to whoever is free first. The fourth orchestrator takes 4. If only reviewed rows count, 4 and 6 drop out and 7 takes their place.

## 1. The headline theorem for conformal nets in the usual definition

**Statement.** Let A be a `local-mobius-net` on a separable space whose vacuum is the only invariant vector. Let it be diffeomorphism covariant: unitaries U(g) for the smooth orientation-preserving diffeomorphisms, multiplicative up to phases, continuous up to phases, extending the Möbius representation up to phases, with U(g)A(I)U(g)* = A(gI),
and U(g) commuting with A(I′) if g is the identity on I′. Let A be split and strongly additive, and let one pair of bounded arcs with disjoint closures have finite index. Let Tr e^{−tL₀} < ∞ for every t > 0. Then A with its rotations and X = e^{−L₀} satisfies `completely-rational-vacuum-net`, so L94 and later T apply to it.

**Field by field.**

| Field | From | Lean |
|---|---|---|
| `rotation` | Möbius covariance | immediate (`LocalMobiusNet.rotation_covariance`) |
| `dynamics` | X = e^{−L₀} from the weight spaces of the rotations; the fixed vectors of X are the rotation-invariant vectors; these are Möbius invariant by the lemma below | provable, two modules |
| `haag` | Bisognano–Wichmann and Haag duality on the circle | **explicit hypothesis**, the blessed truth `mobius-net-modular-structure` |
| `additive` | part of complete rationality as KLM define it. It would also follow from finite index by the blessed `split-net-finite-uncountable-dichotomy` | hypothesis on the net |
| `split` | part of complete rationality. It would also follow from trace class (`trace-class-implies-split`) or from diffeomorphism covariance (`conformal-net-automatic-split`), both blessed | hypothesis on the net |
| `implementers` | covariance and products are given. U(g) ∈ A(I): it commutes with A(I′), then Haag duality | provable, short |
| continuity in `implementers` | continuity in the C^∞ topology along smooth families, derived in `audits/2026-12-22-hypotheses-on-a-known-net.md` §7 | provable, elementary |
| `index` for all pairs | one pair moves to every other by a diffeomorphism, with the same constant | provable; KLM have it as Proposition 5 |

So exactly one theorem of the literature remains. I would not try to prove it. `half-line-reflection` is only its algebraic half; the rest needs the unbounded modular operator, Borchers' theorem and Takesaki's theorem on invariant subalgebras, and none of them is in Mathlib.
Two corollaries can drop `split` or `additive` from the hypotheses, each at the price of its blessed truth.

**The lemma: a rotation-invariant vector is Möbius invariant.** Let ξ be rotation invariant, φ(g) = ⟨ξ, U(g)ξ⟩ and a a dilation. The function θ ↦ φ(a⁻¹ rot(θ) a⁻¹) has only frequencies of one sign, by positive energy. It is even: φ is invariant under rotations on both sides, and a real 2×2 matrix and its transpose differ by rotations on both sides.
So it is constant. At θ = π it is φ(rot(π)) = ‖ξ‖², because rot(π) conjugates a into its inverse. At θ = 0 it is φ(a⁻²). Hence U(a²)ξ = ξ for every dilation, and rotations and dilations generate the group. ∎ No Lie algebra and no unbounded operator.

**Modules.** `rotation-weights` (H is the sum of the weight spaces, X = e^{−L₀}) 300, `rotation-invariant-vector` 200, `four-point-diffeo` 200, `index-from-one-pair` 200 (also gives `split-from-one-pair`), `smooth-family-continuity` 250, `conformal-net-hypotheses` with the definition of a conformal net 300.
**Upstream.** No row states this passage. It is what "completely rational CFT" means in the reviewed headline of L94. I would treat it like our earlier bridges and review it as usual.
**Dependence.** The definition of diffeomorphism covariance is part of the plan of `majorana-diffeo-covariance`. Both must use one definition, and the version here, with commutation instead of membership in A(I), is the one of the literature. **With that module the real fermion becomes the first instance.**
**Risk.** Low. The work is in the wording of the definition; it needs a review of its own.

**When does the theorem then apply to all known rational nets?** As soon as the literature proves complete rationality and trace-class heat for the net; nothing else has to be checked. For c < 1 this is the blessed truth `virasoro-net-completely-rational`. For WZW nets, lattices, orbifolds and c = 24 we have **no** truth, and I opened no source for this study.
A list with exact locators is a reader's task of a few hours, on paper, and worth doing the same day. No such net except the fermion is proved in Lean to be completely rational, and WZW or Virasoro nets will not be soon: their construction needs positive-energy representations of loop groups or of the Virasoro algebra.

## 2. From a lattice model to a net (L83)

**Statement.** Let X be a compact metric space. At stage n there are finitely many sites in X, a finite-dimensional space K_n ≠ 0 and unital *-algebras M_n(S) ⊆ B(K_n) for sets S of sites, isotone, commuting for disjoint sets.
H_n = Σ_Z h_Z with h_Z self-adjoint in M_n(Z). With a_n ↓ 0 and constants r, J, g: diam Z ≤ r a_n, ‖h_Z‖ ≤ J/a_n, each Z meets at most g terms (with itself), and log(1 + Σ‖h_Z‖) = o(1/a_n). Put v = 2e·r·g·J.

- (a) *Lieb–Robinson bound.* If ℓ = dist(O, X∖U) > 0 and vT < ℓ, the evolution of a contraction in M_n(O) differs from the evolution with the terms inside U by an error that tends to 0, uniformly in the contraction and in |t| ≤ T.
- (b) *Net.* If the lowest energy is 0 and sup_n Tr e^{−βH_n} < ∞ for one β > 0, then along a subsequence there is a `heat-limit` at every t > β with a limit space H ≠ 0, D ≥ 0 with a ground vector, and a map from the open sets of X to von Neumann
  algebras on H that is isotone, local and inner continuous. A(U) is generated by the full-output limits (`full-output-convergence`) of bounded sequences in M_n(B), B compactly inside U. All weak limits give the same algebra.
- (c) *Finite propagation.* τ_t(A(O)) ⊆ A(U) if v|t| < dist(O, X∖U).
- (d) *Duality.* If M_n({h<s})′ = M_n({h>s}) for a dense countable set of s, for a continuous h on X, then A({h<t}) = A({h>t})′ for all but countably many t.

**Upstream.** `research/local-time-limit.md` at 472349c, review `reviews/local-time-limit.md` (GPT-6.2 Sol): L83.1 to 4 accepted "in the stated scopes", no repair. (d) uses L78.3, `reviews/local-reconstruction.md`, accepted, "no proof step was changed".
81 rows name L83 directly and about 276 rest on it in the end (my count from the column "Depends on"), among them PR1 to PR9. No other open row that I counted tests so much of the direct reconstruction.

**Verified already.** All of L60: `heat-trace`, `thermal-probe-criterion`, `output-words` (products and time translates), `smeared-convergence` (needed for the time average, with the indicator kernel). `strong-density` and `kaplansky-density`; compactness of the unit ball in the weak
operator topology (`ForMathlib/WotCompactBall`). **Literature.** None. A search for "Lieb–Robinson" in our Mathlib and in the library finds nothing.

**Modules.**

| Module | Content | Lines |
|---|---|---|
| `lieb-robinson` | (a), with the definition of a local interaction. Grönwall for the commutators weighted by e^{number of overlaps} instead of the iterated series; same speed v | 400 |
| `heat-selection` | bounded trace at β gives a subsequence with a heat limit at every t > β, by eigenvalues | 400 |
| `collar-representatives` | L83.1: a time average over a width that tends to 0 turns a weak limit into a full-output limit in a collar | 300 |
| `weak-limit-selection` | L83.3 ⟨1⟩2: one subsequence for which every cluster point is a limit | 250 |
| `lattice-limit-net` | (b) and (c), with the definition of the limit algebras | 400 |
| `recoverable-commutant` | L78.3: R(M) = W(M′)′ | 300 |
| `lattice-limit-duality` | (d) | 250 |

The first four are independent and start at once. (a) to (c) are the day's target; (d) is the second step and needs `recoverable-commutant`.

**Risk.** Low for (a) to (c): elementary, and the source is explicit. For `recoverable-commutant` I would not follow the source (block decomposition, two trace-norm estimates) but Kaplansky's argument along the sequence. It worked on paper for the part without self-adjoint
representatives; the self-adjoint part I have only sketched. **This is my own argument and needs a review.**

**What it does not say.** The limit may consist of scalars; it is not identified and not unique; the space may be one-dimensional. The bound on the heat trace is a hypothesis, and for a general anyon chain it is the open problem. The models of L94 do **not** satisfy the hypotheses (the source says so of the sparse constructions).
So the theorem needs an example, and goal 3 is the example. Without it I would not call the result finished.

**What a reader learns.** A machine-checked Lieb–Robinson bound in any dimension, and a clean sentence: finite speed and one bounded partition function are enough for a continuum net with positive energy.

## 3. The critical Ising ring (F5 in part)

**Statement.** Let 4 | n, Majoranas γ_0,…,γ_{n−1} with γ_n = −γ_0 on the even Fock space, H_n = −½ Σ_x (1 + iγ_xγ_{x+1}), and K_n = (n/4π)(H_n − E_n) with E_n = −n/2 − 1/sin(π/n). Then: (a) the spectrum is explicit and lies between (2/π)E and E, label by label.
(b) sup_n Tr e^{−tK_n} < ∞, and the heats converge in trace norm for every t > 0 along all n ∈ 4ℕ to the heat of the even Fock space over a right- and a left-moving branch. (c) For every proper arc I the algebra B(I) of the even fields in I consists of limits of the lattice
algebras of I, and every bounded weak limit from I lies in B(I). (d) B is Haag dual and its arc algebras are not commutative.

**Upstream.** `research/ising-limit.md` at d0661a7, reviewed (GPT-6.3 Astra: "I accept F5 in the stated time-zero and dynamical sense"; the direction of rotation and the arc argument were repaired in review). (a) is F5.1 and (b) the ring half of F5.5 item 2; neither uses the wavelet.
For (c) upstream goes through a wavelet bank. The reader proposes a direct route: sample smooth functions, use ‖c(f)‖ = ‖f‖, and close with duality. I find it convincing on paper. **It is not the reviewed argument, so it gets a normal review.**

**Verified already.** `fock-representation-exists`, `fock-representation-rules`, `even-algebra-rules`, `even-duality`, `majorana-one-particle`, `majorana-heat`, `output-words`. **Literature.** None.

**Modules.** `two-branch-space` 250, `majorana-ring` 350, `majorana-ring-energy` 400, `majorana-ring-heat` 350, `sampled-fields` 350, `majorana-ring-net` 500. The first, second and fifth start at once. A short seventh joins it to goal 2: the ring satisfies the hypotheses of L83, with r = 1 and g = 3.
Optional, 600 lines: the chain is the Temperley–Lieb Hamiltonian on the fusion ring of an Ising category (F4.2).

**Risk.** Signs: the seam, the second branch, the complex structure of the left-moving branch. **Wording.** The limit is the even part of the NS–NS vacuum sector of two Majorana branches, not the Ising conformal field theory: no spin field, no Ramond sector. It is no `lattice-realisation` in the sense of the database, because no unital
maps between ring sizes are constructed.

**What a reader learns.** A translation-invariant nearest-neighbour chain with couplings that do not depend on n converges, with heat, ground state and all local algebras, to the net of a conformal field theory.

## 4. Many examples from one

**What is elementary with our definitions.**

| Construction | Elementary | Not elementary | Verdict |
|---|---|---|---|
| **n real fermions, even part** (directly) | everything. `even-duality`, `even-split`, `even-expectations` and `shale-stinespring` hold for any one-particle space; only the arc subspaces V_I and the diffeomorphisms are tied to one fermion, and they become n-fold direct sums | nothing | **one day** |
| **Tensor product A ⊗ B** | locality, Haag duality and the dual of two arcs (from `tensor-commutation`, verified), strong additivity, split, rotations, heat, implementers (continuity after a local choice of phases) | **index**: the tensor product of two normal expectations and its bound. Our `expectation-basis` gives E(x) = V*π(x)V with a normal homomorphism π; that is a route, not a proof | one day, tight |
| **Fixed points under a finite group** | Haag duality (average over the group and compress to the invariant vectors), rotations, heat | **strong additivity** of the fixed points: a theorem of the literature on subnets of finite index, for which we have no truth. Also split after compression, and the implementers must commute with the group, which has to be assumed | not today |
| **Extensions of finite index** | heat and rotations, if they extend | nearly everything: Q-systems, locality, index | no |

**A correction to the example in your message.** The tensor product of n copies of our net is not the even part of n fermions but a subnet of finite index in it: even in each fermion, not only in total. So the even part of n fermions comes from the direct route, not from the transfer theorem.

**First half.** For every n ≥ 1 the even part of n real fermions satisfies `completely-rational-vacuum-net`, with the constant 1/4 again. In the literature these are the nets of so(n) at level 1; we would neither prove nor claim that. Modules: `majorana-multiplet` (arc subspaces, duality, additivity) 300, `multiplet-diffeos` 250, `multiplet-net` 300,
`multiplet-completely-rational` 150. **A reader learns** that the theorem has infinitely many instances with trace-class heat and non-commuting arc algebras, not one.

**Second half.** Products. The strongest use is A ⊗ A with the second factor reflected: the time-zero net of a full theory. Today the full case of L94 has only the trivial net as an example, and the audit of 2026-12-22, §13, has the paper check. Modules: `tensor-net` 300, `tensor-heat` 250, `tensor-implementers` 300,
`tensor-split` 200, `tensor-expectation` 450, `product-cylinder-net` 200. **Risk:** `tensor-expectation`. For the fermion it can be avoided, because its expectations are finite averages over unitaries.
**Upstream.** No reviewed row; L75 uses products of nets without a proof. Both halves need your exception, as the fermion did.

## 5. A conformal vacuum forces criticality (V2, V2′)

**Statement.** Let lattice states ω_k on rings of M_k → ∞ sites converge, with bounded local representatives, to a net with vacuum Ω. Let I₁, I₂ be arcs with disjoint closures, Ω cyclic for A(I₁), and A(I₂) not scalar. If for infinitely many k the correlations of contractions on a and b sites at distance r are at most
C(1+a+b)^d e^{−r/ξ_k}, then ξ_k ≥ (δM_k − 2)/(c₀ + d log(1+M_k)) for all large such k, with δ > 0 and c₀ independent of k. If ω_k is a product state after a circuit of D_k layers of range ρ, then 2ρD_k ≥ δM_k − 2 for all large k.

**Upstream.** `research/vacuum.md` at the same HEAD, §3, reviewed (Opus 5.5: "Correct. The constants are settled"). Upstream has one inductive system; we have bounded representatives. Same argument, other hypotheses, so review as usual. **Literature.** None.
**Verified already.** The products of representatives (`scaling-limit-products`, `output-words`), the clauses of L94, and the cyclic vacuum of the fermion net (`even-algebra-rules`).
**Modules.** `product-correlations` 80, `correlation-length-bound` 250, `circuit-depth-bound` 200. **Risk.** Small; the light cone of a circuit on arc subalgebras of a fusion ring is not checked.
**What a reader learns.** No lattice approximation of a chiral CFT, ours or another, has bounded correlation length or a ground state of bounded circuit depth.

## 6. Index and number of sectors — needs your exception

**No reviewed row covers this.** W67 and F22 are analogues for other nets and cite Kawahigashi, Longo and Müger for the sectors. For a day "with reviewed rows only" it drops out. I list it because it is the useful first part of `sectors-centre` and with goal 1 it settles your points (b) and (c).

**Statements.** Let the net be rotation covariant, Haag dual, strongly additive and split on a separable space.
- (i) If one pair of bounded arcs with disjoint closures has a normal expectation with E(x) ≥ c·x for x ≥ 0, then at most 1/c transportable localised endomorphisms are pairwise disjoint, also reducible ones and ones of infinite multiplicity.
- (ii) For the even part of the real free fermion the best constant is 1/4 for every pair. So the two-interval index is exactly 4. Verified so far is only the bound with 1/4.
- One pair of arcs is enough for (i), and by `index-from-one-pair` of goal 1 the best constant does not depend on the pair.

**The argument for (i) and (ii),** checked by me on paper. Unitaries u_1,…,u_n in the larger algebra with E(u_i*u_j) = 0 for i ≠ j, and isometries s_i in the smaller one with orthogonal ranges: X = Σ u_i s_i* has XX* = n and c·X*X ≤ E(X*X) = Σ s_i s_i* ≤ 1, so nc ≤ 1. For (i) the u_i are the charge transporters. For (ii) they
are four explicit operators 1, q, z, zq, and the spin-1/16 sector is not needed. (i) is in substance KLM, Lemma 13; no new theorem is claimed.

**Modules.** `index-lower-bound` 100, `sector-intertwiner-slices` 300, `disjoint-sector-bound` 200, `half-parity` 100, `majorana-index-four` 300. New definition: disjoint endomorphisms. (ii) also lifts ruling 7 of `briefs/chiral-example.md` (no value of an index is claimed).
**Risk.** Low. **What a reader learns.** The value of the index of a real chiral net, and that finite index bounds the number of superselection sectors.

**Two warnings from the study.** "The transportable endomorphisms form a rigid tensor category" and "every one is a finite sum of irreducible ones" are **false** as they stand: an infinite multiple of the identity is a counterexample. Our charge cancellation gives one absorbing object, not conjugates.
And `covariant-sector` asks for covariance under rotations only, so the value of a spin is a normalisation until Möbius covariance is added. The statement of `majorana-odd-sector` is right; its description should say this.

## 7. Sectors of an anyon ring and the Drinfeld centre (L3)

**Statement.** For a unitary fusion category, a seam d and a word X, there is an explicit unitary from ⊕_z Hom(Fz, X) ⊗ Hom(d, Fz), over the simple objects z of the centre, onto ⊕_a Hom(d⊗a, a⊗X). It intertwines morphisms of X, rotations, ring Hamiltonians and the tube operators.
**Upstream.** `research/tube-paths.md` at a209bdb, reviewed ("I accept L3.1–5"). 73 rows name it. **Verified already.** A1, A2, `induced-half-braiding`, `centre-averaging`. **Literature.** None, if the count is proved from the left adjoint of F.
**Modules.** `centre-semisimple` 400, `centre-multiplicity-count` 200, `seam-path-unitary` 400, `seam-move` 400, `tube-action` 300. **Risk.** Everything waits for the semisimplicity of the centre, which we do not have; much bookkeeping of coherence.
**What a reader learns.** The "topological symmetry" labels of golden chains are exactly the simple objects of Z(𝒞). It would also let L94 and T speak of the centre as a finite list.

## 8. Static nearest-neighbour simulation (A19, A20)

An explicit nearest-neighbour Hamiltonian with one static register per edge reproduces any spin Hamiltonian at low energy, with error 4t/r^{n+1}; then the same on neutral fusion rings. `static-links.md` and `static-chain.md`, reviewed. It removes the moving mark from L94 only with A21 and A22 (a second day), and it does not make
L94 more physical: the target energy is still supplied, and the couplings can be enormous.

## Too large for today

- `sectors-centre` in full. It needs the decomposition into irreducibles (disintegration theory), dimensions, both conjugate equations and modularity. Several weeks of modules, not days.
- Orbifolds and extensions of finite index in general, see goal 4.
- The Ramond sector of spin 1/16: 5 to 7 modules, no finished construction on paper.
- The unital wavelet embeddings of F5 (W42, F3), and A22.
- PR1 to PR10 and PR137. They rest on L83 first and then on many A rows. So goal 2 is also the right start for them.
- The conformal limit of the general Temperley–Lieb chains (A44 to A49, R63): random-cluster crossing estimates, which neither Mathlib nor we have.

## Not worth a worker now

- **`smeared-products`.** Half a day, and no module and none of the goals above uses it; product kernels are verified. Mark it as not needed.
- **`two-interval-rigidity`.** Superseded by `rigidity-from-finite-index`.
- **Bounded Schmidt rank (D4).** One day, but the application to our nets has no reviewed row.
