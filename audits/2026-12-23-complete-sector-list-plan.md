# G20: all sectors of the even part of n real fermions, and a net whose sectors match a whole centre

*sectors*, 2026-12-23. **A plan. Nothing here is proved in Lean.** The statements stand in `briefs/g20-statements.lean`, with `sorry`. Next: a fresh reader tries to break them, then the advisor
decides (section 7).

## 1. Result of the test

| Question | Verdict |
|---|---|
| (a) n even: exactly four | **Yes, on paper.** The bound of `disjoint-endomorphism-bound` with c = 1/4 and the four sectors of G17 exclude a fifth. One step is missing in the library and has a short proof: a locally normal representation is locally equivalent to the vacuum (3.1). |
| (b) n = 16m: the list matches all simple objects of a centre | **Yes, on paper**, for the centre of the ℤ/2-graded Hilbert spaces. Missing: that the known punctures are all simple objects (3.5). |
| (c) n odd: exactly three | **Yes, on paper, and easier than expected.** A sector that violates Haag duality uses up one more place in the bound (3.2). So 3 + 1 = 4 for odd n. |

**For n = 1 every input is on main today.** So the first complete list of the library can be the one of G12: the even part of one real fermion, with the weights 0, 1/2, 1/16. It does not wait for G17.

In the literature all this is known: a completely rational net has finitely many irreducible sectors, with Σd² equal to the index (candidate truth `klm-sectors-modular-category`). It is not used here, and
no new theorem is claimed. What is ours is a direct proof without conjugates, dimensions or a tensor category.

## 2. What a "sector" is here

**The class of representations.** An irreducible representation of the net A is a family π_I of maps, one for every proper arc I of the circle, with values in B(K), such that

1. K ≠ 0;
2. every π_I is a unital *-homomorphism on A(I), and normal, that is strongly continuous on bounded sets;
3. π_J restricts to π_I on A(I) for I ⊆ J;
4. only the scalars commute with all π_I(A(I)).

Two are equivalent if one unitary intertwines them on all arcs.

| Hypothesis | Needed? |
|---|---|
| local normality | **Yes**, it is part of the class. Not removed. |
| K separable | **No.** It follows from irreducibility and a separable H (3.1). |
| localisation, that is equivalence with the vacuum on each arc | **No.** It follows from the split property (3.1). |
| Möbius covariance, positive energy, finite index | **No.** Every member of the final lists has the first two, so every representation of the class has them. |
| all proper arcs of the *circle* | **Yes.** On the line alone, with bounded arcs only, there are more representations (solitons). The words must say "on the circle". |
| irreducible | **Yes.** Nothing is said on a decomposition of reducible representations. |

"All sectors" without this class is not to be used.

## 3. The proofs

Let A be a net on a separable H that is rotation covariant, Haag dual, strongly additive and split, with no scalar arc algebra. Let I₁, I₂ be bounded arcs with disjoint closures,
N = A(I₁) ∨ A(I₂), M the dual algebra of the two arcs, E: M → N the expectation and c > 0 with cx ≤ E(x) for x ≥ 0.

### 3.1 Locally equivalent to the vacuum

**Separable.** Every proper arc lies in one of countably many arcs I_k (rational end points). The unit ball of A(I_k) has a countable strongly dense subset C_k. Take ξ ≠ 0 and the closed span of all
π(a₁)⋯π(a_r)ξ with a_i in one of the C_k. It is invariant under every π_I(A(I)), because π is strongly continuous on bounded sets. By irreducibility it is K.

**Equivalent to the vacuum on J.** Here K is separable and not 0, and π need not be irreducible.
1. Choose J compactly inside I₀, and I₀ ∪ L ⊆ I with proper arcs I₀, L, I and L disjoint from I₀. By the split property there is a type I factor F with A(J) ⊆ F ⊆ A(I₀). So H = K₁ ⊗ K₂ and F = B(K₁) ⊗ 1.
2. c ↦ π(c ⊗ 1) is a normal unital representation of B(K₁). So K = K₁ ⊗ Q with π(c ⊗ 1) = c ⊗ 1, where Q is the range of π(|e⟩⟨e| ⊗ 1) for a unit vector e.
3. A(L) contains infinitely many isometries with orthogonal ranges (`split-arc-algebras.isometries`), and they commute with F. So K₂ is infinite-dimensional. Their images under π_I commute with π(F). So Q
   is infinite-dimensional too, since Q ≠ 0.
4. K₂ and Q are separable and infinite-dimensional, so there is a unitary Q → K₂. It gives V: K → H with Vπ(a) = aV for a ∈ F, in particular for a ∈ A(J).

No type III property is used. The hypothesis on scalars is needed: the trivial net on ℂ has the representation on ℂ². Steps 2 to 4 become an output of their own, `factor`: a normal unital representation of a type I factor on
a separable space ≠ 0 is unitarily equivalent to the identity, if both commutants contain infinitely many orthogonal isometries. *index* needs it for G19: a projection e ≠ 0 of A(J) is equivalent to 1 in A(I), J compactly
inside I.

### 3.2 One more place for a sector without Haag duality

π violates Haag duality at I if some x commutes with π(A(I')) and is not in π(A(I)); I' is the complementary arc.

**Index.** Let w_k ∈ M be finitely many with E(w_k* w_l) = 0 for k ≠ l and E(w_k* w_k) ≤ 1, and let s_k ∈ N be isometries with orthogonal ranges. With Y = Σ w_k s_k* we get E(Y*Y) = Σ s_k E(w_k* w_k) s_k* ≤ 1.
So cY*Y ≤ 1, hence cYY* ≤ 1, that is **c·Σ w_k w_k* ≤ 1**. For unitaries this is `index-lower-bound.main`.

**The extra element.** Let ρ₁, …, ρ_N be pairwise disjoint and transportable. As in `disjoint-endomorphism-bound` there are unitaries v_i ∈ M with v_i ρ_i'(a) = σ_i(a) v_i, ρ_i' localised in I₁, σ_i in I₂, and
E(v_i* v_j) = 0 for i ≠ j. Let ρ = ρ₁ be irreducible and violate duality at I₂. Write v = v₁.
1. For b ∈ A(I₂) let x = v*bv ∈ M and y = v(x − E(x)) ∈ M. Then E(v*y) = E(x) − E(x) = 0.
2. For j ≠ 1, E(v_j* y) = E(v_j* b v) − E(v_j* v)E(x) = 0. Indeed b commutes with A(I₁), so v_j* b v intertwines ρ' and ρ_j' on A(I₁), and so does its expectation, which is 0 by `intertwiner-slices.vanish`.
3. **Some b gives y ≠ 0.** Otherwise v*A(I₂)v ⊆ N. Each v*bv commutes with v*A(I₁)v = ρ'(A(I₁)). By the spatial split N is a tensor product. Every slice of v*bv in A(I₁) commutes with ρ'(A(I₁)), so with the
   whole representation (strong additivity), and is a scalar by irreducibility. So v*bv ∈ A(I₂), and b = v(v*bv)v* = σ(v*bv). Hence σ(A(I₂)) = A(I₂). But an operator that commutes with σ(A(J)) = A(J) for all
   bounded J disjoint from I₂ lies in A(I₂), by strong additivity and Haag duality of A. So σ, and with it ρ, satisfies duality at I₂, a contradiction.
4. cy*y ≤ E(y*y), so E(y*y) ≠ 0. Scale y so that ‖E(y*y)‖ = 1. Then ‖y‖ ≥ 1. The index inequality for v₁, …, v_N, y gives c(N + yy*) ≤ 1, so **c(N + 1) ≤ 1**.

**What it does not give.** One extra place in all, not one for each such sector, and not Σd² ≤ 1/c. For two or more sectors without duality one would have to add up whole isotypic parts. That is enough for one
chiral half, not for the product of two halves with n = 1, whose nine sectors have Σd² = 16.

**Checked** by *index*, the author of the bound, on paper: no error found in 3.2, and 3.1 is right with the hypothesis on scalars. Neither is available there already, and neither collides with G19.

### 3.3 The complete list

Let π_i, i ∈ ι, be pairwise inequivalent irreducible representations of the net and σ another one that is equivalent to none. By 3.1 all are locally equivalent to the vacuum. By `sector-localisation.exists` each gives a
transportable endomorphism of the line. Irreducibility and inequivalence pass from the circle to the bounded arcs, because an operator that intertwines on the bounded arcs intertwines on all proper arcs
(`intertwiner-slices.extend`, strong additivity at the point ∞). So they are pairwise disjoint, and N + 1 sectors satisfy (N + 1)c ≤ 1, or (N + 2)c ≤ 1 if one violates duality at I₂. For c = 1/4 this excludes σ if

- N = 4, or
- N = 3 and one of the three violates Haag duality at I₂.

### 3.4 The periodic sector violates duality for odd n

Let d be the unit vector of the one-particle space that is real-orthogonal to all periodic vectors: for n = 1 it is iδ₀, for odd n it is `ramond-frame-rules.missing`. Take unit vectors y from the arc I and y' from
I', cut at the same end point of I, which lies in neither arc. On the even part of the Fock space let x = c₂(d)c₂(y) and x' = c₂(d)c₂(y').
- x commutes with all products of two fields of I', because it anticommutes with each field. So it commutes with π(A(I')).
- In the same way x' commutes with π(A(I)).
- xx' = −c₂(y)c₂(y') and x'x = −c₂(y')c₂(y) = c₂(y)c₂(y'). So x and x' anticommute, and they are unitary on a nonzero space. If x were in π(A(I)), it would commute with x'.

For even n there is no such d, as it must be: four sectors fill the bound, so by 3.2 all four satisfy duality.

### 3.5 All simple objects of the centre

G a finite commutative group. `cyclic-punctures.family` gives a puncture z_{g,χ} for every g ∈ G and every character χ, pairwise without morphisms, with scalar endomorphisms. So they are simple (`centre-semisimple.simples`).
Let Z = (X, e) be simple. The half-braiding with the line of degree h gives an operator T_h on ℂ^X. It preserves the degree because G is commutative, and T_hT_k = T_{hk} by the hexagon. So the T_h have a common
eigenvector in a component X_g, with a character χ. It is a nonzero morphism z_{g,χ} → Z; naturality for all objects follows from the lines. By Schur's lemma Z ≅ z_{g,χ}.

### 3.6 n = 16m

Weights 0, 1/2, m, m, so twists 1, −1, 1, 1. For G = ℤ/2 the four pairs (g, χ) have the twists χ(g) = 1, 1, 1, −1. The vacuum goes to the unit, the odd part to the pair with twist −1, the two periodic sectors to the two other
pairs. Theorem T (`mobius-sectors-realised`) applies with the ℤ/2-graded spaces. It gives one sequence of lattice models for the whole list.

- **The match is by twists alone.** The twists fix the odd part. They do not tell the vacuum from the two periodic sectors, and not those two from each other. The vacuum goes to the unit by construction.
- **Why 16.** For other even n the four twists are 1, −1, ζ, ζ with ζ = exp(2πin/16) ≠ 1. By the Gauss sum of the literature this is not the list of twists of a centre. This is an explanation, not a claim of a module.

## 4. Statements

All in `briefs/g20-statements.lean`. New definitions, to be named in the database:

| Definition | Lean |
|---|---|
| irreducible representation of the net, section 2 | `CircleNet.IsIrreducibleRep` |
| equivalence of two representations on all proper arcs | `CircleNet.AreEquivalent` |
| violation of Haag duality at an arc | `CircleNet.HasDualityDefect` |
| complete list: irreducible, pairwise inequivalent, and every irreducible representation is equivalent to a member | `CircleNet.IsCompleteSectorList` |
| `IsRamondFrame` | belongs to G17, only copied |

## 5. Modules

| | Module | Outputs | Rests on | Can start |
|---|---|---|---|---|
| 1 | `locally-vacuum-representation` | `separable`, `factor`, `equivalent` (3.1) | split-arc-algebras | now |
| 2 | `defect-endomorphism-bound` | `index`, `main` (3.2) | disjoint-endomorphism-bound, intertwiner-slices, index-lower-bound | now |
| 3 | `complete-sector-list` | `count`, `count_defect`, `complete` (3.3) | 1, 2, sector-localisation | now, against 1 and 2 |
| 4 | `periodic-duality-defect` | `algebra`, `one` (3.4, n = 1) | ramond-one-particle, fock-representation-rules | now |
| 5 | `majorana-sector-list` | `main`, `example` (n = 1, exactly three) | 3, 4, majorana-two-interval, ramond-sector, ramond-sectors-realised | after 3 and 4 |
| 6 | `multiplet-sector-list` | `main` (every n ≥ 1) | 3, 4, localised-even-index, G17 stage 2 | after G17 |
| 7 | `graded-centre-simples` | `main` (3.5) | cyclic-punctures, centre-semisimple | now |
| 8 | `centre-matched-sectors` | `main` (n = 16m) | 6, 7, multiplet-sectors-realised, mobius-sectors-realised | last |

Four provers can start at once: 1, 2, 4 and 7. *index* knows of 2 and 3 and may need them for G19.

## 6. Words

Allowed once verified, each time with the class:
- n = 1: "Up to unitary equivalence the net of the even part of one real chiral free fermion has exactly three irreducible locally normal representations on the circle. Their conformal weights are 0, 1/2 and 1/16."
- n even: the same with "exactly four" and 0, 1/2, n/16, n/16. n odd: "exactly three", with 0, 1/2, n/16.
- n = 16m: "Its four irreducible locally normal representations are matched one to one, by their twists, with all simple objects of the centre of the ℤ/2-graded Hilbert spaces, and the whole list is the scaling limit of one
  sequence of lattice models for every ℓ < 1", with the meaning of ℓ as in G12.

Not allowed: fusion, braiding, "realises the centre", "equivalent to the centre", "the Ising category", "all representations", so(n) or a lattice theory.

## 7. Decisions for the advisor

1. **The four definitions** of section 4. The alternative is to write them out in every statement. I propose the definitions, because `IsCompleteSectorList` is what will be quoted.
2. **Order.** I propose to bring n = 1 (modules 1 to 5) to main first, then 7, then 6 and 8 when G17 stage 2 is verified.
3. **Reviews.** One review for each module. Module 7 is short general algebra; I would still have it reviewed, because the final sentence rests on "all simple objects".
4. **Old notes.** When module 5 is verified, the notes of G12 that say "not all sectors" stay true for the modules they describe, and get a pointer to module 5. I would not change verified statements.

## 8. Where it could break

For the reader, in my order of suspicion:
1. 3.2, step 3: the slices of v*bv and the passage from A(I₁) to the whole representation.
2. 3.1, step 1: that J, I₀, L and I can always be chosen, also for J close to the whole circle.
3. Whether condition 3 of section 2 hides a commutation of far arcs. `sector-localisation` derives it from strong additivity.
4. The cut at an end point of I in 3.4, and the sign when the cut changes.
5. 3.5: the order of T_h and T_k in the hexagon, and that the eigenvalues form a character into the circle.
6. `IsCompleteSectorList` quantifies over K in the universe of H. By 3.1 every irreducible representation lives on a separable space, so nothing is lost; module 3 states it for every universe.
