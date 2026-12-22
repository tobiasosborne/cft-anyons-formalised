# What the fermion example says: `majorana-completely-rational`

Reader of the statements, not of the proofs: Claude Opus 5.6, 2026-12-22, without the authors' context.

- **Read.** `main` at `b03e25f5`. The three theorems of `lean/CftAnyons/Results/Nets/MajoranaCompletelyRational.lean`, every definition they unfold to except the inside of the
  lattice clauses (see the last section), the interface, the briefs, the roadmap, and the literature that the definitions quote.
- **Paths** below are relative to the repository. `Defs/` and `Results/` stand for `lean/CftAnyons/Defs/` and `lean/CftAnyons/Results/`.
- **Lean tests.** Three files of mine in `scratch/audit-fermion/` (ignored by git): `Ax.lean`, `Model.lean`, `Chain.lean`. All compile.

## Verdict

**The three theorems are true to their names. I found no blocker and no major finding.** There is no hidden hypothesis, no junk value that does the work, no field that is satisfied for a
silly reason, and no literature behind them. `exists_chiral_example` has no hypothesis at all. The net is the even part of one chiral Majorana fermion in the Neveu–Schwarz vacuum, with
the right localisation, the right Möbius action, the right sign of the energy and the right energies.

No text that I read claims as a result that the net is the Virasoro net at c = 1/2, the Ising net, or a net of index four. Some texts use the word Ising without a source (finding 4).

Four findings are minor and six are nits. All concern words, not Lean. The two that matter for an announcement:

- The theorem does **not** say "conformal net" in the sense of Kawahigashi and Longo. Nothing ties the implementers of the diffeomorphisms to the Möbius representation (finding 1).
- The third theorem does **not** say that a natural fermion chain, or the critical Ising chain, converges to the net (finding 3).

## Findings

### Blocker

None.

### Major

None.

### Minor

**1. The diffeomorphism implementers are not tied to the Möbius representation, and the texts on the example do not say so.**

- *Where.* Field `implementers`, `Defs/CompletelyRationalNet.lean:53–55`; `Results/Nets/MajoranaImplementers.lean:160`; `Results/Nets/MajoranaCompletelyRational.lean:29–33`;
  `modules/majorana-completely-rational/module.toml:14–22`.
- *Evidence.* The field asks for some family U on the smooth diffeomorphisms that moves the arc algebras correctly, is local, is multiplicative up to phases and is projectively
  continuous. It does not ask that U(g) is a phase times `A.U g` when g is a Möbius map. Kawahigashi and Longo, math-ph/0201015 §2.1, axiom G on p. 6, ask for a projective
  representation of Diff(S¹) "extending the unitary representation of PSL(2,R)". Only that is called a conformal net or a diffeomorphism covariant net there.
- *It matters in general.* On paper the relation does not follow from the other fields. If a net has a U(1) current J, then L′_n = L_n + i a n J_n (a real) also implements the
  diffeomorphisms locally, with central charge c + 12a², and L′_{±1} are not the Möbius generators. This argument is mine and has no second reader. I do not claim that anything like it
  happens for the even part of the fermion.
- *What is already said.* `Defs/RationalVacuumNet.lean:52–53` and the notes in `db/definitions/circle-nets.toml:492` and `db/definitions/vacuum-scaling-limit.toml:164` say that no
  relation is asked. For the star this makes the theorem more general. For the example it makes the proved fact weaker than the usual one, and there it is not said.
  `MajoranaImplementers.lean:160` says in bold "is covariant under the diffeomorphisms of the circle", which a reader takes for the usual notion.
- *Consequence.* The statement contains no stress tensor and no central charge.
- *Repair.* One sentence in the docstrings of `IsCompletelyRationalVacuumNet`, of `exists_implementers_of_algebras_eq` and of the first theorem, and in the module notes: "The
  implementers are not asked to agree with the Möbius representation on Möbius maps, and this is not stated." Better, but optional: prove it as an extra output. On paper both one-particle
  maps are the pullback of weight 1/2 and differ by a sign, so the implementers differ by a phase on the even part.

**2. Two texts are false since this module was verified.**

- *Where.* `Results/Fusion/UniformInverseCompletelyRational.lean:28–30`: "That a given net has finite two-interval index is not proved here. In Lean only the trivial net on `ℂ` is known
  to satisfy all hypotheses of the theorem." And `modules/uniform-inverse-completely-rational/module.toml:14`: "The trivial net is the only net in Lean known to satisfy all hypotheses of
  clauses."
- *Evidence.* `exists_chiral_example` proves the opposite for the chiral case. `roadmap.toml:489` is already right.
- *Repair.* "In the chiral case the even part of the real free fermion satisfies all hypotheses (majorana-completely-rational). In the full case only the trivial net is known to."

**3. The docstring of `exists_hasLatticeClauses_majorana` leaves out the limit that a physicist most needs here.**

- *Where.* `Results/Nets/MajoranaCompletelyRational.lean:117–125`; `modules/majorana-completely-rational/module.toml:19–20`.
- *Evidence.* The docstring says that the category has no relation to the net and that the coefficients are computed from `-log X`. It does not say that one term, on two neighbouring blocks
  of O(log M) sites, contains the whole matrix of the truncated energy, that the couplings grow, and that only copies of the unit are used. This was finding 1 of
  `audits/2026-12-22-star-statement.md`, and `UniformInverseCompletelyRational.lean:34–40` now says it. It matters more here than there: for the free fermion everybody knows a natural
  lattice model, the critical Ising or Majorana chain, and will think of it.
- *Repair.* Add: "The limits of `uniformInverse_completelyRational` stay: one term of the Hamiltonian contains the whole matrix of the truncated energy, the couplings grow, and only copies of
  the unit are used. These are not the Hamiltonians of the critical Ising chain or of a free fermion chain."

**4. The word "Ising" is used in four places against ruling 1 of the brief.** The ruling (`briefs/chiral-example.md`) says that the identification with the Virasoro net at c = 1/2 "is
said only as literature, with a source".

- *Where and what.*
  - `roadmap.toml:610`: "The identification with the Ising net is literature and not claimed." No source.
  - `modules/majorana-odd-sector/module.toml:13`: "That this is the sector of weight 1/2 of the Ising net is literature and not claimed." No source.
  - `modules/chiral-example/proposal.md:17`: "Build the Ising net as the even part of one real Neveu–Schwarz fermion". This is an identification.
  - `modules/chiral-example/proposal.md:221`: "The Ising net with its diagonal extension would be the next question." The same.
- *Evidence that a source is missing.* `proposal.md:49` says: "That it is the net (a) is standard, but I did not look up a proof." The truth `ising-net-duality-punctured-circle` says in its
  notes that the identification is not in the lemma. Böckenhauer's introduction (hep-th/9407079) says only that the stress tensor for c = 1/2 can be built from the Majorana field.
  In the sources under `refs/virasoro/` that I searched I found no theorem that this even net is Vir at c = 1/2.
- *A trap.* Böckenhauer calls the even net itself "the chiral Ising model". In that sense the name is only a definition. In the sense "Virasoro net at c = 1/2" it is a theorem that needs
  a source.
- *Repair.* In the two notes either cite a source that somebody has read, or write "we do not compare this net with the Virasoro net at c = 1/2". Put a line at the top of the proposal:
  "Written before ruling 1. 'Ising net' here means the even part of the real fermion; no identification is proved."

### Nits

**5. The third theorem drops the rotation clause of the first** (`MajoranaCompletelyRational.lean:126–142`; the proof discards it at line 143). As it stands, it does not itself say that
`A.U` on rotations, and so X, is the second-quantised rotation of the fermion. On paper this follows, because the Möbius representation is determined by the net and its vacuum
(Kawahigashi and Longo, pp. 6 and 7). Repair: add the clause to `realised`, which costs one line in the proof, or say in the docstring that the first theorem has it. All statements describe `A.U` on
rotations only, not on the other Möbius maps. This too is harmless, for the same reason.

**6. The docstring of `exists_chiral_example` says more than the statement** (`MajoranaCompletelyRational.lean:97`): "It is the even part of the real free fermion." The statement says
only that some net exists, with arc algebras that do not commute. Repair: "The proof takes the even part of the real free fermion."

**7. "The operator of the Fock space that …"** (`MajoranaCompletelyRational.lean:54–56`). The statement is of the form "for every W with these properties". That exactly one such W exists is
true and proved elsewhere (`IsFockRep.exists_unitary`, `IsFockRep.ext_of_intertwine`). The docstring of `exists_majoranaEvenNet` says it (`MajoranaEvenNet.lean:179–180`), this one does not.
Repair: copy that sentence.

**8. "Real free fermion on the circle" does not name the theory completely.** A physicist wants four more words: chiral, massless, Neveu–Schwarz (antiperiodic on the circle), vacuum. The
module docstring and `roadmap.toml:28` say "real free fermion" and call the net chiral, but nowhere name the boundary condition. Only `db/definitions/fermion.toml:102` says
"Neveu–Schwarz". Repair: once, in the module docstring: "one chiral component of the massless Majorana field, in its Neveu–Schwarz vacuum representation".

**9. Lists of examples that are out of date.** They are incomplete, not false:

- `Defs/CompletelyRationalNet.lean:38–40` and `Defs/RationalVacuumNet.lean:53–56`;
- `db/definitions/finite-index.toml:74` and `:87`; `db/definitions/vacuum-scaling-limit.toml:137` and `:164`;
- `Results/Fusion/UniformInverse.lean:35–38`; `Results/Fusion/LatticeRealisationClauses.lean:83–85`; `Results/Fusion/LatticeVacuumLimit.lean:182–184`;
- `roadmap.toml:68` and `:90`.

Repair: add majorana-completely-rational when the file is next touched. The dated lines in `STRANDS.md` and `briefs/wave-christmas.md` are history and should stay.

**10. Universes.** In the first and third theorem F and H live in one universe w. The library shows that a Fock representation of ℓ²(ℕ) with an even part exists for w = 0. For other w it is
true by lifting, but not stated. Harmless: `exists_chiral_example` is in `Type`.

## What I checked and found right

### 1. Logic of the Lean statements

- **Axioms.** All three theorems, and `uniformInverse_completelyRational`, depend on `propext, Classical.choice, Quot.sound` only.
- **Hypotheses.** Printed in full with all instances and universes. The first and third theorem have two hypotheses, `IsFockRep c Ω` and `IsEvenPart c Ω j`. The second has none, and
  no universe parameter.
- **Not empty.** `exists_isFockRep` and `exists_isEvenPart` give a Fock representation and an even part in `Type`. In `Chain.lean` I derived the third theorem without Fock hypotheses for the
  concrete category of ℤ/2-graded Hilbert spaces, with arc algebras that do not commute. Only the unit site is left as input, and the library has such sites.
- **No choice hidden in "the" net.** Two Fock representations are unitarily equivalent, so the net does not depend on the one supplied, up to unitary equivalence.
- **Two real structures on ℓ²(ℕ)** meet in `c : ℓ² →ₗ[ℝ] _`. They agree by definition (Lean).
- **The interface** `module.toml` agrees with the Lean types, and its prose statements agree with both.

### 2. The net

- **`IsFockRep`.** c(f) is self-adjoint and real linear with c(f)² = ‖f‖², the annihilators (c(f) + i c(if))/2 kill the unit vector Ω, and Ω is cyclic. This is the antisymmetric Fock
  space over ℓ²(ℕ) with c(f) = a*(f) + a(f). The even part is exactly the subspace of parity +1.
- **`majoranaSpace`.** A function f on one turn with conj f(t) = e^{2πit} f(t) is e^{−πit} times a real function that changes sign after one turn. So the field is real and
  antiperiodic: Neveu–Schwarz, not Ramond. The one-particle vector is x_n = √2 · conj f̂(n), n ≥ 0. The energies are r = n + 1/2.
- **Two-point function.** In Lean: ⟨c(x_f)Ω, c(x_g)Ω⟩ = Σ_{n≥0} 2 f̂(n) conj ĝ(n). On paper this is the standard kernel z^{1/2}w^{1/2}/(z − w), up to the normalisation 2.
- **Orientation.** The conjugate in x_n and the Cayley map (1 + ix)/(1 − ix) fit together: `mobiusRot θ` turns the circle by +θ, and the generator is positive. No mirror image, no sign error.
- **Localisation.** `majoranaSpace S` is the set of functions that vanish off S. Its real orthogonal complement belongs to the complement of S. The space is neither zero nor dense for an arc.
- **Möbius action.** Weight 1/2, unitary on one-particle vectors. The matrix −1 acts as −1 there and as 1 on the even part, so the representation factors through PSL(2,ℝ). In Lean, from the
  clause of the theorem alone: a full turn is −1 on one-particle vectors.
- **Energies.** The even part has a basis of finite sets S ⊂ ℕ with an even number of elements and energy Σ_{n∈S}(n + 1/2). The lowest energy above the vacuum is 1/2 + 3/2 = 2 (Lean, from the
  clause of the theorem alone). The multiplicities start 1, 0, 1, 1, 2. This agrees with the vacuum character at c = 1/2 but proves no identification.

### 3. The fields of `IsCompletelyRationalVacuumNet`

I compared each with its source. None is satisfied trivially.

| Field | Reading | Result |
|---|---|---|
| `dynamics` | 0 ≤ X ≤ 1, injective, eigenvalue 1 on the vacuum line only, all X^t trace class, commutes with rotations | right; gives a unique vacuum |
| generation | `stripUnitary X t` = X^{−it} = e^{itL₀}, so X = e^{−L₀}, with no shift by c/24 | right |
| `rotation` | the rotations of the Möbius representation, period one turn | right |
| `haag` | A(I)′ = A(interior of the complement) for every proper arc | right, not a weaker form on the line |
| `additive` | removing any interior point, ∞ included, does not change the generated algebra | right |
| `implementers` | see finding 1; continuity is asked along smooth finite-dimensional families, which on paper is no loss | right, but weaker than "conformal net" |
| `split` | a type I factor between A(J) and A(I) whenever the closure of J lies in I | as D'Antoni, Longo and Rădulescu, p. 10 |
| `index` | Pimsner–Popa bound for the inclusion of the two-interval algebra in the commutant of the complementary one | as Kawahigashi, Longo and Müger, p. 6 and Definition 8 (d), p. 10 |

- The index is proved finite with the constant 1/4. That bounds the index by 4. No module, roadmap note or docstring states a value. `proposal.md` calls the value 4 literature.
- The index condition really tests something here: the inclusion of the two-interval algebras is proper on paper, unlike for the ultralocal net.

### 4. The added rotation clause

- **True and not empty.** In Lean I showed that for every θ there are r and a unitary W with all premises of the clause.
- **Correctly described**, apart from nit 7. It fixes the sign of the energy, the half-integer energies and the normalisation of the vacuum in the statement itself, so it was worth adding.

### 5. The third theorem

- It is the chiral conclusion of `uniformInverse_completelyRational` for A and X, word for word. Nothing is weakened.
- **Order of choices.** The net and the heat come first, then the category and the site, for each choice of universe levels. So one net and one heat serve all categories and all sites.
  In the main theorem the dual site is chosen before the net. Here it is chosen after, which loses nothing because there is only one net.
- **The reading of the star audit applies without change**: any completely rational net is realised on every unit site, by Hamiltonians programmed from its own energy.

### 6. Words

- "No theorem of the literature is a hypothesis" is correct. All modules M1 to M17 and their helpers are verified, and every ground truth among their inputs is a Mathlib fact. There is no
  `axiom` and no `sorry` in these files.
- `STRANDS.md:481–482`, the statement of the star "chiral-example" (`roadmap.toml:28`), and the notes on the index (`roadmap.toml:79`, `:599`) are correct.
- The sentence "No identification with a net constructed in another way is claimed" in the module docstring is right and should stay.
- `python3 scripts/db.py check` passes: 401 modules, ok.

### 7. What one may say to physicists

**The strongest honest sentence:**

> The bosonic (even) part of one chiral Majorana fermion on the circle, in its Neveu–Schwarz vacuum representation, is proved in Lean, from Mathlib alone, to be a local Möbius-covariant net
> with positive energy and a unique vacuum, with trace-class e^{−tL₀} for all t > 0, Haag duality, strong additivity, the split property, finite two-interval index and local
> implementers of all circle diffeomorphisms; so the common vacuum theorem applies to it, and realises it as a scaling limit of lattice models on every unit site of every unitary fusion
> category, with Hamiltonians programmed from the energy of the net itself.

**Sentences that would be wrong, or are not proved:**

- "We proved that the Ising net, or the Virasoro net at c = 1/2, is completely rational." The identification is not proved.
- "The net has central charge 1/2", or "is a conformal net in the sense of Kawahigashi and Longo". See finding 1.
- "Its μ-index is four", "it has three sectors", "its sectors realise the centre of a category". Only finiteness is proved, and nothing is said about sectors.
- "The Majorana fermion is completely rational." Only its even part is. The fermion net is not local.
- "The two-dimensional Ising model", "a full CFT". The example is chiral only.
- "The critical Ising chain, or an anyon chain, converges to the free fermion." The Hamiltonians are others, see finding 3.
- "The Ising category produces the Ising CFT." The category has no relation to the net. The same net is realised on every category.
- "This is evidence that every fusion category comes from a CFT." It says nothing on that.

## What I did not check

- **The proofs**, beyond the fact that they compile and use the standard axioms. I did not run the full gate `lean/scripts/check.sh`.
- **The inside of `HasLatticeClauses`.** I compared it only as a whole with the main theorem, and relied on `audits/2026-12-22-star-statement.md`.
- **Mathlib's own definitions**, for example of `lp`, Fourier coefficients and trace-class sums.
- **The full case** of the main theorem. The example does not touch it.
- **The literature on the identification** with the Virasoro net at c = 1/2. I searched six papers in `refs/virasoro/`, not the literature.
- **My arguments on paper** have no second reader. These are the counterexample with a current in finding 1, the remark on projective continuity, and the comparison of the two-point function
  with the standard kernel.
