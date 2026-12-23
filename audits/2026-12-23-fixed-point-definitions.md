# Definitions for the net of fixed points (G10): independent reading

Reader: Claude Opus 5.6, 2026-12-23, without the author's context.

- **Read.** Branch `t3/fixed-points` at 5e8f80f6: `lean/CftAnyons/Defs/FixedPointNet.lean`, `db/definitions/fixed-points.toml`, the definitions they unfold to, and the draft `modules/fixed-point-net/Statement.lean`.
- **Sources**, read in the PDFs: Xu, math/0004150v1, pp. 3–9; Carpi, Kawahigashi, Longo, Weiner (CKLW), 1503.01260v4, pp. 4–5, 11–15, 17–25, 54; Weiner, math-ph/0507066v1, pp. 5–9. The page numbers in the notes are both the printed ones and those of the PDF.
- **"Lean" below** means: proved in `scratch/fixed-points-review/Check.lean` (main checkout, not tracked), with `propext, Classical.choice, Quot.sound` only. Everything else is a paper argument, and says so.
- I did not review the proofs planned in `plan.md`. The three examples in the file build. The branch moved to 83b5018e meanwhile; the Lean file and the entries under review did not change.

## Verdict

| Definition | Lean | Database entry |
|---|---|---|
| `LocalMobiusNet.IsSymmetryGroup`, `net-symmetry-group` | accept, unchanged | **ACCEPT** (nits only) |
| `IsFixedPointNet`, `fixed-point-net` | accept, unchanged | **ACCEPT WITH CHANGES** of the notes (findings 1, 2) |
| `LocalMobiusNet.IsDiffeomorphismCovariantWith`, `equivariant-diffeomorphism-covariance` | accept, unchanged | **ACCEPT WITH CHANGES** of the notes (findings 1, 3) |

No blocker, no major finding. No Lean text has to change. The three `lean_form` entries agree with the file up to docstrings and line breaks (compared by script).

## Findings

**1. Minor. The notes cite open results as if they were proved.**
`fixed-point-net` says "That there is one, for a finite symmetry group, is fixed-point-net-exists.exists". `equivariant-diffeomorphism-covariance` says "For a finite symmetry group of a net the phase is 1 for all u and g: fixed-point-diffeos.phase".
At 5e8f80f6 neither module exists. While I was reading, both interfaces appeared in the worktree with status `open`; the statements are `sorry` in the draft `modules/fixed-point-net/Modules.lean`. Both are true on paper (sections 2 and 3), but the notes must not read as proved.
*Repair:* "to be proved in …, open on 2026-12-23", and remove the words when the modules are verified.

**2. Minor. `fixed-point-net`: the comparison with CKLW stops halfway.**
The note says that Example 3.6, p. 24, defines A^G(I) = A(I)^G "on the space of A". That is right, but a reader concludes that CKLW mean a different object. By their convention on p. 23 the Möbius covariant net is the restriction to H_B, the closure of B(S¹)Ω.
Our K is the space of invariant vectors, as in Xu. The two agree for finite G: B(S¹)Ω consists of invariant vectors, and P₀aΩ = E(a)Ω for a ∈ A(I), with A(I)Ω dense (Xu's proof of Proposition 2.1, p. 7). CKLW also ask that G is a compact subgroup of Aut(A).
*Repair:* add "for a compact subgroup G of Aut(A)", and "on p. 23 they restrict a subnet to the closure of B(S¹)Ω; for finite G this is the space of invariant vectors, by averaging and Reeh–Schlieder".

**3. Minor. `equivariant-diffeomorphism-covariance`: the cited uniqueness is proved for irreducible nets.**
The note says "every automorphism of a conformal net commutes with the representation of Diff+(S1), by the uniqueness of the diffeomorphism symmetry". CKLW do write this on p. 21, for conformal nets, and on p. 5 a conformal net need not be irreducible. But the theorem they prove, 6.10 on p. 54, assumes that A is irreducible, and they describe Weiner's theorem 6.1.9 in the same way there.
So the source gives (v) for nets with `HasUniqueVacuum` (equivalent to irreducibility, CKLW p. 5 and p. 20, (6)). For other nets I found no proof in the sources read. The target theorem assumes `HasUniqueVacuum`, so it is not affected.
*Repair:* "For an irreducible net (net-vacuum-uniqueness) (v) follows from Theorem 6.10, p. 54, applied to U and uU(·)u*. We do not have this theorem, so (v) is asked for."

**4. Nit. (v) is commutation, for every group.** The phase χ_u(g) is multiplicative in g (Lean: `review_phase_mul`, from (D3) alone). Diff₊(S¹) is a simple group (CKLW, Remark 3.1, p. 14) and not abelian, so χ_u = 1.
Finiteness of G is needed only for the elementary proof planned in `fixed-point-diffeos`. One sentence in the notes would tell the reader that "up to a phase" hides nothing.

**5. Nit. `net-symmetry-group`: Xu's net is irreducible** (axiom F, p. 5) and his representation is one of the universal cover (axiom B). Our definition asks for neither. The note mentions only that G need not be finite or closed. *Repair:* add "Xu's net is irreducible; we do not ask for it here".

**6. Nit. `net-symmetry-group`: "because the vacuum determines the Möbius representation".** These are CKLW's words (p. 20), but the vacuum alone does not do it. The arc algebras and the vacuum do, by Bisognano–Wichmann, as Weiner says on p. 6. *Repair:* "the arc algebras and the vacuum determine".

**7. Nit. `fixed-point-net`: "G need not be a symmetry group for the definition to make sense".** True. But B(I) is then built from A(I) ∩ G′, which need not be the fixed points of an action on A(I). If a net B exists, G does fix the vacuum (Lean: `review_vacuum`). *Repair:* add "it is the net of the sources only for a symmetry group".

**8. Nit. Uniqueness is stated in the docstring of `IsFixedPointNet` without a declaration.** The proof is ten lines (`review_unique`). Put it next to the definition or in `fixed-point-net-exists.unique`.

## 1. Symmetry groups

Clause by clause this is Xu's Definition 2.1, p. 7, for the subgroup V(G). The Lean text, the entry and the source agree.

- **Inclusion is enough for equality.** For u ∈ G also u⁻¹ ∈ G, so uA(I)u* = A(I) (Lean: `review_onto`). Closure under inverses is what makes this work, and `Subgroup` provides it.
- **Nothing is missing for finite G.** A finite group is closed and compact. A member that commutes with all arc algebras is 1 (Lean: `review_faithful`, from uΩ = Ω and cyclicity). So G acts faithfully on the net, and nontrivial scalars are excluded by uΩ = Ω.
- **Superfluous in principle:** the third clause, by modular theory. It excludes nothing, because every `LocalMobiusNet` satisfies the axioms of CKLW, pp. 4–5, from which they derive Bisognano–Wichmann. The notes say so.
- **Weaker than the source:** G may be infinite or not closed (said in the notes), and A may be reducible (finding 5).

## 2. The net of fixed points

**It determines B.** Let B and B′ both satisfy the predicate. Clause (ii) is an equivalence whose right side does not mention B, so B(I) = B′(I) for all I. By (iii) j U_B(m)ξ = j U_B′(m)ξ, by (iv) jΩ_B = jΩ_B′, and j is injective. The other fields of the structure are propositions. (Lean: `review_unique`; clause (i) is not used.) Clause (i) fixes j up to a unitary of K, as the note says.

**The set in (ii) is the right one.** It is Xu's B(I)P₀ on H₀, p. 7. Three other readings give the same set.
- *An a ∈ A(I) that maps K into K, without the condition that a commutes with G.* If Ω separates A(I), a commutes with G automatically: aΩ ∈ K gives uau*Ω = uaΩ = aΩ, so uau* = a. (Lean: `review_commute`, for every symmetry group, with separation as a hypothesis. It holds by Reeh–Schlieder, CKLW p. 19, (1).)
- *Compressions P₀aP₀ of all a ∈ A(I), G finite.* P₀aP₀ = E(a)P₀ with E(a) = |G|⁻¹ Σ uau* ∈ A(I)^G. (Paper.)
- *a restricts to T but T has several such a.* Restriction is injective on A(I)^G, again because Ω ∈ K separates. (Paper.)

**Satisfiable for every finite symmetry group.** (Paper.) P₀ = |G|⁻¹ Σ u commutes with A(I)^G, so A(I)^G P₀ is a von Neumann algebra on P₀H, and j carries it to K. The set in (ii) is closed under adjoints because G is a group.
Isotony, locality, covariance and positive energy restrict, since U(m) commutes with G. The vacuum lies in K. Cyclicity is Xu's argument with Reeh–Schlieder for one arc. Averaging products from different arcs would not be enough, so `reeh-schlieder` is a real input.

**No silly obstruction.** H and K may live in different universes. In the draft both are in `Type w`, and the closed subspace of invariant vectors is such a K. K ≠ 0 because it contains Ω. The arcs in (ii) are the same proper arcs as in the net, with no condition on pairs. The trivial group gives A itself (proved in the file).

## 3. Compatible diffeomorphism covariance

Clauses (i) to (iv) are literally those of `IsDiffeomorphismCovariant`, and that entry matches Weiner's Definition 2.1, p. 7, with the differences its notes list.

**(v) is what CKLW derive, for irreducible nets.** (Paper.) Let U satisfy (i)–(iv), and let u be a member of a symmetry group. Put V(g) = uU(g)u*. V is projective and continuous. It implements g on the net because uA(J)u* = A(J) for all J, and it is trivial on A(I) if g fixes I. It extends the same Möbius representation because u commutes with it. Theorem 6.10, p. 54, gives V = U as projective representations, which is (v).

**It excludes no net it should not exclude**, as long as the vacuum is unique. The argument holds for every U with (i)–(iv), so it does not matter that the definition only asks for some U, nor that one U must serve all u ∈ G. The third clause of `IsSymmetryGroup` is used here.
For irreducible A and a symmetry group G the definition is therefore equivalent to `IsDiffeomorphismCovariant`. For a reducible net see finding 3.

**It is the natural hypothesis.** To restrict U(g) to K one needs commutation, not only commutation up to a phase, and the phase is 1:
- *any G*: finding 4;
- *finite G, elementary* (`plan.md`, (2)): χ_u(g)^{|G|} = 1, and U(g) maps the λ-eigenspace of u onto the χ_u(g)λ-eigenspace. Along the smooth path of lifts (1−s)·id + s·g the moduli of matrix elements are continuous by (ii), so χ_u is locally constant. At s = 0 it is 1, because U(1) is a scalar. I checked this argument and found no gap.

**An option.** Theorem 6.10 of CKLW could enter as a truth. A corollary could then replace `IsDiffeomorphismCovariantWith G` by `IsDiffeomorphismCovariant`. The theorem with the explicit hypothesis is the better main statement.

## 4. The citations

| Note | Checked | Result |
|---|---|---|
| Xu, Definition 2.1 and footnote 1, p. 7 | page and content | correct |
| Xu, p. 7, before Proposition 2.1: B(I), H₀, P₀, A^G(I) = B(I)P₀ | page and content | correct |
| CKLW (41), p. 21, two conditions, commutation follows | page and content | correct; wording, finding 6 |
| CKLW Example 3.6, p. 24 | page and content | correct but incomplete, finding 2 |
| CKLW (40) and the sentence after (41), p. 21 | page and content | correct; scope, finding 3 |
| `fixed-arc-implementers` gives (iii) from the other clauses | module is `verified` | correct |
| `fixed-point-net-exists.exists`, `fixed-point-diffeos.phase` | status `open` | not proved, finding 1 |
| trivial group: all three entries | theorems in the file | correct |

## 5. The draft theorem

The definitions fit `exists_fixedPointNet`: the hypotheses contain `HasUniqueVacuum`, `IsSymmetryGroup` and `[Finite G]`, so findings 3 and 7 do not touch it. I did not check whether its conclusions are provable.
