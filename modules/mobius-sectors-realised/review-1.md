# Review 1 of mobius-sectors-realised
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, last sentence of the statement (interface and `lamport.tex`) and of the remark: "Everything else that
   \mref{conformal-net-sectors.main} says on what is not claimed holds here too." That passage of `main` contains three things that are false
   here: that the full turn "need not be $\ee^{2\pi\ii h}$ with the conformal weight $h$ of the sector", that "the vacuum representation with
   shifted energies matches every simple puncture other than the unit", and that "only covariance under rotations is asked". The word "else"
   does not clearly exclude them. The Lean type is right. *Repair*, in both files, replace the sentence by: "The family may be empty and need
   not be complete. A sector is tied to its puncture only by the twist, and two members may be equivalent sectors at different punctures. The
   energies are put into the Hamiltonians, only the rotations are recovered, and nothing is said on fusion, on braiding or on an
   identification of the sectors of $A$ with $Z(\cat)$." In the remark, delete the last sentence; the rest of it says this already, except for
   the equivalent members.
2. **minor**, notes, the sentence allowed outside. It is correct as far as it goes: every part of it follows from the theorem. But it is
   incomplete in ways that invite the readings which the next sentence forbids. (a) It does not say that the energies are put into the
   Hamiltonians, so "each with its own L₀, whose lowest value in the sector i is h_i" sounds like a prediction of the lattice. The allowed
   sentence of `uniform-inverse-sectors` does say it. (b) $\ell$ is not explained. (c) "Put them at different simple objects with twists
   e^{2πih_i}" sounds as if such objects always exist; this is a hypothesis on 𝒞. (d) 𝒞 is not introduced, and the vacuum has no place.
   *Repair*: "Take a completely rational, Haag dual local conformal net with trace-class heat, finitely many irreducible Möbius covariant
   positive-energy sectors with finite characters and conformal weights h_i, and a unitary fusion category 𝒞. Suppose that Z(𝒞) has pairwise
   non-isomorphic simple objects, not the unit, with the twists e^{2πih_i}. Put the vacuum at the unit and the sectors at these objects. Then
   for every ℓ < 1 one sequence of lattice models, whose Hamiltonians are built from the energies of the sectors, has as its scaling limit the
   vacuum and all these sectors, each with its own L₀, whose lowest value in the sector i is h_i. Local observables of the limit are compared
   with the net for arcs shorter than ℓ turns, as far as they reduce the sectors."
3. **minor**, statement, the gloss after `twist-matching`: "pairwise different". By `standard-puncture`, two punctures with the same object and
   different solutions are different punctures, and the matching excludes them. Write "pairwise non-isomorphic", as in
   `conformal-net-sectors.main`.
4. **nit**, notes: "the vacuum with shifted energies is no longer an instance" is true, but the vacuum itself still is one. By
   `mobius-sector-vacuum` it has weight 0, so it may stand at every simple puncture with twist 1 other than the unit, for instance at the charge
   of $Z(\mathrm{Vec}_{\ZZ/2})$. Half a sentence would keep a reader from taking the matching for more than it is. It is also the simplest
   example with a nonempty family.
5. **nit**, same gloss: "the twist of ζ_i" is defined through the inverse twist of the library. That it is the ribbon twist is not proved
   there. The notes of `conformal-net-sectors` say so, and these could point to them.

No blocker, no major. Findings 1 and 3 change the statement text, so enter them before the module is accepted and its hash is taken.
## Checked
**Texts**, by a script, up to white space: the type of `main` is the approved `uniformInverse_mobiusSectors`; the types of the two module
inputs are those of the outputs they name; `conformal-weight.heat` is the approved `exists_heat`; the statement in `lamport.tex` is the one of
the interface; every definition cited is declared, and every declared one is cited.

**The composition in Lean.** I derived the output from the two input types, both as `sorry`
(`scratch/mobius-sectors-realised-review/Check.lean`, not tracked). It elaborates, and the derivation itself has no `sorry`. So every
hypothesis of `conformal-net-sectors.main` is met literally:
- `IsSectorOf` is the second clause of `heat`, for the same rotations `fun x ↦ A.U (mobiusRot (2πx))` and the same `V i (rot x)`, `X i`, `h i`.
- the relation of rotations and heat is the third clause of `heat`.
- the matching is the hypothesis of the theorem, because the spin of the i-th datum is `h i` by definition.
- the hypotheses on the net are the same five.

This rests on `conformal-weight.heat` and `conformal-net-sectors.main`, which are not proved in Lean yet.

**Is `heat` the right statement?** Its clauses give every field of `covariant-sector`: the first four are fields of `mobius-sector`; additivity
and continuity need that `rot` is a continuous homomorphism; the full turn is `conformal-weight.turn`; covariance is that of $V$ at `rot x`, which
projects to $\NetRot{2\pi x}$; the conditions on $X=\ee^{-L_0}$ use $h\ge0$ and the trace-class heat. Uniqueness holds because the weight spaces
span $K$. I did not review its proof.

**Order of the choices.** $\cat$, $u$; $D'$ and the solution; $H$, $A$ and its hypotheses; $X_0$; the family, its weights and the punctures; the
$X_i$; $\ell$ inside `SectorsRealised`. Text, type and proof agree. The model comes after $\ell$, so it may depend on it.

**Empty family.** $I$ is any finite type, `choose` over an empty type gives the empty family, and the matching is the condition on the unit
puncture with spin 0 alone. Only the vacuum is realised.

**The spins are the $h_i$.** The datum carries `spin := h i`, and `HasConformalWeight` makes $h_i$ the least weight, not a number modulo one.
Independently of the spin, $X_i=\ee^{-a}$ on the weight space for $a$, so the largest eigenvalue of $X_i$ is $\ee^{-h_i}$. By the clause on real
time in `HasSectorClauses` the limit has the generator $L_0$ itself, without a shift. So "whose lowest value in the sector i is h_i" is justified.

**Notes.** $V$ is unique for $\pi$ by the statement of `mobius-sector-unique.unique`, so $V$ on the rotations, $X$ and $h$ are determined by
$\pi$, as claimed. The three forbidden sentences are rightly forbidden. The literature on the existence of $V$ was not read again; nothing here
uses it.
