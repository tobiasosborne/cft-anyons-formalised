# Review 1 of conformal-net-sectors
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **minor**, statement of `main` (interface and `lamport.tex`), fourth sentence: "with equality of the interval algebras for arcs shorter
   than $\ell$ turns" leaves out that only reducing elements are meant. The last clause of `HasSectorClauses` compares $A(I)$ with
   `jointCompression`, which contains only the compressions of the elements $Z$ of the interval algebra that commute with the projections
   $J_s\adj{J_s}$. For all elements the equality fails as soon as there are two sectors (docstring of `HasSectorClauses`, L68 §4). The notes of
   `uniform-inverse-sectors` list the short form, "without 'reducing'", among the sentences that may not be used, and the notes here say that
   this list holds word for word. The Lean type and the detailed text are right. The wording comes from the statement reader's proposal.
   *Repair, in both files:* "with equality of the interval algebras, as far as their elements reduce the image of the net, for arcs shorter
   than $\ell$ turns".
2. **nit**, notes, (4): "The relation of U and X says which dynamics is realised; the proof does not use it." This is true of the proof of
   `uniform-inverse-sectors.chiral`. The proof here does use it, in step 2.2, to meet the hypothesis of `chiral`. Write "the proof of chiral
   does not use it".
3. **nit**, statement, end of the fourth sentence: "on the object of every unit site that is a generating site". The object is the generating
   site, not the unit site. Write "on the object of every unit site whose object is a generating site".
4. **nit**, notes, (5): "the twist of ζ_i is e^{2πi s_i}" means θ_i with θ_i · itw(ζ_i) = 1 for the inverse twist of the library. That this is
   the ribbon twist is not proved there (docstring of `IsTwistMatching`). Half a sentence would do.

No blocker, no major. Findings 1 and 3 change the statement text, so enter them before the module is accepted and its hash is taken.
## Checked
**Texts against each other**, by a script, up to white space: the statement in `lamport.tex` is the one of the interface; the types of the two
module inputs are those of the outputs they name; the type of `main` and both input types stand in `scratch/law/G1/Sectors.lean`. Every
definition cited is declared, and every declared one is cited. I ran no Lean.

**Statement against the Lean type**, with `SectorData`, `IsCovariantSector`, `IsTwistMatching`, `SectorsRealised` and `HasSectorClauses` read
in `lean/CftAnyons/Defs/`.
- Order of the choices: $\cat$, $u$; $D'$ and the solution; $H$, $A$ and its five hypotheses; $X_0$; the list and the punctures; $\ell$ inside
  `SectorsRealised`. The text has the same order.
- "Fixed only up to a character": if $U$ and $U'$ both implement the rotations, $U'(x)\adj{U(x)}$ commutes with all $\pi_I(a)$, so it is a scalar
  $\chi(x)$ by irreducibility, and $\chi$ is a continuous character.
- "The vacuum representation with shifted energies matches every simple puncture other than the unit": with $c\ge0$, $X=\ee^{-c}X_0$ and
  $U(x)=\ee^{2\pi\ii cx}V(x)$ one has $\Ug{X}{2\pi x}=U(x)$ and $U(1)=\ee^{2\pi\ii c}$, so $c$ can be fitted to any twist of modulus one. This
  agrees with `exists_vacuum_matching`. The restriction to punctures other than the unit is needed here, since the vacuum sits at the unit.
- All ten findings of the statement reader are entered. The text on canonical rotations, $\ell$, the generating site and what is not claimed is
  true, apart from the findings above.

**Notes.** (1) to (5) name all fields of `IsCovariantSector` and `IsTwistMatching`. That $X$ commutes with $U$ follows from the relation of $U$
and $X$. Cor. 40 of KLM read on p. 27: covariance with positive energy for every representation on a separable space, as the notes say. What is
said on characters, on C₂-cofinite algebras and on the matching for Rep(A) agrees with §4 and §6 of `audits/2026-12-23-known-rational-nets.md`.
The two candidates are named as candidates and are not used in the proof. The reader's `all_hyps` exists in `scratch/reader-g1b/Hyp.lean`,
without `sorry`, with the content the notes give.

**Proof**, every step against the two inputs as stated.
- 1.1: `chiral` has exactly the hypotheses $\cat$, $u$ and generating site before its existential, so $D'$ and the solution do not depend on the
  net.
- 1.2: the five hypotheses of `fields` are the five of the statement; (a), (b), (c) are its three conclusions, with the last two exchanged. The
  rotations in (c) are $x\mapsto U(\NetRot{2\pi x})$, the `Rot` of `chiral`.
- 1.3, 2.1, 2.2: the hypothesis of `chiral` is over the list with the vacuum added. At the new index it is (b) at $t=2\pi x$, at $i$ the
  hypothesis of the statement. The factor $2\pi$ is right in both.
- 1.4: the spin of the added member is $0$ by definition, so the two families of spins agree index by index. In Lean a case split on `Option ι`.
- 1.5: all four hypotheses of `chiral` are met: completely rational vacuum net, sectors, rotations and heats, matching. The conclusion is that
  of `main` with the same $D'$, solution and $X_0$. The empty list is covered.
- QED: the quantifiers come in the order of the statement.

The prose proof gives the same argument and is right.
