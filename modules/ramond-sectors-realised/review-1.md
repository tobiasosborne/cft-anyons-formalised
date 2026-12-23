# Review 1 of ramond-sectors-realised
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at 3b6872af, with the partial Lean file of 5eec846a. The three types are right, the texts agree with them, and
every step of the proof is correct. The findings concern words only. Findings 1 to 3 change the interface, and so do
4 and 6 if they are taken up, so they have to be entered **before** `db.py accept`.

**The result is conditional today.** `ramond-sector.sector` is `open`: no review, no Lean. It carries everything about
the spin 1/16. All other module inputs are verified. Nothing of this module may be quoted before `ramond-sector` is verified.

## Findings

1. **minor**, `realised`, "Not claimed": the paragraph has no false sentence, but it is weaker than the one of the
   verified `majorana-sectors-realised`, and this is the statement that will be quoted. Missing:
   - *The puncture is a label.* "Only supplies punctures with the right twists" does not say how little that is. (e)
     holds at the same $\zeta_1,\zeta_2$ if both sectors are replaced by the vacuum representation with the energies
     shifted by $\frac12$ and by $\frac1{16}$: these data meet every hypothesis of `conformal-net-sectors.main`. Only (b),
     (c) and (d) say which sectors they are. The twist does not fix the puncture either: 32 of the 256 pairs (degree,
     character) of $\ZZ/16$ have twist $-1$, and 8 have $\ee^{2\pi\ii/16}$.
   - *The other punctures.* Outside the list only the lower bound of the Hamiltonians is said. A reader will
     otherwise take the vacuum and these two sectors for the whole low-energy content of the lattice model.
   - *Local observables.* On arcs shorter than $\ell$ the interval algebras are compared only for elements that
     reduce the image of the net.
   - *Fields.* No operator that changes the sector, such as $c(x)$, is said to be a limit of lattice operators.
   - *The Hamiltonians.* One term contains the whole matrix of the truncated energies, and the couplings grow.
   - *The general clause.* "Everything that uniform-inverse-sectors.chiral does not claim is not claimed here either"
     stands in `majorana-sectors-realised` and is absent here. The notes refer to these limits, the statement does not.

   *Repair*: add to the paragraph: "The punctures are labels that are matched by the twists alone: (e) holds at the same
   $\zeta_1,\zeta_2$ for the vacuum with its energies shifted by $\frac12$ and $\frac1{16}$, and only (b), (c) and (d) say
   which sectors these are. At all other punctures only the lower bound of the Hamiltonians is said. One term of the
   Hamiltonians contains the whole matrix of the truncated energies, and the couplings grow with the number of blocks.
   No operator that changes the sector is said to be a limit of lattice operators. Everything that
   uniform-inverse-sectors.chiral does not claim is not claimed here either."

2. **minor**, title (interface, `\modulehead` in both tex files, docstring of the Lean file): "two sectors of the real
   free fermion" is wrong. They are sectors of its *even part*. The periodic representation is not a local
   representation of the net of the fermion itself, and the odd part is no sector of it.
   *Repair*: "The vacuum and two sectors of the even part of the real free fermion, of spin one half and one sixteenth,
   on one sequence of lattice models for every bound on the arcs".

3. **minor**, title and "Words for outside" in the notes: "one sequence of lattice models" reads as one model for all
   $\ell$. The type gives a model for each $\ell<1$. (e) says it correctly, the quotable sentence does not.
   *Repair* of the sentence: "for every $\ell<1$ the vacuum and two sectors, of spin 1/2 and 1/16, of the even part of one
   real chiral free fermion are together the scaling limit of one sequence of lattice models". I advise "chiral": a reader
   in conformal field theory otherwise thinks of the two-dimensional theory, where 1/16 is a chiral weight and not the
   spin of the spin field.

4. **nit**, "that these three are all sectors of $A$, which is literature": no entry of `db/truths/` says so.
   `ising-net-fusion-rules` (blessed) has three inequivalent irreducible representations and not that there are no more.
   Write "that every irreducible sector of $A$ is equivalent to one of these three", without the remark on literature, or
   add an entry. The sentence of the notes that the fusion rules of $\ZZ/16$ are not those of the sectors is covered by that
   truth, for the net on the punctured circle. Mark it as literature that is not used.

5. **nit**, remark after the proof: "has no other relation to $A$" is a claim. Write "no other relation is used or claimed".

6. **nit**, (c): "cut at one turn whose point is not in $I$" can be read as "for some turn". The type has every such turn,
   the same for $x$ and $x'$. Write "cut at the same turn $a$, for every $a$ whose point is not in $I$". Same in <1>11.

7. **nit**, terms used without `\dref`: "irreducible covariant sector (of spin $h_i$)" in <1>7 and <1>12
   (`covariant-sector`, `sector-of-net`), "heat for $\omega$ and the unitaries" in <1>5 (`net-dynamics`), "finite index for
   one pair of arcs" in <1>6 (`circle-net-one-pair-finite-index`).

## Checked

By script: the type of every module input equals the type of the cited output, all 21 of them. I read the types of the
20 verified ones against their Lean files; `ramond-sector` has none. The statement in `lamport.tex` is that of the
interface. I built no Lean.

**The statement**

1. *Types against texts.* They agree clause by clause for all three outputs, apart from finding 6. In `realised` the order is
   $u$, $D'$, the solution, $\zeta$, with power, generating site, central solution, degrees and matching. Then come all Fock
   representations with $j,j_1,j_2$, and only then $A,X_0,\pi_i,V_i,X_i$. The lattice model stands inside `SectorsRealised`,
   so it depends on the net and on $\ell$. The text claims nothing else. `example` has no power, no degrees, no inequivalence and
   does not say that $A$ is the fermion net, and its text claims none of these. It is not met by a trivial net: there an
   irreducible sector has dimension one, the covering group is perfect, so $V$ is trivial and the weight is 0.
2. *Overstatement.* None of the forbidden words is claimed in the statement or the notes. They occur only in the
   negative. What a reader would wrongly conclude is in findings 1 to 3.
3. *(e) from `conformal-net-sectors.main`.* `SectorsRealised` puts the vacuum, with spin 0, at `none` and the unit puncture,
   and $S_s$ at $\zeta_s$. `main` asks for the matching of `fun o ↦ o.elim 0 fun s ↦ (S s).spin`. For
   ![(K₁,…,1/2), (K₂,…,1/16)] this is `![1/2, 1/16]` at each index, which is the matching of `cyclic-punctures.sixteen`,
   with $\zeta_1$ of degree 8 at spin 1/2 and $\zeta_2$ of degree 1 at spin 1/16. The conclusion is the last conjunct.
   *Twists*, from the definition of the inverse twist: the half-braiding is taken at the dual line, so for the pair
   $(g,\chi)$ it is $\chi(g)^{-1}$, and the matching says $\chi(g)=\ee^{2\pi\ii s}$. With $\chi(x)=\ee^{2\pi\ii x/16}$:
   $\chi(8)=\ee^{\pi\ii}=-1=\ee^{2\pi\ii\cdot1/2}$, $\chi(1)=\ee^{2\pi\ii/16}=\ee^{2\pi\ii\cdot1/16}$, and 1 at the unit.
   At 1/16 the opposite sign fails, so here the convention is tested, unlike for spin 1/2. The degrees 0, 8, 1 differ,
   so there are no morphisms between the three. The type does not name the character. Only the notes do.
4. *Same space twice in `example`.* Harmless. No hypothesis relates the two Fock representations, every member of the list
   carries its own space and maps, and no clause compares vectors of two members. The two actions on $H$ have weights 0 and 1/16.

**The proof**

5. *<1>1.* $\adj TT$ commutes with all $\pi_I(a)$ and $T\adj T$ with all $\pi'_I(a)$; both sectors are irreducible.
   $\mu T=T\adj TT=\lambda T$ and $\lambda\norm{\xi}^2=\norm{T\xi}^2$ give $\lambda=\mu>0$, so $W$ is unitary from $K$ onto $K'$.
   `class` asks for both sectors, $W\colon K\to K'$ and $W\pi_I(a)=\pi'_I(a)W$, which is this direction. It needs no weight:
   it gives "$h$ is the weight of $V$ iff it is that of $V'$" for every $h$. Uniqueness of a least element ends it.
6. *One net.* Only `majorana-even-net.net` produces a net. Haag duality, strong additivity, split property and two-interval
   index take any net on the circle with these arc algebras. Diffeomorphism covariance, the odd part and the sector 1/16
   take any `LocalMobiusNet` with these algebras and (iii). I compared (iii) in the four types: the same quantifiers over
   $m,r,W$, the same iff over all $S$ and $x$, the same order of the hypotheses and the same conclusion
   $jU(m)x=Wjx$. `majorana-split.split` needs $F$ and $H$ in one universe, as `realised` has it.
7. *<1>5.* $S$ runs over the finite sets with an even number of elements, $\emptyset$ included. $E_S\ge0$, zero only for
   $\emptyset$, and the sum over even sets is part of the one over all finite sets. $E_S=\sum_{n\in S}n+\abs S/2$ is a natural
   number, since $\abs S$ is even. The proof does not use this, and no input asks for it. It has to be true because
   $\NetRot{2\pi}=1$. Multiplicities by computer, from the lowest weight in steps of 1:
   $H$ (from 0) 1,0,1,1,2,2,3,3,5,5,7,8; $K_1$ (from 1/2) 1,1,1,1,2,2,3,4,5,6,8,9; $K_2$ (from 1/16) 1,1,1,2,2,3,4,5,6,8,10,12.
8. *<1>8.* `spatial-split-from-split-property.main` asks for a separable $H$, a rotation group of the net, strong
   additivity, Haag duality and the split property. All are there. The six fields of `IsRotationCovariant` follow
   from $U$, with $\NetRot{2\pi}=1$ for the period. `circle-net-consequences.irreducible` asks for the spatial split and Haag
   duality only. Its conclusion is the hypothesis of `mobius-sector-vacuum.vacuum`.
9. *<1>12.* `conformal-weight.heat` gives a covariant sector for the rotations `fun x ↦ A.U (mobiusRot (2πx))`, which is `Rot`
   of `main` word for word, with the unitaries `fun x ↦ V (rot x)`, which are those in the list. The spin is $h$, and the
   full turn $\ee^{2\pi\ii h}$ is a field of that structure. The rotation by $x$ turns projects to $\NetRot{2\pi x}$. On weight
   $a$, $X_i=\ee^{-a}$ gives $\Ug{X_i}{2\pi x}=\ee^{2\pi\ii ax}$, as in the definition of the weight spaces.
10. *<1>13.* The operators go $K_1\to H$, $K_2\to H$, $K_2\to K_1$, and <1>1 is used with the source first: weights
    $(\frac12,0)$, $(\frac1{16},0)$, $(\frac1{16},\frac12)$. The vacuum has $\pi_0(a)=a$ and weight 0 from <1>9. The other three
    directions follow by adjoints.

*Shifted vacua in finding 1*, by hand: $(H,\mathrm{id},\ee^{2\pi\ii sx}R(x),\ee^{-s}X_0,s)$ with $s>0$ is irreducible and
covariant, has the full turn $\ee^{2\pi\ii s}$, a positive injective contraction of finite trace as heat, and rotations
$\Ug{\ee^{-s}X_0}{2\pi x}$. The review of `majorana-sectors-realised` has the case $s=\frac12$ in Lean.

*The Lean file at 5eec846a* follows this proof. It has `inequivalent` complete, and `realised` for any given sector of
weight 1/16, so it does not use `ramond-sector` yet. I read it and did not build it. It took the separability of $H$ from
`heat-separability`, which is not an input. While I wrote this, the working tree went back to the countable basis of
<1>8, and `db.py check` passes again.

**Not checked**: the proof of `ramond-sector` and of the verified inputs. I compared the statement of `ramond-sector.sector`
with the definitions of the cut and of the periodic vectors: the norms fit, $\norm x=\norm f=\norm k=\norm y$, and $k$ is real.
