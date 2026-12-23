# Review 1 of majorana-sectors-realised
Reviewer: Claude Opus 5.6 (xhigh). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

Read at d6cd81bb, with the Lean text at 70b3436f of the branch `t3/uniform-inverse-sectors`. While I read, another
agent changed the wording of `uniform-inverse-sectors` in the working tree. The types of its outputs did not change.

The statement is true if `sector-lattice-limit.limit` is, which is accepted and not verified, and the steps are
correct. It does not hold for a trivial reason. All findings are minor, but findings 1 to 3 change the interface, so
they have to be entered **before** `db.py accept`. Finding 1 is the one that matters.

## Findings

1. **minor**, both outputs, (a): nothing says that the heat $X_0$ of the vacuum generates the rotations of $A$. The
   type gives $U(x)=\Ug{X}{2\pi x}$ for the odd part only. For $X_0$ there is only `IsCompletelyRationalVacuumNet`,
   whose field `dynamics` asks that $X_0$ commutes with the rotations. So the output also holds, conjunct by conjunct,
   with $X_0=Y^2$, where $Y$ is the heat that does generate the rotations: a model whose vacuum runs at twice the
   speed of its odd part. I proved this in Lean from the same inputs (`R.doubleSpeed`, see Checked). A reader takes
   from "the vacuum and the odd part on one lattice model" and from "the energies of these two representations" that
   both have the same time evolution. Step <1>3 proves it, and the output drops it.
   *Repair*: add to (a) "and $R(x)=\Ug{X_0}{2\pi x}$ for every $x\in\RR$", and to both types the conjunct
   `(∀ x : ℝ, (Rot x : H →L[ℂ] H) = stripUnitary X₀ (2 * Real.pi * x))`, proved by `fun x ↦ hstrip _`. I advise adding
   `j A.vacuum = Ω` to `realised` too, as `majorana-completely-rational.realised` has it. The proof discards it with
   `-`. The version with both conjuncts elaborates (`R.strengthened`).

2. **minor**, `realised`, "Not claimed": the paragraph leaves out what a physicist will assume, or has it only by
   reference to `uniform-inverse-sectors.chiral`. Say in the paragraph itself:
   - *Fusion and braiding*: nothing is said, in particular not that the odd part times itself is the vacuum. The field
     $c(f)$, which exchanges the two parts, is not said to be a limit of lattice operators.
   - *Completeness*: "not said to be complete" reads as an open point. By the notes the list is known to be incomplete
     (spin 1/16), and no simple puncture of $\cat$ has that twist. So the sectors of $A$ do not realise $Z(\cat)$, and
     this is not an instance of the hypothesis of the north star. Say so, marked as literature that is not used.
   - *The puncture is a label*: "the choice of $z$ rests on the twist alone" is right but weak. (d) holds word for word
     at the same $z$ for the vacuum with its energies shifted by $\frac12$ in place of the odd part
     (`R.shiftedVacuum`, in Lean). Only (b) and (c) say that the sector is the odd part.
   - *One model for each $\ell$*: "one lattice model, for every bound $\ell<1$" in the docstring, and the title, read as
     one model for all $\ell$. Write "for every $\ell<1$ there is one lattice model for both".
   - *The other punctures*: at the two other simple punctures only the lower bound of the Hamiltonians is said.

3. **minor**, `realised`, "Not claimed", last sentences, and the docstring. "The letters and the Hamiltonians of the
   lattice model are built from the energies [...]; they are not derived from $\cat$" is wrong for the letters. They
   are orthonormal copies in $Y^{\otimes m_k}$ of the unit and of the objects of the punctures and the probe
   (`SectorSchedule.letters`, `Defs/SectorModel.lean:97`), so they do come from $\cat$ and from the list of punctures.
   From the net come the numbers $n_k,d_k,c_k$ and the energies in the program term. "The model is not a known spin
   chain" is a claim about a model of which the type only says that it exists.
   *Repair*: "The energies of the two representations are put into the Hamiltonians as programs and not derived from
   $\cat$; one term contains the whole matrix of the truncated energies, and the couplings grow with the number of
   blocks. No relation to a known spin chain, in particular to the Ising chain, is claimed." The part on the term and
   the couplings is in the docstring of `exists_hasLatticeClauses_majorana` and is missing here.

4. **minor**, on the definition `sector-model` and not on this module: the field `V_eq` ("one rule for the stage
   isometries at all listed punctures") says nothing for simple punctures without morphisms between them, so nothing
   for any list that satisfies `IsTwistMatching`. The blocks of the stage algebra at such punctures are independent:
   the families in the proof of `puncture-projection.surjective` vanish at every puncture disjoint from $p$. So for any
   $D$ whose postcomposition is isometric, such as the insertion of the vacancy, and any isometries $V_s$ there is a
   unitary $G$ with $V_s=\pi_s(G)\,D_*$ for all $s$. (On paper, not in Lean.) Nothing depends on it, but the docstring
   and the entry should not present it as a tie between the sectors.

5. **nit**, notes: this example does not test two conventions. At spin $\frac12$ the phases $\ee^{\pm\ii\pi}$ agree, so
   a wrong sign between spin and inverse twist would go unnoticed. Both punctures are their own dual, so the
   question whether the puncture carries the label of the sector or its dual does not arise either.

## Checked

**Question 1: can (d) hold for a trivial reason?** I unfolded `SectorsRealised` to the stage algebras. By clause:

| Attempt | What excludes it |
|---|---|
| zero maps, $G_s$ zero or of finite dimension | $J_s\colon K_s\to G_s$ is an isometry and $K_s$ has infinite dimension; $\adj{T_{s,k}}T_{s,k}=P_{s,k}\to\one$ |
| constant sequence | $n_{k+1}=2n_k$; the ring spaces have finite dimension and $X_s$ has infinite rank |
| Hamiltonian that ignores the sector | `isSiteHamiltonian` fixes $h_k$ by the energies $E_{s,k}$, which `exp_neg_E` ties to $X_s$; clause (1) has the heat of the ring at $\zeta_s$ converge to $X_s$ in trace norm |
| limit of the vacuum in place of the odd part | $\lVert X_0\rVert=1$ and $\lVert X\rVert=\ee^{-1/2}$. Finite spins of spin $t$ force $U(1)=\ee^{2\pi\ii t}$ (`R.turn_of_spins`, in Lean without `sorry`), so the vacuum has none of spin $\frac12$ |
| two unrelated models side by side | common $\alpha_k$, $h_k$ and letters, with local terms and arc algebras that act by one endomorphism at all punctures; the second half of clause (5) excludes the pair $(a,0)$ on short arcs |
| no use of the net | the lifts of the tower converge to $a$ and to $\pi_I(a)$; the first half of clause (5) asks for $a\oplus\pi_I(a)$ in the joint algebra for every $a\in A(I)$, and $A(I)$ is not commutative |

Clause (4) with $q_k=n_k$ is one full turn of the ring. It gives $+\one$ at the unit and $-\one$ at $z$, from one
stage rotation.

*Empty or automatic for these two punctures*: `V_eq` (finding 4). The irreducibility of $\sigma_s$ holds at every
simple puncture, because the stage algebra maps onto all operators of its ring space
(`stagePunctureProjection_surjective`); it says nothing about $\pi$, whose irreducibility is in (c). The lower bound
(2) follows at the two listed punctures from the heats and $X_s\le\one$; its content is at the other punctures.

*Excluded by nothing*: that the energies are put in; that $z$ is only a label with the right twist (shifted vacuum);
and, until finding 1 is entered, a vacuum at another speed.

**Question 2: truth and fit.** One existential $A$ serves (a) to (d), and `Rot` is the same function everywhere.
$\Ug{X}{t}$ is $\ee^{\ii tE}$ on energy $E$, so $U(x)=\ee^{2\pi\ii xE}$, which matches $\theta=2\pi x$ in the
hypothesis on $W$ and $r$. On $b_S$ with $|S|$ odd, $U(1)=-1=\ee^{2\pi\ii/2}$, and $(-1)\cdot(-1)=1$ is the matching.
The energies $\sum_{n\in S}(n+\frac12)$ over odd $S$ have the multiplicities 1, 1, 1, 1, 2, 2, 3, 4, 5, 6, 8, 9 from
$\frac12$ upwards, over even $S$ 1, 0, 1, 1, 2, 2, 3, 3, 5, 5, 7, 8 from 0: the known characters of weight $\frac12$
and 0 at central charge $\frac12$. $j_1$ has the odd part as its range, which is what the basis needs. By hand, the
four simple punctures $(g,\chi)$ of $\{1,-1\}$ have inverse twist $\chi(g)$: three times 1 and once $-1$. So in this
category the twist does determine $z$ up to isomorphism. $F,H,K$ share one universe, as `net` and `SectorData` need;
`example` uses universe 0. $u$, $D'$, the solution and $z$ stand before the Fock representation in the type, as the
prose says.

**Question 3: prose against types.** Clause by clause they agree for both outputs, apart from findings 2 and 3. The
$b_S$ are any Hilbert basis with these eigenvalues, and the prose does not say more. `example` is not met by the trivial
net, because there every sector has a nonzero intertwiner to the vacuum. The type of `realised` in the interface and in
the Lean file is the same text, and both interface types elaborate as the types of the two theorems. The statement in
`lamport.tex` is that of the interface.

**Question 4: the steps.** The nine input types equal the outputs of the cited modules word for word. All are verified
except `uniform-inverse-sectors.chiral`, which is accepted. <1>1 to <1>8 are correct and the hypotheses of the inputs
are met: <1>3 at $\theta=2\pi x$ gives the hypothesis on rotations in <1>4, (a) turns $A(I)$ into the even algebra in
<1>5, and <1>6 has the heat identity for both members, from <1>3 and <1>4. In <1>8 the orthogonal complement is closed,
so $K$ is complete.

**Lean.** Both theorems elaborate. They use `sorryAx`, only through the placeholder for `sector-lattice-limit.limit`.
My files are in `lean/scratch/` of the worktree `sectors-theorem` and not tracked: `ReviewMSR.lean` (types, axioms),
`ReviewMSR2.lean` (`R.strengthened`, `R.doubleSpeed`), `ReviewMSR3.lean` (`R.shiftedVacuum`), `ReviewMSR4.lean`
(`R.turn_of_spins`). The middle two rest on the same placeholder.

**Not checked.** The proof of `sector-lattice-limit`, and the proofs of the verified inputs. The sector of spin 1/16 is
taken from the notes of the module; I did not look it up in a source. Finding 4 is an argument on paper.
