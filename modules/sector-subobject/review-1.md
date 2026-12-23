# Review 1 of sector-subobject
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23. Read in the working tree on top of a6bdc133.
Verdict: ACCEPT

Both outputs are true as stated and every step is right. No blocker, no major. The two minors concern the hypothesis that no
arc algebra is scalar: `main` does not need it, and the reason that the module gives for it is false.

## Findings

1. **minor**, output `main`, hypothesis `hA`: it is superfluous. Suppose that some proper arc $M$ has $A(M)=\CC\one$. Take a bounded
   arc $L_0\subseteq M$; by isotony $A(L_0)=\CC\one$. As $\eta$ is transportable there are $\eta'$ localised in $L_0$ and a unitary $u$ with
   $u\eta(a)=\eta'(a)u$. As in ⟨1⟩13 ⟨2⟩1, $p'=up\adj u$ is a nonzero projection and an intertwiner from $\eta'$ to $\eta'$, and
   `line-intertwiners.local` gives $p'\in A(L_0)=\CC\one$. So $p'=\one$ and $p=\one$. Then $w=\one$ works: the map is $\eta$, which is
   transportable, and it is localised in $I$ because it is localised in $I_0\subseteq I$.
   Repair: drop `hA` from `main` and add this case as one step before ⟨1⟩12. ⟨1⟩12 and ⟨1⟩13 then keep `hA` as an
   assumption of the other case. If the orchestrator prefers to keep the interface, the statement is still true, only weaker
   than what the argument gives.
2. **minor**, `notes` of `module.toml`: "A net with scalar arc algebras is excluded: there p in main can be any projection and no
   isometry with range p need exist" is false for `main`, by finding 1. If all arc algebras are scalar, Haag duality even gives
   $\BH H=\cmt{(\CC\one)}=A(\NetArcCompl I)=\CC\one$, so $H$ has dimension one and $p=\one$. The sentence is true for the output `isometry`,
   which does need `hA` (example below). Repair: "`isometry` needs that no arc algebra is scalar: let $A(J)=\BH H$ if the
   half-open arc $[a,b)$ of $J=(a,b)$ contains a fixed point $x$, and $A(J)=\CC\one$ otherwise, on a space of dimension two."
3. **nit**, ⟨1⟩1, ⟨1⟩2, ⟨1⟩3, ⟨1⟩9: the interface declares `compactly-inside`, `complementary-circle-arc`, `net-affine-interval`,
   `type-i-factor` and `circle-net-line-duality`, and the proof never cites them. They belong in ⟨1⟩1 (interpolation, in place of the
   detour through `split-property`), ⟨1⟩3, ⟨1⟩2 (in place of `bounded-arc`), ⟨1⟩3 and ⟨1⟩11.
4. **nit**, ⟨1⟩7: the vector $\eta\in P$ has the name of the endomorphism of `main`. Call it $\xi$.
5. **nit**, for Lean: ⟨1⟩1 is `ProperArc.exists_compactlyInside_between`. ⟨1⟩2 is proved as a private theorem
   in `FixedPointSplit.lean` (`exists_disjoint`) and in `SplitFromTraceClass.lean` (`exists_le_disjoint`), from
   `CompactlyInside.exists_turns`. Make one of them public instead of a third copy.

## Checked

I read the Lean definitions of the arcs, the net, the split property, type I factors, normal maps, localised and transportable
endomorphisms against the database texts and the types in `scratch/index/g19/Types.lean`. I ran no build.

**⟨1⟩3 to ⟨1⟩5.** The complement of $I$ is closed and contains $\NetArcCompl I$, and it lies in the open complement of $\overline{I_1}$,
which lies in $\NetArcCompl{I_1}$. So $\NetArcCompl I$ is compactly inside $\NetArcCompl{I_1}$, and the split property is applied in the
right order. $F$ commutes with $A(I_1)$ by locality for $\NetArcCompl{I_1}$ and $I_1$, and both $A(I_0)$ and $A(K)$ lie in $A(I_1)$. $s_n$
commutes with $p$ for another reason, $K\cap I_0=\emptyset$, and the proof says so.

**⟨1⟩7, ⟨1⟩8.** $\pi$ is a compression, multiplicative only where $a$ commutes with $p$, and the proof claims it on $F$ only. It is
continuous for pointwise convergence on all of $\BH H$, so `IsNormalOn F π` holds for every radius. The identities for $t_n$ use
$ps_n=s_np$ and $as_n=s_na$ and nothing on $\adj{s_n}$.

**⟨1⟩9.** I matched the proof with the type of `factor` hypothesis by hypothesis; all are supplied, `Nontrivial K` by $p\ne0$. The
statement of `factor` is true: a normal unital representation of $\BH{K_1}\otimes\one$ on $K$ is a multiple of the identity
representation (the minimal projections of a countable orthonormal basis sum strongly to $\one$ in the unit ball), the $s_n$ and
$t_n$ make both multiplicity spaces infinite-dimensional, and both are separable. For $H=0$ its hypotheses contradict $K\ne0$.

**⟨1⟩10.** $w$ commutes with $F\supseteq A(\NetArcCompl I)$. Haag duality for the arc $\NetArcCompl I$ reads
$A(\NetArcCompl{(\NetArcCompl I)})=\cmt{A(\NetArcCompl I)}$, and the complement is involutive. That is what is used.

**⟨1⟩11, ⟨1⟩12.** `line_duality` is true: Haag duality for $J$, strong additivity of $\NetArcCompl J$ at the point at infinity, and
inner continuity of the two half-lines, whose compactly contained arcs are bounded. `local` is applied with three times $I_0$, which
is bounded because $\eta$ is localised in it. I redid the clauses of `localised-endomorphism` for $\sigma$. Transportability of
$\eta$ is not used, and ⟨1⟩13 relies on that for $\eta'$.

**⟨1⟩13.** The middle third is compactly inside $L$. $w'$ comes from ⟨1⟩12 for $\eta'$, $L_0$, $L$, $p'$, and $w$ is the given one, so
no compatibility between them is needed. I recomputed $\adj vv$, $v\adj v$ and both sides of ⟨2⟩4. $u$ and $v$ do not depend on $J$.

**Hypotheses.** In `isometry` all are used. `hA` is necessary there: the net of finding 2 on $\CC^2$ is isotonic and local, it is
Haag dual since exactly one of $[a,b)$ and $[b,a)$ contains $x$, and it has the split property with $F=\CC\one$ or $\BH H$. A projection
of rank one in $A(I_0)=\BH H$, $x\in I_0$, is not the range projection of an isometry. This net is not inner continuous, so it
does not touch `main`. In `main`, `hadd` and `hin` enter only through line duality, `hI` only through the localisation in $I$, `ht` only
through ⟨1⟩13, and `hA` is not needed (finding 1).

**Edge cases.** $H$ of dimension one: `hA` fails, and without it $p=\one=w$. $p=\one$: the proof gives some unitary $w\in A(I)$, which
need not be $\one$, and the outputs are right. $p=0$ is excluded, as it must be, since $\adj ww=\one\ne0$.

**Not empty.** The net $A(J)=\BH{\Gamma(L^2(J))}\otimes\one$ on the Fock space $\Gamma(L^2)$ over the circle satisfies all hypotheses on
the net (on paper). For isometries $s_1,s_2\in A(I_0)$ with $s_1\adj{s_1}+s_2\adj{s_2}=\one$ and $\adj{s_i}s_j=\kron ij\one$ the map
$\eta(a)=s_1a\adj{s_1}+s_2a\adj{s_2}$ is localised in $I_0$ and transportable, and $p=s_1\adj{s_1}$ is an intertwiner with $0\ne p\ne\one$.
