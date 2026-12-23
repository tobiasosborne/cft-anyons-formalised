# Review 1 of localised-odd-sector
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at e031ffd6.
Verdict: ACCEPT

No blocker, no major. Two minors, both for the orchestrator (interface). No step of the proof has to change.

## Findings
1. **minor**, interface, output `family`: the declaration `CftAnyons.IsEvenPart.exists_charged_family` is already on `main`,
   in `lean/CftAnyons/Results/Nets/MajoranaOddSector/ChargedFamily.lean`, with this type and a complete proof. That file
   belongs to the verified module `majorana-odd-sector`. Repair: move the file to this module, do not prove it again. Then
   `majorana-odd-sector` imports this module and needs `localised-odd-sector.family` (and `commutant`, `intertwiner`, if they
   become corollaries as planned) as inputs, likewise `majorana-odd-weight` for `sector`. That changes the locked interfaces of
   two verified modules, so it goes through the advisor. No cycle arises: nothing here depends on either of them.
2. **minor**, interface: the input `even-algebra-rules.commutant` is used in neither `lamport.tex` nor `prose.tex`. It is a
   remnant of `majorana-odd-weight`; here (c) of `family` replaces that argument. Repair: delete the input.
3. **nit**, preamble, <1>2, <1>8: three notions are used and not cited: the turn point (`circle-turn-point`), the image of a
   real interval as an arc (`net-affine-interval`, which is the claim of <1>2 that $I$, $J$, $L$ are arcs), and normality
   (`normal-map`). Repair: declare and cite them.
4. **nit**, `statement` of `sector`: it does not say that $g$ in $gS$ and in $U(g)$ stands for its class in the Möbius group,
   nor that the formula for $u(g)e_k$ is for all $\theta$ and $k$. The type says both, and so does the text of
   `localised-even-net.net`. Copy that wording, in both files.
5. **nit**, `statement` in `module.toml`: raw `j^*` where the macro is `\adj{j}`.
6. **nit**, `Statement.lean`: it has `sector` and `intertwiner`, not `commutant` and `family`. The type of `family` elaborates,
   since it is the one on `main`. `commutant` was not checked by Lean. The file contains `sorry` and is no part of the
   layout of AGENTS.md. Remove it when the module goes to Lean.
7. **nit**, `tex/all.tex` is stale by `db.py check`. Run `db.py build` when landing.

## The steps the prover is least sure of
**<1>2 is right.** $I$, $J$, $L$ are open, connected, nonempty, and the image of $(1,2)$ is open and in all three complements.
The image of $[0,1]$ is compact, hence closed, and is the closure of $I$. $I'$ is the complement of that closure, so only the
points $0$ and $1$ are missing from $I\cup I'$. $L$ is open and disjoint from $I$, so it lies in the interior of
$I^{\mathrm c}$. Then $f_0$ comes from $V(I)$ and $g_0$ from $V(L)$ by monotonicity. Monotonicity is (i) with an empty
difference. <1>1 needs interior points of the set and of its complement, and has both for $I$, $I^{\mathrm c}$ and $L$.

**<1>3 is right.** (ii) is used for $\emptyset$, for $I$ and for the first set $I$ of the union. All three have measurable (open)
sets of turns, and the field `union` asks for measurability of the first set only. $V(\emptyset)$ lies in $V(I)$ and in
$V(I^{\mathrm c})=\rperp{V(I)}$, so it is $0$, and $V(C)=h$. $C\setminus(I\cup I')$ has two points, so (i) gives
$h=V(I\cup I')$, the closure of the sum. For Lean, remark (2) is the shorter way, and it is right: $I^{\mathrm c}\setminus I'$ has
two points, so $\rperp{V(I)}=V(I^{\mathrm c})\subseteq V(I')$, and `exists_add_mem_orthogonal` and `commute_field_mul_field` in
`MajoranaOddSector/ArcCommutant.lean` are already stated for general $h$ and general sets.

**<1>10 is right.** The chain in <2>2 uses, in this order, $jR=Wj$, the choice of $v_I$, $Wc(f)=c(uf)W$, and $Wj_1=j_1U$.
`odd-part-rules.transport` (b) asks only for the two orthogonality conditions and the two relations $jV=c(g)j_1$; it asks for no
norm of the vectors. `even-algebra-rules.covariance` takes $R\colon h\to h_2$ as a bare map, so $u$ fits. $u$ need only be
unitary for <2>1. $W\Omega=\Omega$ is not needed, and the statement rightly does not ask for it. The Lean proof on `main` is this
argument.

## Checked
1. **Satisfiable together.** The hypotheses of `sector` on $A$, including the one on $U$, are word for word clauses of
   `localised-even-net.net` (verified) for the same $V$, $u$, $e$, $E$, $c$, $j$. That output does not need the heat sum. The remaining ones, the heat sum
   and the least energy, hold for one and for $n$ fermions with $E=n+\frac12$ (see the review of `multiplet-odd-sector`). A
   suitable $j_1$ exists, the inclusion of the orthogonal complement. No contradiction between the two matrices $\pm g$: their
   implementers differ by the parity, which is $1$ on $j(H)$.
2. **Edge cases.** $h\ne0$ is asked where it is needed (`commutant`, `intertwiner`; for $h=0$ the first is still true, since
   $F$ has dimension one, so the hypothesis costs nothing) and follows from the index $k_0$ in `sector`. In `family` the unit
   vector forces $h\ne0$ too. $u(-\one)=-\one$ forces every $E_k$ into $\frac12+\ZZ$, so with $E_k\ge0$ the weight is at least $\frac12$.
   This agrees with remark (1).
3. **Type against text.** All four outputs compared clause by clause, with the definitions unfolded. No semantic
   difference: quantifiers, the order in (c) of `family`, `¬ Even` for "odd number", $2\pi x$ against $\theta/2=\pi x$,
   `IsLeast` for the weight. `statement` and `lamport.tex` agree word for word up to `\adj` (by script).
4. **Inputs.** All twelve module inputs are `verified`, and their types here equal the outputs of their modules (by script).
   Every hypothesis they ask for is supplied where they are used. The basis clause is applied to $r_{\rho_x}$, $W_{\rho_x}$ with $W\Omega=\Omega$ and the
   field relation from <1>13. The continuity clause of `unitary` is for any topological space, here the covering group.
5. **<1>4 to <1>6.** Both threefold products are right, each bracket has its two vectors in one of $V(I)$, $V(J)$, $V(I')$.
   <1>6 needs invariance of the range of $k$ under all $c(f)c(g)$, $f,g\in h$, and gets it from `even-algebra-rules.odd_part` in
   both uses. It does not need anything on the range of $l$.
6. **<1>7 to <1>9.** Compatibility for $I\subseteq J$ uses the transport for the set $V(I)$, for which $g_J$ is admissible by
   monotonicity. Each $\pi_I$ is a conjugation, so normality on norm balls is clear.
7. **<1>12 to <1>20.** The fields of `IsMobiusSector` are all met, for `A.toCircleNet` and all proper arcs. $[p]I$ is the
   direct image by the definition of the action, so $r_pV(I)=V([p]I)$ is the hypothesis on $u$ plus surjectivity of $r_p$.
   $T$ is defined through $g_p$, so no choice of sign is made.
8. **<1>21 to <1>28.** Re-derived. $x=1/(2(a-E_S))$ gives the factor $-1$. Finiteness of $D_a$ uses $t=1$ and holds for all
   real $a$. The bound over finite sets of $a$ gives summability over $\RR$, as the terms are nonnegative.
9. **<1>30.** $\pi_I$ is an arbitrary map there, and only its values on the generators are used, which lie in the even
   algebra. $jT$ has its values in $j(H)\cap j_1(K)=0$.

No step needs a new idea, and no fact is used that is not a cited input or elementary. Not done: no Lean build, no
numerical check.
