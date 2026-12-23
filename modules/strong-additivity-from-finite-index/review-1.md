# Review 1 of strong-additivity-from-finite-index
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT

No blocker, no major. The statement is true, the type says the same as the words, and every step holds given the inputs. Not verified in
Lean today: `point-charge-trivial` and `two-arc-gap-index` (draft), `point-dilation` (open), `finite-index-relative-commutant`,
`intertwiner-space-finite` and `arc-algebra-factor` (accepted). Their statements were taken as given.

## Findings
1. **minor**, interface, hypothesis `hHaag`: it is not needed. `mobius-net-haag-duality.main` is verified and gives Haag duality for
   every `LocalMobiusNet`, without any hypothesis. Repair: drop `hHaag` and Haag duality from the statement, add that output as an
   input, and cite it in <2>1 of <1>5. The notes then need two changes: Haag duality is no hypothesis, and "nor modular theory" holds
   only for the argument of this module. It goes together with finding 1 of point-charge-trivial.
2. **nit**, <1>1: the unit vector $e$ needs $H\ne0$. Say that the vacuum has norm one, as <2>5 of <1>4 does.
3. **nit**, <1>1, hint for Lean: the public `HilbertTensor.exists_eq_map_one_left` (`Defs/TypeIFactor.lean:82`) is too weak, it asks
   for commutation with every $c\otimes1$. The slices exist as private declarations `slice`, `inner_slice`, `eq_zero_of_slice` and
   `slice_mul` in `Results/Nets/IntertwinerSlices.lean:176-206`. Move them to a shared file rather than write them again.
4. **nit**, <1>3 <2>1 and <1>4 <2>1, hint for Lean: the arcs $V,K,Q,K_i$ come from `ProperArc.turnArc_of_cut`, `closure_ofTurnIoo` and
   `ofTurnIoo_sdiff_singleton`, all in `Defs`, so the interface needs no further module. That $J_1,J_2$ are the two sides of $p$ is proved in
   `Results/Nets/FixedPointAdditive.lean:50-72` as the private `exists_cut` and `disjoint_of_cut`.

## Checked
- **Circularity.** Of all modules below this one only `split-arc-algebras` has an output with strong additivity in its type. That is
  `scalars`, and it is not used. `isometries` asks for `HasSplitProperty`, nonscalar arc algebras and a separable space only. No input has a
  completely rational net as a hypothesis. The graph has no cycle.
- **Types.** The type of each of the nine module inputs is that of the output it cites, compared as text.
- **<1>1.** Re-derived. $S$ need not be closed under adjoints.
- **<1>3.** The gaps of $I$ and $V$ are $J_1$ and $K$, and $M\subseteq D$ because $K\subseteq J_2$. $A(I)\cup A(I)'$ has only scalars in its
  commutant, since that commutant is the centre of $A(I)$. So $P$ is a factor, and `finite-index-relative-commutant` is applied to
  $P\subseteq D$, not to $A(I)\subseteq M$. This is right, because the expectation onto $A(I)$ comes only in <1>4. $T$ is invariant under
  the unitaries of `point-charge-trivial`, and both halves of its hypothesis on $T$ hold.
- **<1>4.** Uses <1>3 for a different cut, $(Q^c,p,Q\cap J_1,Q\cap J_2)$, whose arc is $Q^c$ and whose complement is $Q\ni p$. <1>3 does not
  use <1>4. $E(bx)=bE(x)$ is used for $b\in A(Q\cap J_i)\subseteq P$ and $x\in M\subseteq D$, inside the domain. The restriction of $E$ to
  $M$ keeps every field of `IsNormalExpectation`, with range $A(I)$, and the constant.
- **<1>5.** $\overline{I_0^c}=\complement I_0$ is disjoint from $\overline{J_0}$. $G$ has the form that `IsTypeIFactor` asks for, with
  $K_1=K_2=H$ in the universe of $H$. $G\subseteq A(I_0^c)'=A(I_0)$ is Haag duality for $I_0^c$.
- **<1>6.** The hypothesis of `intertwiner-space-finite` on $M\cap N'$ is <1>3. $m\in T$ is the expansion of $nm\in M$. $u$ commutes with
  $\theta(n)$ because $\theta(n)\in N$. The space $T$ does not depend on $u$, and it is chosen once.
- **QED.** The definition of strong additivity in Lean takes any $I_1,I_2$ with $I\setminus\{p\}=I_1\cup I_2$, and the point at infinity
  is allowed. That is a cut for $I^c$. Both inclusions are proved.
- **Dimension one** is treated on its own, `finrank = 1`. For infinite dimension `finrank` is 0, so `reeh-schlieder.nonscalar` applies. A
  finite dimension above one is excluded by the spatial split, and nothing in the proof depends on that.
- **Literature.** The statement was compared with what the audit of 2026-12-23 reports of Longo and Xu, Theorem 5.3. I did not open the paper.
