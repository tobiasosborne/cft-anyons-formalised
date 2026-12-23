# Review 1 of majorana-ring-net
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (xhigh). Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, `module.toml`, notes. They describe words and a rescaling to ‖A_r‖ ≤ ‖P‖. The proof uses the algebra D(I) of the operators with lattice approximants, and it rescales only once, in <2>4 of <1>11. Bring the notes in line.
2. **nit**, <1>13. `majorana-ring-site` is a declared input but is never cited. Cite it here, where the vectors $\RingSite{r}{x}$ are used.
3. **nit**, for the Lean prover, <1>8. State Λ(J, P) as a predicate on the two sequences, closed under sums, multiples, products and adjoints. The adjoint version of <1>9 is then the same lemma again.

`sampled-fields.dense` is not accepted yet. It has to be accepted first. My review of it says ACCEPT.

## Checked

**Statement.** It makes item 3 of F5.6 precise: the algebra of the arc on the even part consists of the bounded strong* limits of the lattice algebras. The converse and `weak` are new, and the notes say so.
- The hypotheses can be met: w_r is a complex-linear isometry, so U_r and V_r exist (`fock-isometry`).
- *Edge cases.* r = 0 gives K_0 of dimension one. T = 0 forces A_r = 0. The bound can hold at every r because A_r = 0 is allowed at the early stages.
- `weak` needs both conditions on l. Without NeBot the hypothesis is empty, and without l ≤ atTop finitely many stages would decide. The interface has both.

**V_r V_r^* → 1 and separability, <1>2 to <1>4.** V_rV_r^*V_r = V_r gives the factor 2 in <2>1. The approximants of a word are words of the same length in the fields of w_r h_{i,r}, applied to U_rΩ_r = Ω, and k = 0 is the vacuum. The range of j is by definition the closure of these words, so D_0 is dense in H. Then the countable union of the V_r(K_r) is dense. Separability is derived, not assumed.

**The algebra with approximants, <1>5 to <1>10.**
- The approximants are pairs (X_r, Q_r) with V_rX_r = Q_rV_r, the same for the adjoints, and Q_r → P in **norm**. So products need no strong* argument: V_rX_rX_r' = Q_rQ_r'V_r, and the adjoint relation comes out in the right order. Strong* convergence is used only at the end, in <1>9.
- <1>5: b_r(f,g)^* = b_r(g,f) gives the second relation from the first.
- <1>6: `mono` with V the span and W the site vectors. Its hypothesis is the closure of the real span, so this is covered.
- <1>10: the norm closure D_1 contains the generators and their adjoints. From G ⊆ D_1 one gets G'' ⊆ D_1''. This is the direction needed.

**Kaplansky and the bound, <1>11 and <1>12.**
- The verified input asks for a norm-closed unital *-algebra, a self-adjoint element of the double commutant and norm at most 1. D_1 and T_a satisfy this.
- D(I) is not closed, so P_a is only near B_a, need not be self-adjoint, and has norm < 1+δ. The adjoints are carried separately, which is necessary here.
- ‖X_{a,r}‖ ≤ ‖Q_{a,r}‖ → ‖P_a‖ < 1+δ holds only for large r. The factor s = 1/(1+δ) then gives ‖A‖ ≤ 2‖T‖ exactly, not up to an error.
- Constants: (1-s) ≤ δ, and δ + 2δκ + δκ ≤ 4δκ because κ ≥ 1. The sum over a gives 8τδκ < ε.
- A is a combination of X_{1,r} and X_{2,r}, so it lies in the von Neumann algebra of the sites at the same r.
- The choice in <2>2 of <1>12 is for each r on its own. The greatest k' ≤ r exists because the set is finite and not empty. <2>3 needs r ≥ max(k, R_k), as stated. The passage to all ξ uses the bound 2‖T‖ and gives 3‖T‖ε.

**Weak limits, <1>13 to <1>17.**
- <1>14: the two error terms are right, and ‖η_r‖ is bounded along l because η_r converges along l.
- <1>15: V_r^*V_r = 1 moves X_r into the vector on either side. On the left this uses X_r^* and P^*, which <1>9 supplies. Convergence for r → ∞ passes to l because l ≤ atTop. The conclusion uses A_rX_r = X_rA_r at every r and uniqueness of limits along l. No product of two weakly convergent sequences occurs.
- <1>16: Haag duality is applied to the complementary arc, whose complementary arc is I. This gives E(I) = E(I')', the direction needed. The input `two-branch-net.net` is accepted.
- <1>17: `commutant` needs only the generators b(f,g) with f, g in the space of I'.

**Sites at the end points.** Arcs are open and the complementary arc is the interior of the complement, so such a site is in neither set. The proof needs only that no site is in both. It does not use, and does not claim, that the two lattice algebras are commutants of each other. This is right, because in general they are not.

**Numbers** (numpy). The Fock space of 8 modes (r = 4) stands for the limit, r = 1, 2, 3 for the lattices.
- U_rc_r(f) = c(w_rf)U_r, jV_r = U_rj_r, both relations of <1>5 and those of <1>8 for products and adjoints: errors at most 3e-14. ‖X_r‖ ≤ ‖Q_r‖ holds.
- E_r(I) and E_r(I') commute to 1e-15 on their generators for the arcs (0,1/2), (-1/4,1/4), (1/4,3/4) and (3/8,9/8), the first three with sites on both end points. Control: with one site of I added to the other side, and the end points, the commutators have entries up to 2 for r = 2 and 1.4 for r = 3 where the control was run.
- The bound of <2>5 stays below 4δκ on random κ ≥ 1 and δ in (0,1).
- These finite tests check the algebra. They do not test the limit itself, which rests on the argument above and on the numbers for `sampled-fields`.

**Not checked.** I compared the Lean types with the text by reading only. The definitions are not on `main` yet.
