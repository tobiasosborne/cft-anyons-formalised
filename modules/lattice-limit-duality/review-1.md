# Review 1 of lattice-limit-duality
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (xhigh). 2026-12-23.
Verdict: ACCEPT

## Findings
1. **minor**, statement of lamport.tex: it assumes M_i(S) ⊆ M_i(S') for S ⊆ S'. The interface and the Lean statement do not. The proof never uses it, as
   Remark (1) says and as I checked. Delete the clause from the statement and Remark (1) with it, so that the proved statement is the one in the interface.
2. **nit**, head of lamport.tex: the comment "Used below and not yet declared …" is out of date. The interface declares all five entries.
3. **nit**, scope, optional remark: D is dense in all of ℝ, as in the source, so the hypothesis includes levels s below min h. There it says
   M_i(∅)' = M_i(X). A model whose global algebra is smaller than M_i(∅)' does not satisfy it, even if every inner cut is dual. The proof uses only levels in
   D ∩ (t,u). So both outputs hold for t in an open interval on which D is dense, with u in the same interval; for larger u use isotone. Worth a
   remark, since a user with a constrained algebra will need this form. No change of the statement is needed now.

## Checked
**Statement.** Read against L83.4 and its review, and against `limitNet_le_commutant_and_le` and `countable_setOf_limitNet_ne_commutant`. "∀ u > t" is the source's
intersection. The source works after the extraction of §3. Here captures-weak-limits is the hypothesis, which is what §3 supplies. The statement for countably many
functions h is a countable union and is rightly left to a remark. Non-Hausdorff X is allowed: only "closed in compact is compact" is used.

**Example with exceptional levels.** X = {1,…,n} discrete, h(k) = k, constant stages K_i = 𝓗 = (ℂ²)^{⊗n}, M_i(S) the matrices on the sites in S, D = ℝ∖X. Weak limits stay in the
finite-dimensional algebras, so the hypotheses hold and Λ(U) = M(U). For t ∉ X the duality holds. For t = k, Λ(U_k)' = M({1,…,k}) and Λ(O_k) = M({1,…,k−1}),
so the first inclusion is strict and Λ(U_k)' = ⋂_{u>k} Λ(O_u). Both outputs are right, and "for all t" would be false.

**Directions of the inclusions.** With t < s < s' < u and s ∈ D:
- clo U_s ⊆ {h ≥ s} ⊆ U_t, so recoverable operators of M_i(U_s) are local limits of U_t: W_s' ⊆ L(U_t) ⊆ Λ(U_t).
- clo O_s ⊆ O_{s'} and clo O_{s'} ⊆ O_u, so W_s ⊆ L(O_u). Two steps are needed, one for the capture and one for the definition of a local limit. s' need not be in D.
- Commutants: Λ(U_t)' ⊆ W_s'' ⊆ L(O_u)'' = Λ(O_u). The first inclusion is `lattice-limit-net.local`, which needs l proper, and l is proper.

**Stages where the duality fails.** ⟨1⟩4 needs M_i(U_s)' = M_i(O_s), which is M_i(O_s)'' = M_i(O_s) at the stages with duality. At the others C_i is replaced by 0. That happens off
a member of l, hence off a member of l', so the weak limit is unchanged, and the new family is in M_i(O_s) with norm ≤ 1 at *every* i, as captures-weak-limits
asks. ⟨1⟩5⟨2⟩1 applies recoverable-commutant to M_i(U_s) at all i and needs no duality. The set W_s is literally the one in its condition (b).
The capture gives convergence along l, not only along l', which is what a local limit needs.

**Right jumps, ⟨1⟩7.** For t < t' in J the point chosen for t lies in F_{t'}, so G_t meets F_{t'} and G_{t'} does not. The map t ↦ G_t is injective. Only a countable basis and closedness
are used. This replaces the distances to dense points of the source.

**Unit ball, ⟨1⟩8.** The coarsest topology for the countably many f_pq has a countable basis. |⟨η,Tξ⟩ − f_pq(T)| ≤ ‖η−ξ_p‖‖ξ‖ + ‖ξ_p‖‖ξ−ξ_q‖, with p chosen before q, is
uniform on the ball, so all coefficients are continuous. Γ ∩ R' is cut out by ⟨η,Trξ⟩ = ⟨r^*η,Tξ⟩, and R need not be closed under adjoints. Separability comes from
the limit heat; 𝓗 = 0 is covered.

**From balls to algebras, ⟨1⟩9.** Λ(O_t) is the commutant of L(O_t)', so F_t is closed. If Λ(O_t) ≠ Λ(U_t)', the first inclusion gives b ∈ Λ(U_t)'∖Λ(O_t), b ≠ 0. Then b/‖b‖ is in every F_u,
u > t, and not in F_t. So the exceptional set is contained in J. The converse is not claimed and not needed.

**Dependence.** The proof rests on recoverable-commutant.main, whose review 1 of today says ACCEPT, and on the accepted module lattice-limit-net.
