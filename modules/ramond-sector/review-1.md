# Review 1 of ramond-sector

Reviewer: Claude Opus 5.6 (xhigh, fresh context). Prover: Claude Opus 5.6 (high). Date: 2026-12-23. Commit a7d9972b.

Verdict: ACCEPT

## Findings

1. **minor**, notes in `module.toml` (not the statement and not the proof). "The number 1/16 is computed, not supplied: it is the norm of L₋₁Ω₂" is false. The squared norm of L₋₁Ω₂ is 1/8, and 1/16 is half
   of it, from 2h = ‖L₋₁Ω₂‖². The notes of `ramond-vacuum-orbit` say it correctly. Repair: "it is half of the squared norm of L₋₁Ω₂".
2. **nit**, ⟨1⟩7 and ⟨1⟩17. ⟨1⟩17 uses that s is unitary. The output **covariance** says only "bounded complex-linear". The proof is right, because it takes the unitary from ⟨1⟩7. In Lean, prove a private
   lemma with a unitary s and derive both outputs from it.
3. **nit**, ⟨1⟩17 and ⟨1⟩7. The interface declares `net-mobius-arc-action` and `unitary`, and the proof cites neither. Cite the first where [γ]I is used as an arc, and the second at the end of ⟨1⟩7.
4. **nit**, notation. The projection is [γ] in `lamport.tex` and `prose.tex` and γ̄ in the interface. This is the only difference between the two texts of the statement.
5. **nit**, letters. A(x,x′) is an operator and A(I) an algebra. S is a set of points, a finite set of modes, and the name of the maps S_f and S_h. In ⟨1⟩1 r is a length, later the action.

No blocker, no major, 1 minor, 4 nits.

**What the theorem still rests on.** At this commit three of the cited outputs are open and have no proof text in the worktree: `ramond-local-equivalence.unitary`, `ramond-mobius-representation.action` and
`ramond-mobius-representation.exists`. I took them as given. The local normality and the number 1/16 come from them. The other ten cited outputs are verified.

## Checked

I derived every step before I read its justification. The numbers refer to the questions of the task. The scripts are in `scratch/review-ramond-sector/` and use my own code.

1. **Types and texts.** Both outputs say in Lean what the text says. In (b) the ascription `(∑ n ∈ S.1, n : ℕ)` is cast to ℂ, so `1 / 16` is a division in ℂ and not 0. In `HasConformalWeight` it is real.
   Clause (c) is for every cut a outside I and for all pairs of cuts at that a, and its operator is literally the generator in `evenAlgebra`. In **covariance** s does not depend on r, a, x or y.
2. **The hypothesis on U can be met.** `hU` is, token for token, the last clause of the verified output `majorana-even-net.net`, and `hA` is its first clause. So the theorem applies to that net. The clause is
   not empty either: for every m the s of ⟨1⟩7 and its second quantisation satisfy the premises. By `majorana-even-net` ⟨1⟩23 r is unique up to a sign, and the sign disappears on the even part, so the
   clause does not contradict itself.
3. **Clauses of `mobius-sector`.** All seven fields are shown with the right quantifiers: K ≠ 0 (⟨1⟩16, b_∅); the family on all proper arcs, that is unital, additive, complex linear, multiplicative, adjoints,
   normal in the pointwise sense of `normal-map` (⟨1⟩14), and compatible for I ⊆ J (⟨1⟩13); a unitary for every arc (⟨1⟩11); scalars (⟨1⟩15); continuous orbits (⟨1⟩16); covariance for every element of the cover,
   every arc and every element of A(I) (⟨1⟩18); no weight below 0 (⟨1⟩21).
4. **The weight is +1/16, it is attained and it is the least.** b_∅ has it, and all E_S ≥ 1/16. The full turn acts as exp(2πi/16), because the sums over S are integers. So V does not come from the Möbius group.
   I determined the constant without the input `exists`. From the derived action of two boosts on periodic functions I built the quadratic generators X₁, X₂ on a Fock space with 8 modes, and
   [X₁, X₂] = κX_rot fixes X_rot. The result on S = ∅, {0,1}, {0,2}, {1,2}, {0,3} is ΣS + 0.0625, with zero residual. At the level of the group, with 9 modes, ⟨Ω₂, e^{sX₁}e^{tX₂}Ω₂⟩ agrees with ᾱ^{−1/8} to
   8 digits for three pairs (s, t), and its imaginary part has the opposite sign to that of α^{−1/8}, which belongs to −1/16. The rotations of the net act on δ_n by exp(2πix(n + 1/2)) in the same direction, so
   U and V have the same orientation.
5. **⟨1⟩1 to ⟨1⟩7.** r·exp(πif) = α exp(πit) + β exp(−πit) = exp(πit)·conj D(z), with α and β as in `cayley-alpha` and `cayley-beta`. This gives |D|/D without a sign, f′ = |D|⁻² and w_f = 1/D. The inverse in
   the group is (g⁻¹, f⁻¹), as the product demands. The conjugate in x_n = √2·conj û(n) makes i act as −i on the frequencies n ≥ 0 and as +i on n < 0, so Q in ⟨2⟩2 has the right signs. S_h keeps both parts:
   (αz+β)ⁿ/Dⁿ⁺¹ is holomorphic for |z| < |α|/|β|, and J exchanges the two parts. Numerically, with a lift computed from the angle of g·v(t) and not from D, for five elements, three of them with extra turns:
   w = 1/D below 1e-14, s(ix) = i·s(x) and the isometry below 1e-15.
6. **⟨1⟩9.** k′(t) = √h′(t)·k(h(t)) satisfies the condition of `ramond-action` in the right direction, and h maps (f(a), f(a)+1) onto (a, a+1). Numerically the cut of sx at f(a) agrees with ry below 1e-12. The
   controls with the cut at a, at f⁻¹(a) and at f(a)+1 are off by more than 4. For (−g, f+1), s changes its sign and r does not, below 1e-13. The remark at the end is right.
7. **⟨1⟩12 and ⟨1⟩13.** The sign of `ramond-one-particle.sign` depends on I and the two cuts only, so it is common to x and x′ and cancels. For I ⊆ J the number a_J is outside I too, and ⟨1⟩12 holds for (I, a_J)
   because it holds for every cut outside I.
8. **The commutant.** `even-algebra-rules.commutant` is an equivalence for products of two fields with both vectors in the set, which is what ⟨1⟩10 (iv) uses. Its hypothesis on the range is supplied by
   `invariant`. In ⟨1⟩13 and ⟨1⟩18 the operator Z maps H to H, and the commutation is first shown on the generators and then used for all of A(I). In ⟨1⟩18 both displayed equations hold for every X ∈ B(H).
   No density argument is needed.
9. **⟨1⟩17.** It uses the second clause of `exists`, from j₂η = c₂(y)c₂(y′)j₂ξ to the equation for V(γ)η, and r is an action by the equivalence in `action`. The arc [γ]I has the image set
   {[γ]p : p ∈ I} as its underlying set (`coe_mobius_smul_arc`), which is the set in **covariance**. The point of f(a) is [γ] of the point of a, so it is outside [γ]I.
10. **⟨1⟩19 to ⟨1⟩23.** The mode 0 has energy 0 but occurs at most once in S, and with the even number of elements it causes no doubling: Σ over even S of q^{ΣS} = ∏_{n≥1}(1+qⁿ), because the product with 1 − q⁰
    vanishes. I compared the coefficients up to q⁴⁰. This is the literature form q^{1/16}∏(1+qⁿ). Every weight space is finite, since n ≤ E_S for n ∈ S. The inequality of ⟨1⟩22 has no violation on the
    even subsets of {0,…,11} with up to 8 elements, and equality for {0,1}. `majorana-heat.sum` is used at 2t/3 > 0. The sum bounded in ⟨1⟩23 is the one over real weights in `cover-trace-class-heat`.
11. **F1 to F4.** Each follows from its truth. The Haar measure of total mass one is the measure of `turn-space`. In F2 the half-open interval of the truth differs from (a, a+1) by one point. F3 is the truth for
    the Borel set (a, a+1). For F4 take a Borel null set that contains the given one: F3 with ψ′ > 0 gives null preimages, and F3 for ψ⁻¹ gives null images. So ⟨1⟩8 holds for every set S of points, also one that
    is not measurable, as the statement and the hypothesis on U ask.

- **Interface.** `db.py check` passes. The types of the 13 cited module outputs equal the types in their own modules. Every reference used in the proof is declared.
- **Degenerate cases.** For g = ±1 with f(t) = t + n: β = 0, s = (−1)ⁿ and r = 1, and V(rot 1) is a scalar, in agreement with ⟨1⟩18.
