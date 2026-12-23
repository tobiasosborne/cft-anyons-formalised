# G21: the central charge of the net of the even part of N real fermions, a plan

Orchestrator *arcs*, 2026-12-23.

**State.** Nothing of G21 is proved, and nobody but the author has read the definition, the statements or the proofs.

- *On paper:* a proof of every module below, by the author. Signs, coefficients and the main formulas of modules 3, 4, 6 and 7
  agree with short numerical checks (`scratch/arcs/g21/check_*.py`). These are no proofs.
- *In Lean:* branch `t3/central-charge`, commit 793d7062. The definition and all statements compile. The lemmas are `sorry`,
  and only the derivation of the final theorem from them is done.
- *Open:* every lemma, the independent reading, and the decision points at the end. The formulas quoted from the literature
  were read by one worker in the text layer of the PDFs, not yet compared with the page images.
- *Next step:* a fresh reader tries to break the definition and the statements (brief ready:
  `scratch/arcs/g21/READER-BRIEF.md`), then the advisor decides on the definition, and only then do provers start.

## Verdict (the author's, on paper)

| Step | Verdict |
|---|---|
| (a) derivatives of the implementers for a general vector field | feasible, about 1100 lines, no Fredholm determinants, no exponentials of quadratic operators, no self-adjoint closures |
| (b) definition without choices, and uniqueness of c | feasible, about 1000 lines; needs neither irreducibility nor a unique vacuum |
| (c) the net of the even part of N real fermions has c = N/2, and no other c | follows from (a) and (b), about 250 lines |

So the sentence "this does not compute the central charge of the net" can go once the last module is verified. Nothing
in the plan rests on a literature theorem. Seven modules and one new clause in two verified modules.

## Definition

`lean/CftAnyons/Defs/CentralCharge.lean`. For a net A let D be the span of the weight spaces of the rotations.

- `A.finiteEnergySpace` is D (an abbreviation; `multiplet-virasoro` writes it out).
- `A.IsDiffeomorphismExtension U` is the body of `IsDiffeomorphismCovariant`: A is diffeomorphism covariant if and only if
  there is such a U (`Iff.rfl`).
- `A.IsInfinitesimalAction U L`, for operators L_n on D: let g_t be diffeomorphisms with jointly smooth lifts F(t, x) in
  turns, F(0, x) = x, and let f = ∂_t F(0, ·) be the velocity. Then there are phases z_t with z_0 U(g_0) = 1 such that for
  every v in D the series T(f)v = 2π Σ_n f̂(n) L_n v converges and t ↦ z_t U(g_t) v has at 0 the derivative i T(f) v.
  Here f̂(n) = ∫₀¹ f(x) e^{−2πinx} dx.
- `A.HasCentralCharge c`, c real: there are U and L with these properties and the Virasoro relations for c.

Remarks.

1. *Phases.* The z_t depend on the curve but not on v. They absorb the additive constant in T(f). The relations then fix
   the constants. Without z_0 U(g_0) = 1 the sign of T(f) would be open.
2. *Curves and not flows.* Only the derivative at 0 matters, so no differential equation has to be solved, and
   uniqueness may use the curves x + τ(t) f(x) with small τ. For flows this is what Weiner's thesis proves for its
   T(f), arXiv:math/0703336v1, (3.17) and (3.33), printed pp. 51 and 54. So a c in our sense is the c of the
   literature. The converse needs the derivative along a curve that is not a flow. I know no locator for it. On paper it
   follows because a curve with velocity 0 is the ordered product of small flows whose generators are O(t). We do not
   need it.
3. *The clause on Möbius maps cannot be dropped.* For the net of the current J with c = 1 the operators
   L_n + iλnJ_n + δ_{n0} λ²/2 satisfy the relations for 1 + 12λ² (Carpi, arXiv:math/0306425v1, (53), p. 22; checked
   numerically). They commute with J at disjoint supports. On paper they also give implementers of the diffeomorphisms on the
   same algebras (my argument, not in the source), but not the Möbius representation of the net. So c belongs to the net with its Möbius representation. All proofs of uniqueness in the
   literature use this clause too.
4. *Adjoints and L_0* are not in the definition because they follow (module 2).
5. *Trivial net:* it has c = 0 and no other c. This is proved in the skeleton from the uniqueness theorem.
6. *Literature.* Carpi, Kawahigashi, Longo and Weiner define c through the Virasoro subnet (arXiv:1503.01260v4, Example
   3.5, p. 23), Weiner's thesis through the commutator on the vectors of finite energy, which is the form chosen here.
   Uniqueness of U: thesis, Theorem 6.1.9, printed p. 104, and arXiv:1503.01260v4, Theorem 6.10, p. 54; both assume a
   unique vacuum. No source that we read proves uniqueness of c alone. The proof below is a variant of the argument with
   the two stress-energy fields, reduced to c. All of this was read by one worker, `scratch/arcs/g21/literature.md`.

## Modules

| # | Module | Statement in Lean | Lines | Rests on |
|---|---|---|---|---|
| 1 | `virasoro-growth` | `IsVirasoro.exists_norm_sq_le` | 120 | nothing |
| 2 | `central-charge-modes` | `IsInfinitesimalAction.inner_left`, `.eq_of_mobius`, `.zero_apply`, `.apply_mem`, `.vacuum` | 300 | `mobius-diffeo`, `rotation-weights` |
| 3 | `fourth-difference` | `fourth_difference_eq_zero` | 250 | nothing |
| 4 | `central-charge-unique` | `IsInfinitesimalAction.inner_comm`, `HasCentralCharge.unique`, `.nonneg`, `.of_equiv`, trivial net | 350 | 1, 2, 3 |
| 5 | `implementer-derivative` | `exists_phase_hasDerivAt_vacuum`, `eq_of_fieldAnnihilation_eq`, `hasDerivAt_smul_field` | 250 | `shale-stinespring`, `implementer-continuity` |
| 6 | new last clause in `spinor-diffeos.exists` and `multiplet-diffeos.exists` | `exists_spinor_circleDiffeo_hasDerivAt` (skeleton only) | 500 | `oscillatory-fourier` |
| 7 | `fock-stress-energy` | `IsFockRep.exists_phase_hasDerivAt_virasoro` | 350 | 1, 5, `multiplet-fock-virasoro` |
| 8 | `multiplet-central-charge` | `exists_isInfinitesimalAction_multiplet`, `hasCentralCharge_multiplet`, `exists_hasCentralCharge_half` | 250 | 4, 6, 7, `multiplet-virasoro`, `localised-even-covariance` |

1 to 3, 5 and 6 are independent of each other. With four workers: first 2, 3, 5, 6, then 1, 4 and 7, then 8.

## Proofs

**1. Growth.** Let v be an eigenvector of L_0 for E. L_n v = 0 for n > Re E, because L_n lowers the eigenvalue by n. For
n > 0, ‖L_{−n}v‖² = ⟨v, L_n L_{−n} v⟩ = ‖L_n v‖² + 2n Re E ‖v‖² + (Re c/12)(n³ − n)‖v‖². Finite sums give the claim.

**2. Modes.** (i) For real f the operator iT(f) is the derivative of a curve of unitaries through 1, so T(f) is
symmetric. The curves x + τ(t) ε cos(2πnx) and x + τ(t) ε sin(2πnx) give L_n* = L_{−n}. (ii) Take two choices (U, L) and
(U', L') and a curve of Möbius maps. U(g_t) and U'(g_t) differ by a phase, so T'(f) = T(f) + const on D. The rotations
give L'_0 = L_0 + λ. One hyperbolic subgroup with the velocity ε cos 2πx gives L'_1 + L'_{−1} = L_1 + L_{−1} + μ. The bracket
with L_0 gives L'_1 − L'_{−1} = L_1 − L_{−1}, and [L_1, L_{−1}] = 2L_0 and [L_0, L_1] = −L_1 give λ = μ = 0. The lift of the
hyperbolic subgroup is x + (1/π) arg(cosh t + e^{−2πix} sinh t), smooth in (t, x). (iii) For v of weight n the
rotations give L_0 v = (n + λ)v with one λ for all v and n. Hence L_m lowers the weight by m. The hyperbolic curve fixes Ω, so
(L_1 + L_{−1})Ω is a multiple of Ω; by the weights L_{±1}Ω = 0, hence 2L_0Ω = [L_1, L_{−1}]Ω = 0 and λ = 0. L_nΩ = 0 for
n ≥ 1 by positive energy.

**3. Fourth difference.** Let |s(k)| ≤ C(1 + |k|)³ and B(f, g) = Σ_k s(k) f̂(k) ĝ(a − k) = 0 for f and g with disjoint
supports. B extends to complex functions. Take a bump f_δ of integral 1 with support of length δ around 0, a trigonometric
polynomial p with p̂(a − k) = the coefficients of the fourth difference at k = m, …, m + 4, so that p has a zero of order
four at 0, and a cut-off χ_δ equal to 1 near the support of f_δ and with support of length 4δ. Then
B(f_δ, p) = B(f_δ, χ_δ p). The left side tends to the fourth difference for δ → 0. The right side is at most
C' (‖f_δ‖₂ + ‖f_δ'''‖₂) ‖χ_δ p‖₂ = O(δ^{−7/2}) O(δ^{4 + 1/2}) = O(δ) by Cauchy–Schwarz and Parseval.

**4. Uniqueness.** *Locality.* Let f and g have supports in disjoint arcs I and J, and take the curves x + τ(t)f(x) and
x + τ(t)g(x). Then U(g_s) ∈ A(I) and U'(g'_t) ∈ A(J) commute. With the phases let X_s and Y_t be the unitaries. From
⟨X_s* v, Y_t w⟩ = ⟨Y_t* v, X_s w⟩, the derivative at s = 0 and then at t = 0 gives ⟨T(f)v, T'(g)w⟩ = ⟨T'(g)v, T(f)w⟩.
*The numbers.* Let w have weight 2 and
s(k) = ⟨L_{−k}Ω, L'_{2−k}w⟩ − ⟨L'_{k−2}Ω, L_k w⟩. By the weights, locality for v = Ω says Σ_k s(k) f̂(k) ĝ(2 − k) = 0, and
|s(k)| ≤ C(1 + |k|)³ by module 1. So the fourth differences of s vanish. By module 2 the L_i with |i| ≤ 1 agree
for the two choices. With a = ⟨L_{−2}Ω, w⟩ and a' = ⟨L'_{−2}Ω, w⟩ this gives s(3) = 4a, s(2) = 2a, s(1) = 0, s(0) = −2a',
s(−1) = −4a'. The fourth difference at −1 is 4a − 8a + 8a' − 4a' = 4(a' − a). So L_{−2}Ω = L'_{−2}Ω, and
c/2 = ‖L_{−2}Ω‖² = c'/2.
*Check.* For L and the twisted L' of remark 3 the numbers s(k) have vanishing fourth differences, as locality demands, and
c ≠ c'. There L'_{±1} ≠ L_{±1}, so only the last step fails.

**5. Derivative of the implementers.** Let S_t be real isometries with implementers W_t, and let d_i(t) be the defect
S_t^{−1}e_i + i S_t^{−1}(ie_i). Suppose Σ_i ‖d_i(t)/t − q_i‖² → 0. Choose z_t with ⟨Ω, z_tW_tΩ⟩ ≥ 0 and put
η_t = (z_tW_tΩ − Ω)/t. By `implementer-continuity`, z_tW_t → 1 strongly. By `shale-stinespring.overlap`,
1 − ⟨Ω, z_tW_tΩ⟩ ≤ ¼ Σ‖d_i(t)‖² = O(t²) (used for W_t^{−1}, which implements S_t^{−1}), so ⟨Ω, η_t⟩ → 0. Further a(e_i)η_t = ½ z_tW_t c(d_i(t)/t)Ω. For x orthogonal to Ω,
‖x‖² ≤ Σ_i ‖a(e_i)x‖². So
‖η_t − η_s‖² ≤ o(1) + ¼ Σ_i ‖z_tW_t c(d_i(t)/t)Ω − z_sW_s c(d_i(s)/s)Ω‖², and the sum tends to 0 by the convergence of the
defects and dominated convergence. Hence η_t converges to a vector ξ with ⟨Ω, ξ⟩ = 0 and a(e_i)ξ = ½c(q_i)Ω.

**6. One fermion.** The antilinear part of R(φ) has the entries q_{nm}(φ) = ∫₀¹ √φ' e((n+½)x + (m+½)φ(x)) dx with
e(x) = e^{2πix}, and those of R(φ)^{−1} are q_{mn}(φ). For a curve φ_t = F(t, ·), ∂_t q_{nm}(φ_t) is, after one partial
integration, an oscillatory integral with the smooth periodic amplitude
∂_t√φ_t' − ∂_x(√φ_t' ∂_tφ_t (m+½)/((n+½) + (m+½)φ_t')). It is bounded with its derivatives uniformly in n, m and small t.
`exists_norm_integral_mul_exp_le` gives |∂_t q_{nm}| ≤ C/N² with N = n + m + 1, hence |q_{nm}(φ_t)| ≤ C|t|/N², which is square
summable. So q(φ_t)/t converges in the Hilbert–Schmidt norm, and the limit is πi(m − n) f̂(−N). The strong derivative of
R(φ_t)^{−1}e_n is that of the explicit functions √φ_t' e(±(n+½)φ_t), uniformly in x. That of R(φ_t)e_n follows because the
R(φ_t) are isometries. (Checked numerically: rate of convergence, the limit, and ½ΣΣ|·|² = (2π)² Σ_n |f̂(n)|²(n³ − n)/24.)

**7. Fock space.** Summability of a_n L_n v from module 1. The vector ξ' = i Σ a_n L_n Ω satisfies ⟨Ω, ξ'⟩ = 0 and
a(e_p)ξ' = −c(Y_p)Ω by the commutators [L_n, ψ_k], as ξ of module 5 with q_p = −2Y_p. So ξ = ξ'. For words
c(f_1)⋯c(f_k)Ω in basis vectors use the product rule and i[T, c(f)] = c(X_f + Y_f). (The coefficients and signs of X and Y
are checked in a truncated Fock space.)

**8. The net.** `localised-even-covariance` gives U(g) with jU(g) = W_g j for an implementer W_g of R(g). R(g) and W_g are fixed
up to signs and phases, and on the even part −R(g) has the same implementer up to a phase. So module 7 gives the
derivative on D, with the L_n of `multiplet-virasoro`.

## Final theorems

`hasCentralCharge_multiplet`: the net of the even part of the real free fermions indexed by a finite set with N elements
has the central charge N/2. `exists_hasCentralCharge_half`: for every n ≥ 1 there is a completely rational chiral net with
a unique vacuum for which `HasCentralCharge c` holds if and only if c = n/2.

What they do not say. No classification, nothing on the net generated by the L_n, nothing on other sectors. That nets for
different N are not equivalent follows with `HasCentralCharge.of_equiv`, for unitaries that intertwine the algebras and the
Möbius representations. For this notion the dimension N(N − 1)/2 of the vectors of energy one already
says so. The gain is the invariant itself.

## Risks

- *Module 6* is the longest and purely analytic: derivatives under the integral, uniform bounds for amplitudes with a
  parameter. The oscillatory bound itself is in the library with a general amplitude.
- *Module 6 changes two verified interfaces* by a new last clause. The isometries R(g) are hidden in an existential, and
  the other clauses do not determine them, so the derivative cannot be a separate theorem. Users to adapt: the Lean files
  `MajoranaImplementers`, `MultipletDiffeos`, `MultipletSymmetries`, `MultipletCompletelyRational`, one line each.
- *Module 3* is elementary. If it is too long, C may be replaced by a bound with a higher power and a higher difference, but
  then module 4 needs more values of s and does not close. So the exponent three is sharp for us.
- *The smallest honest theorem* if module 6 fails: modules 1 to 4, the definition and uniqueness. They stand alone.

## Decision points for the advisor

1. The definition as above: derivative along all smooth curves (my recommendation) or only along flows.
2. c real (recommended) and not complex. That c ≥ 0 is a theorem.
3. `IsDiffeomorphismExtension` as a new entry, with `IsDiffeomorphismCovariant` unchanged (recommended). The old definition
   could later read "there is a U with …"; the two are equal by `Iff.rfl`.
4. The new last clause in `spinor-diffeos.exists` and `multiplet-diffeos.exists`.
5. New database entries: `finite-energy-space`, `diffeomorphism-extension`, `infinitesimal-diffeomorphism-action`,
   `net-central-charge`, and as candidates the truths `diffeomorphism-symmetry-unique` and
   `diffeomorphism-representation-virasoro` (only for the notes, no proof uses them).
6. Wording after the last module: "The net of the even part of N real free fermions has the central charge N/2. This number
   is an invariant of the net with its Möbius representation."
