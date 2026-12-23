# Review 1 of link-interaction

Reviewer: Claude Opus 5.6, fresh. Prover: Claude Opus 5.6 (by the rules of AGENTS.md; the field `prover` is empty). 2026-12-23, at 644c037e.

Verdict: ACCEPT

No blocker and no major. The three statements are true and say what A19 §2 says for constant d, on the larger class of multigraphs. The proof needs no new idea for Lean.

## Findings

1. **minor**, database, `link-move` and `link-ring-move`: the texts do not say at which letter the phase is read. "Shifts the spin at v by a with the Weyl phase of h_v" fits both exp(2πi b x_v/d) (Lean: the letter before the shift) and exp(2πi b (x_v+a)/d). This matters: the second reading multiplies the operator of a full round by ∏_v exp(2πi a_v b_v/d), and the band would no longer be K.
   Repair for `link-move`: "the operator … that sends sv(x,ω) to exp(2πi b x_v/d) sv(x',ω'), where x' is x with x_v replaced by x_v+a, and ω' is ω with (h,1) added on every edge that leaves v and subtracted on every edge that enters v". For `link-ring-move` likewise, with the phase read at the spin letter at j before the shift. Lean and the proof (⟨1⟩6, ⟨1⟩20, ⟨1⟩26) already use this reading.
2. **minor**, database, `link-ring`, and the statement of `pair`: τ ranges over all of ℝ, but τ^{-n} has no meaning at τ = 0. In Lean it is `τ⁻¹ ^ n`, so the ring of links at 0 is the zero operator. The proof says so in ⟨1⟩27, the database does not.
   Repair: add "with τ^{-1} = 0 for τ = 0" to `link-ring`, in the style of `cut-coefficient`. Then `pair` is right as it stands.
3. **nit**, database, `link-root`: the text allows every n ∈ ℕ and c ∈ ℝ. In Lean n = 0 gives 1 (exponent 0⁻¹ = 0) and c = 0 with n ≥ 1 gives 0. The text says neither. Only n ≥ 2 and c > 0 are used in `main` and `ring`.
   Repair: "For n ≥ 1 … where k/(2c) is 0 for c = 0. (Lean gives 1 for n = 0.)"
4. **nit**, database, `link-ring`, field `notes`: "the ground energy, which is negative unless K = 0" is false without hypotheses. For n = 2 and K = κ·1 with κ > 0 only h = 0 has a coefficient, its root is a = i√(κ/2), and T_{0,0} = T_{1,0}†. So the interaction is (a + ā)(T_{0,0} + T_{0,0}†) = 0, and the ring is τ^{-2}D with ground energy 0. For τ = 0 it is 0 as well.
   Repair: "which is negative for n ≥ 2, τ > 0 and K ≥ 0 with nonzero kernel, unless K = 0". This is what audits/2026-12-23-static-definitions.md F1 states. No statement or proof of the module uses the note.
5. **nit**, ⟨1⟩10, proof: "every sequence of n insertions that is not in the displayed sum" omits a vertex only among those that return. Write "every returning sequence of n insertions that …".
6. **nit**, statement of `main`: e is an edge in the first sentence and a real number in the last. Rename the edge or the number.
7. **nit**, build: `python3 scripts/db.py check` reports one error at this commit, `tex/all.tex` is stale. Run `scripts/db.py build` before landing.

Not a finding: `bottom-band.main` is `open` at this commit. I checked its use here against its interface, not its proof.

## Database texts against Lean

I compared the statement of each entry with its declaration in `Defs/LinkInteraction.lean`.

| Entry | Difference of meaning |
|---|---|
| monomial-operator | none |
| link-label | none; Lean allows d = 0 and infinite V, not used |
| weyl-phase | none; b is read as its representative, which does not matter as x is an integer |
| weyl-word | none; here the phase is clearly read before the shift |
| weyl-coefficient | none |
| cut-size | none; loops count 0 and parallel edges count each in both |
| cut-coefficient | none; the factor 1 at i = 0 leaves j = 1, …, n-1; also right for n = 0 and n = 1 |
| link-root | n = 0 and c = 0, finding 3 |
| link-space | none |
| link-move | the letter at which the phase is read, finding 1; loops and parallel edges agree |
| link-interaction | none |
| link-cost | none |
| link-insertion | none; Lean has a bounded operator, that it is an isometry is a fact to prove (⟨1⟩5) |
| link-letter | none |
| link-ring-move | as link-move, finding 1; the two updates also agree for n = 1 and n = 2 |
| link-ring | τ = 0, finding 2; the note, finding 4 |
| link-ring-insertion | none; an isometry as for link-insertion |

The `lean_form` fields agree with the file.

## Checked

**Statement against the source.** "Every proper nonempty set has positive cut size" is connectedness, for multigraphs too. K ≥ 0 with nonzero kernel is min spec K = 0. The constants 2τ/r, 4τ/r^{n+1} and ¾τ^{-n} are those of A19 (3) and of the source's ‖U(t)-J‖ bound. Constant d is a special case of the source. Multigraphs and loops go beyond it, and the argument covers them.

**Re-derived by hand, all steps.** In particular:

- *Labels, ⟨1⟩8 to ⟨1⟩11.* The final label at e is θ_{s(e)} - θ_{t(e)}. A level set of θ has cut size 0, so θ is constant. A loop gives 0 on both sides, and parallel edges give the same equation several times. If a vertex is omitted, θ = 0 in the full group. Then the local indices at every vertex sum to zero, whatever the signs. This includes three insertions of equal sign at one vertex, where 1+1+1 = 0 modulo 3, which return and are scalar. With no vertex omitted v_m is a bijection, 1 ≠ -1 modulo 3 fixes one sign and then one h, also for h = -h.
- *Residue, ⟨1⟩12.* The integrand is w·w^{-2}∏(w-b(V_l))^{-1} with all b(V_l) ≥ 1. So the value is ∏(-b(V_l))^{-1} = (-1)^{n-1}∏b(V_l)^{-1}. The sets V_l are the sets of the Lean cut coefficient.
- *Sum, ⟨1⟩13.* c is real and positive, so conj(a_h)^n = (-1)^{n-1}conj(k_h)/(2c). The signs cancel, and the sum is (K + K†)/2 = K. The product of adjoints in the order π is W(h)†, by ⟨1⟩3 for the reversed order.
- *Constants, ⟨1⟩14 to ⟨1⟩17.* r‖U‖ ≤ 1/8 is the hypothesis of `bottom-band.main` with g = 1 and W = 0. Order k = n gives δ = 2(τ/r)^{n+1}. The subtraction of e costs a second δ, so 2τ^{-n}δ = 4τ/r^{n+1}. Off the band 7/8 - 1/16 = 13/16 ≥ 3/4. The lowest eigenvector of M lies in the band, since e ≤ 1/16 < 7/8. All four clauses of `IsBandApproximation` are covered.
- *Ring, ⟨1⟩18 to ⟨1⟩23.* With f = h(·+j) the spin sees f_0, edge j gains (f,1), and edge j-1 loses (h(·+j-1),1) = (f(·-1),1). For n = 2 the edges j and j-1 are different although j-1 = j+1. RW(h)R† = W(h(·-1)) with the shift of `IsBinShift`. So k is constant on rotation orbits, and the roots agree as values of one function. 2/r ≤ 4/r^{n+1} as r ≤ 1/8.
- *Pair, ⟨1⟩24 to ⟨1⟩27.* Read once; proved in Lean as `exists_pairEnergy_eq_linkRing`.

**Computed.** I summed all returning sequences up to order n, with the contour integral by quadrature, from an independent transcription of the definitions. The numbers are norms of the part that is not scalar.

| Case | a_i, m_i for i < n | a_n - K |
|---|---|---|
| n = 2, d = 2, one edge and a loop, random K | 0 | 2e-13 |
| n = 2, d = 2, three parallel edges of mixed orientation, random K | 0 | 2e-13 |
| n = 2, d = 3, two parallel edges, random K | 0 | 9e-13 |
| n = 3, d = 2, path with a parallel edge and a loop, K with few coefficients | 0 | 2e-13 |
| n = 3, d = 2, triangle, the same K | 0 | 2e-13 |
| ring moves, n = 2, d = 2 and d = 3, random K that commutes with the shift | 0 | 2e-13, 1e-12 |
| ring moves, n = 3, d = 2, K that commutes with the shift, few coefficients | 0 | 9e-14 |
| ring moves, n = 2, K = 1 + Z₀, not invariant | 0 | 2.0, so the hypothesis RK = KR is needed |

For n = 2 the numbers of returning sequences, 128 for d = 2 and 648 for d = 3, are 4d⁴ that omit no vertex, as ⟨1⟩11 says, and 4d⁴ that omit one.

**Not checked.** The proof of `bottom-band.main`. The norm bounds were not computed numerically, only derived. No Lean build was run.
