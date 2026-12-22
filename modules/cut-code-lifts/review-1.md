# Review 1 of cut-code-lifts
Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high), a separate agent. 2026-12-22.
Verdict: ACCEPT
## Findings
1. **nit**, statement: j is the first bin of the run and also the index in (b_j)_{j∈J}. Write (b_e)_{e∈J}. The proof does the same in ⟨1⟩9.
2. **nit**, statement: F_k and the vacuum isometry are written at a placement x, with "places are read as points" at the end. The proof separates x and p(x), which is clearer. No change of meaning: the type has `gridPoint (x i)` in both.

## Checked
**The statement and its consumer.**
- Order of the quantifiers: k₀ depends on the data, I and K; the run also on k (n is fixed by k); Λ also on g, the two bases and the space; none of them on a. `CyclicVectorCode` lets the threshold and the run depend on a, so the output is stronger than needed. `lift` there takes I ⋐ J, a and k, so one Λ per pair and stage is the right shape.
- The last four fields: support for k ≥ k₀; norm and adjoint for all k, with Λ = 0 below k₀; convergence because the difference is 0 from k₀ on. T_k is a finite combination of the maps in the last clause, and the terms with F_k(x) = 0 vanish. The expression in the type is literally the summand of `MovingVacuumData.cutCode`.
- Every hypothesis is used: strong additivity for all three net inputs, I ⋐ K for the run. There is no condition on g. For g = 0, or a grid on which F_k vanishes, the last clause is empty and the rest still holds.
  That the clause is not empty on the grids of the consumer rests on `cut-code.isometry`; that the data exist rests on `moving-vacuum-data-exists`. Neither is claimed here.

**The cited inputs.** The type of each module input agrees with the output of its module.
- `moving-vacuum.lifts` is used with x′ = x, where the distance is 0 ≤ ρ_{k+1}. It gives circle cuts with radius ρ_k and scaled gaps below 5/64.
- `moving-vacuum.intertwines` is applied to the same lifts y, radius ρ_k and unitaries W_{k,p_i}. It gives a pasted π, and the intertwining for every such π, hence for the chosen one.
- `pasted-representation.commute_place` for slot l needs I disjoint from the enlarged cell of l, from cut l to the next cut. ⟨2⟩2 shows that otherwise x_l is in the run. Right slot, right radii.
- `pasted-locality.agree` asks for agreement at i and i + 1 only for the cells of the first datum that meet I. ⟨2⟩5 checks classes, radii and unitaries at both labels. N_k ≥ 2 since m is even and positive.
- `window-lifts.exists`: ν is the norm, J is not empty, and the hypotheses are ⟨2⟩1, ⟨2⟩3 and ⟨2⟩6.

**The frames ⊗R(−x_l).**
- Conjugation by U_x maps the operators in slot l onto themselves, so the commutation survives (⟨1⟩2(c)).
- For two placements with one mask the frames can differ only at labels outside the run, where the common operator π_I(a) commutes with the slot. So U_x*U_x′ commutes with it (⟨1⟩2(d)). Covariance of W is not needed.
- In the last identity U_x*U_x = 1 stands between π_I(a) and U_x, in the right order.

**The label N_k − 1.** Its next cut is y₀ + 1, with the class of p₀, the place of the label 0. ⟨1⟩5 is used in ⟨2⟩2, and ⟨2⟩5 gets both labels from there. `pasted-locality.agree` compares classes and not lifts, so different integer shifts of y for x and x′ do no harm.

**Labels in one bin, and at the ends of the run.**
- A letter records every label separately and a mask shows each label with its offset. So several labels in a bin, even at one place, cause no conflict; ⟨2⟩4 is about one label at a time.
- A label on the first end of the run is in S but not in C. Then nothing is asked of its slot, and masks compare it. A label on the far end is in neither, and `run-collar` covers t off the open arc, so I misses both cells next to it.

**Numbers.** |s − t| < d + ρ_k < (5 + 4)/64 · 2^{-k}, against 2/n = 16/64 · 2^{-k}.
`scratch/lifts-review/gaps.py` sampled configurations with m = q = 18, equally spaced reference cuts, random and extremal jitter, stages 0 to 6. All bounds held, and so did the class of the next cut, the last label included.

**Lean draft.** I elaborated it. The conclusion agrees textually with the interface. `exists_cutCode_lifts` depends on `sorryAx` through the two `moving-vacuum` statements, the only two declarations with `sorry`. So the module stays conditional on `moving-vacuum`, which is accepted and not verified.
