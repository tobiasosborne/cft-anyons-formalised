# Review 1 of centre-semisimple
Reviewer: Claude Opus 5.6 (fresh context). Prover: not recorded in the files, Claude Opus 5.6 by AGENTS.md. Date 2026-12-23.
Verdict: ACCEPT

## Findings

No blocker, no major, no minor.

1. **nit**, `module.toml`, input `definition categorical-trace`. Neither text cites it. It is only used through \dref{trace-form}. Drop it, or keep it as a declared import.
2. **nit**, `module.toml`, input `positive`. The type is a paraphrase. The verified output reads `∀ [ExactPairing X X'] (f : X ⟶ Y), 0 ≤ traceForm X' f f ∧ (traceForm X' f f = 0 ↔ f = 0)`. Copy it.
3. **nit**, <1>2, for the Lean prover. The inner product on `z ⟶ w` in the unitary centre is the pullback of `ExactPairing.traceFormCore` along the injective linear map `f ↦ f.hom.f`. It needs only a pairing for `Fz` in `C`, not one in the centre, whose trace form would presuppose `fusion`. Standardness of the pairing is not used in <1>2. It is used in <1>17.

## Checked

**Statement.**
- *Unitary half-braidings.* Both outputs concern the full subcategory `(Center.isUnitary C).FullSubcategory`. Simple means simple there, that is, tested on monomorphisms from objects with a unitary half-braiding. The statement, the notes and the remark say so. This fits L3, whose central objects have unitary half-braidings by its setting. Nothing is claimed on simplicity in the full Drinfeld centre, and no step uses it.
- *Zero object.* It has `n = 0` in (b) and fails both sides of (c). In Mathlib's `Simple` the identity of a zero object is an isomorphism and is zero, so the zero object is not simple. `n = 0` in (a) is not excluded by the text and cannot occur, because the unit is simple.
- *Examples.* For Vec the output is Vec. For Vec_G the unitary centre is the category of G-graded unitary representations with the conjugation action. It is semisimple with finitely many simple objects, as claimed.
- *Definitions.* I compared the clauses of `IsUnitaryFusionCategory` one by one with <1>18: bilinear tensor product, kernels, finite biproducts, `X ≅ ⨁ S`, finite-dimensional homs, finitely many simple objects, simple unit, right and left duals, and the four classes of the adjoint. All are covered. The proof writes `ba` for first a, then b, so its `f†f` is Lean's `f ≫ f†`, and (ii) of \dref{positive-dagger} asks for an endomorphism of the source, which <1>5 gives.

**Kernel projections and square roots, <1>2 to <1>5.** These replace the literature.
- Both (a) and (b) of <1>2 only move a factor from the left of x to its adjoint on the left of y, so the trace property is not needed.
- In <1>4, J is stable under multiplication from the right, and `y = x†(1-p)` is a legitimate factor. So `x† = x†p` for x in J, and p is a projection. The passage to t from another object uses `tt†` in J and faithfulness only.
- Numerical test of <1>4 in the 4 by 4 matrices, with the non-tracial functional Tr(ρ·) and a random f of rank 2: the projection of 1 onto J satisfies fp = 0 and p = p† = p² to 1e-15, with trace 2.
- In <1>5, P(T) is multiplication by P(a), so evaluation at the identity gives g² = a. For End z = 0 everything is zero.

**Splitting and sums, <1>6 to <1>9.**
- The kernel of 1 - p is taken in C, where it exists by definition. The positivity used for h is that of C. So there is no use of `fusion`.
- I recomputed both intertwining equations of <1>7, unitarity on both sides, naturality and multiplicativity. The last agrees with the order of `HalfBraiding.monoidal`, and Mathlib has no separate unit axiom.
- The same for the sum in <1>9, including n = 0, where the equations force the identity of b to be zero.

**Simple objects and decomposition, <1>10 to <1>14.**
- 2h = (h+h†) - i(i(h-h†)) holds and both parts are self-adjoint. The eigenvalue is real, p ≠ 0 because x = px, and p ≠ 1 because a is not a scalar.
- In <1>11 the monomorphism m comes from an arbitrary object of the unitary centre, and only `mm†` in End z is used. So the converse does not need that the source is simple.
- The induction in <1>13 is on dim End, and both summands have smaller dimension because `1` is not in the image of `b ↦ ubu†`. The three cases are exhaustive.

**Finiteness, <1>15.** The list from \mref{induced-half-braiding.representatives} for C has every hypothesis of \mref{induced-half-braiding.exists}: simple, pairwise non-isomorphic, exhaustive, with standard solutions. The universal property is for targets in the full Drinfeld centre, and the resulting g lies in the unitary centre by fullness. The finite list w_ik is chosen before z.

**Duals, <1>17.** \mref{dual-half-braiding.dual} needs a standard solution for Fz and a unitary half-braiding, and both are given. Its conclusion is Mathlib's `ExactPairing z z'`, a right dual. The adjoint equations are those of `ExactPairing z' z`, a left dual, which is `ExactPairing.daggerSwap` in the centre.

**Circularity.** <1>1 to <1>17 apply the cited modules to C only. <1>18 collects the clauses. Only <1>19 applies a cited module to the unitary centre, after <1>18, and that theorem is stated and verified for every unitary fusion category in every universe. (b) and (c) do not depend on `fusion`. I compared all seven cited module outputs with their Lean declarations. They say what the proof uses.

`python3 scripts/db.py check` passes. No Lean was run.
