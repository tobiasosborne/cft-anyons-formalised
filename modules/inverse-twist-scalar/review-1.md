# Review 1 of inverse-twist-scalar

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, statement: `lamport.tex` assumes "a unitary fusion category in which every object has a standard solution". The interface has no such hypothesis, in its statements or its types, so the text proves formally less than the output. The hypothesis is not needed, because <1>6 takes the solution from the accepted `standard-duals-exist.exists`, which holds in every unitary fusion category. Repair: delete "in which every object has a standard solution of the conjugate equations" from the statement, and the same clause from the first sentence of `prose.tex`.
2. **nit**, step <1>6: the first bend has remainder `a ⊗ (B' ⊗ I)`, while <1>3 computes it with `a ⊗ B'`. The two differ by a unitor on the remainder, which passes through the bend by interchange. One clause would help the Lean prover. The fact is step <1>3 of `ring-rotation-power`.
3. **nit**, step <1>3: the naturality and multiplicativity of `e` should name `\dref{unitary-half-braiding}`, which is declared and not cited.

No blocker or major.

## Checked

The argument for `central` is new, so I redid it with sources and targets.

| Bend | `X`, dual, pairing | `V` | Input | Left bend | Output |
|---|---|---|---|---|---|
| 1 | `B`, `B'`, given | `a ⊗ B'` | `f_B : a → B ⊗ a ⊗ B'` | `e_{B'}⁻¹ : B' ⊗ a → a ⊗ B'` | `1_a ⊗ R_B` |
| 2 | `a`, `a'`, given | `B' ⊗ B` | `1_a ⊗ R_B : a → a ⊗ B' ⊗ B` | `E_a ⊗ R_B : a' ⊗ a → B' ⊗ B` | `R_B ⊗ t` |
| 3 | `B'`, `B`, adjoint | `B ⊗ a` | `R_B ⊗ t : a → B' ⊗ B ⊗ a` | `1_B ⊗ t : B ⊗ a → B ⊗ a` | `(1 ⊗ t ⊗ 1) f_B` |

- **<1>1, <1>2.** With `X = a` and `V = I`, the bend is `f ↦ ft`, a bijective isometry. Then `Tr(t†gt) = Tr(g)`, cyclicity on the one standard solution of `a` gives `Tr(gD) = 0` for `D = tt† - 1`, and `g = D†` with faithfulness gives `D = 0`. Surjectivity gives the other identity. No finite-dimensionality is used.
- **Bend 3.** The adjoint pairing has cup `Q_B` and evaluation `Q_B†`, and the crossing is `e_B` because the dual of `B'` is `B`. The left bend of `R_B ⊗ 1_a` is the adjoint triangle on `B`. Covariance needs `B'` standard, which is `swap`.
- **<1>6.** `compose` is applied to `(B, a)` with remainder `B' ⊗ I`, then to `(B ⊗ a, B')` with remainder `I`. The solutions of `B`, `a`, `B ⊗ a` and `B'` are standard, as required. `full_turn` is applied with `X = (B ⊗ a) ⊗ B'` in the resulting nested solution, also standard. It gives `f_B t` for that single morphism.
- **No circularity.** `full_turn` and `compose` hold for all morphisms of the base category and do not know that `t` is central. Steps <1>3 to <1>6 do not use `unitary`.
- **<1>7.** The triangle on `B` recovers `e_B(t ⊗ 1) = (1 ⊗ t)e_B` for every `B`. This is Mathlib's `Center.Hom.comm`.
- **<1>8.** The zero object is handled. The hypothesis is applied to the endomorphism from `central`. With `t = c 1`, the choice `ω = c̄` gives `ωt = 1` and modulus 1. No simplicity is used.
- **Inputs.** Every step uses declared inputs only. The bend-unitary and bend-full-turn outputs used here were accepted in the same round.
- **Numerics.** Each of <1>3, <1>4, <1>5 and <1>6 holds to 1e-14 for `B` of dimension 4 with three different grades. The bend for the whole nested pairing of `(B ⊗ a) ⊗ B'` gives `f_B t`. The twist is unitary and central and is not a scalar there.

The numerical test is `scratch/ring-rotation-power/vecs3.py` (not tracked by git). It works in finite-dimensional Hilbert spaces graded by S3, where the Kronecker product is strictly associative. The puncture `a` has dimension 7 and is a sum of three centre objects with twists -1, exp(2 pi i/3) and 1, in a random graded unitary basis. All pairings and morphisms are random. The test does not see associators or unitors, which I checked by hand, and every trace there is an ordinary matrix trace.
