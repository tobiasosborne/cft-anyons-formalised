# Review 1 of bend-full-turn

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, steps <1>1, <1>3 and <1>4: naturality and multiplicativity are used without naming the definition. Add `\dref{unitary-half-braiding}`, which is declared and not cited.
2. **nit**, step <1>1: the transpose is used without `\dref{transpose}`, which is declared and not cited.

No blocker, major or minor.

## Checked

- **Statement.** `full_turn` is A1 item 4 with the composite `inverse-twist` in place of the inverse ribbon twist. The unitors in the text are those of the type. `braiding` holds for any half-braiding and any pairing, as its type says. The ribbon identification is not claimed.
- **<1>1, <1>2.** `spherical-trace.transpose` is applied to `f : a → X`, so both `a` and `X` must be standard, and both are assumed. The first identity gives `E_X(1 ⊗ f) = E_a(fᵛ ⊗ 1_a)` and the second gives `(fᵛ ⊗ 1_X)R_X = (1 ⊗ f)R_a`. Interchange leaves `f` after the twist.
- **<1>3.** The identity `e_I = 1` is derived. Let `ē : a → a` be `e_I` with the two unitors. Naturality at `I ⊗ I → I` and multiplicativity at `(I, I)` give `ē = ē²`, and `ē` is invertible. The argument uses only the half-braiding axioms, not unitarity.
- **<1>4.** Naturality at `R_a : I → a' ⊗ a` and multiplicativity give `(1 ⊗ e_a)(e_{a'} ⊗ 1)(1 ⊗ R_a) = R_a ⊗ 1`. Composing with the inverse crossing and then with `E_a ⊗ 1_a` gives `braiding`. Standardness is not used.
- **Inputs.** Every step uses declared inputs only.
- **Numerics.** `full_turn` holds to 1e-15 for a nonscalar twist. `braiding` holds to 1e-13 for a standard and for a nonstandard pairing of `a`.

The numerical test is `scratch/ring-rotation-power/vecs3.py` (not tracked by git). It works in finite-dimensional Hilbert spaces graded by S3, where the Kronecker product is strictly associative. The puncture `a` has dimension 7 and is a sum of three centre objects with twists -1, exp(2 pi i/3) and 1, in a random graded unitary basis. All pairings and morphisms are random. The test does not see associators or unitors, which I checked by hand, and every trace there is an ordinary matrix trace.
