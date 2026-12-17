# Lean review of fusion-ring-duality

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. Date: 2026-12-17.
Branch: `t3/formalize-fusion-fpdim-results`. Reviewed commit: `1cbf291`.

Verdict: PASS

## Semantics

- `dual_unit` fixes the distinguished unit label under the involution. Agrees.
- `coeff_triple` gives the integer unit coordinate of the ordered product of the basis elements at `x`, `y`, and `dual w`. The cast from `ℕ` recovers the original coordinate by nonnegativity. Agrees.
- `frobenius_right` identifies `N x y w` with `N w (dual y) x`. Agrees.
- `frobenius_left` identifies `N x y w` with `N (dual x) w y`. Agrees.
- `dual_anti` reverses multiplication, fixes the ring unit, and is involutive on the whole ring. The map is already `ℤ`-linear by definition. Agrees.

## Refactored

None.

## Left as is, with the reason

The basis and duality laws match the definitions database. The ring can be noncommutative, the order in each triple product is preserved, and the unit label supplies a basis index even at rank one. The file imports only the registered fusion ring definitions. A rank-one fusion ring on `ℤ` with basis `1` elaborated in Lean.

## Checks

`lean/scripts/check.sh` passed, including the axiom check for every registered output.
