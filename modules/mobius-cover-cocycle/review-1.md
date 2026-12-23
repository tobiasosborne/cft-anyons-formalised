# Review 1 of mobius-cover-cocycle

Reviewer: Claude Opus 5.6 (high), fresh context. Prover: Claude Opus 5.6 (high). 2026-12-23.

Verdict: ACCEPT

No blocker, no major, no minor, 3 nits.

## Findings

1. **nit**, statement (d): "for all real x and all w ∈ D" is not written out. The Lean type and ⟨1⟩8 have both quantifiers.
2. **nit**, statement: the interface writes 𝒢 and Log, `lamport.tex` writes G and log. Use one form.
3. **nit**, remark: more can be said, and it helps the reader who worries about the sign in (d). (a), (b) and (c) determine λ: two solutions differ by a continuous function
   with values in 2πiℤ, which does not depend on w ∈ D and is additive in γ, so it is 0 because the covering group is path connected (homeomorphic to ℝ × (0,∞) × ℝ on paper, by the
   note of `mobius-cover`). So (d) and (e) are not further choices. Nothing in the proof needs this.

## Checked

**Statement against the database and Lean.** The Lean type says (a) to (e). `g.1.1` is the matrix, `discAct h.1.1 w` is the action of the right factor, and the product of the group is
(gg′, f∘f′), in Lean and in the database. The Cayley coefficients agree with `cayleyA` and `cayleyB`.

**The points named in the task.**

- *Logarithm.* The two principal functions in the formula for λ are only applied to 1 + β̄/ᾱ and 1 + β̄w/ᾱ. These lie in the disc of radius |β/α| < 1 about 1, also for |w| = 1. No
  principal argument of ᾱ or of the matrix occurs, so nothing happens when ᾱ crosses the cut. f(0) enters as a real number, without reduction mod 1 or 2. The topology is induced by
  (g, f(0)), so λ is jointly continuous on the whole of G × E.
- *Sign of the matrix.* It enters only through r > 0 in ⟨1⟩3. (g, f) and (−g, f + 1) have the same quotients β̄/ᾱ, and their λ differ by −iπ, as the sign of the denominator requires.
- *Cocycle.* ⟨1⟩1 (iii) rederived from the two real-linear maps, and the values at w = 1 in ⟨1⟩7: left −πf(f′(0)), right π(f′(0) − f(f′(0))) − πf′(0). The outer lift belongs to the left
  factor, which acts second. The opposite order fails numerically.
- *Rotations.* α = exp(iπx), β = 0, f(0) = x, so λ = −iπx, with π and not 2π. It fits exp λ = ᾱ. With the exponent −1/8, exp(−λ/8) = exp(2πi x/16), as `ramond-mobius-representation` uses it.
- *Last identity.* ⟨1⟩1 (iv) rederived. Both 1 − w̄z and 1 − conj(γ·w)(γ·z) have a positive real part, so both principal logarithms are continuous on the connected set D × D. At
  w = z = 0 both sides are real. That fixes the constant.
- *Full turns.* For the pair of (−1)ⁿ and t ↦ t + n the formula gives −iπn, and (b), (c), (e) hold: (e) does not see it, because −conj(−iπn) − (−iπn) = 0.

**Steps.** All of ⟨1⟩1 to ⟨1⟩9 and the QED rederived. ⟨1⟩2 is used on ℝ, on E and on D × D, each time with equal exponentials and one point where the imaginary parts agree. The boundary
point w = 1 is allowed in ⟨1⟩7, since ⟨1⟩4 to ⟨1⟩6 are proved on the closed disc. There is no circular use.

**The note of the interface.** On the matrices there is no logarithm that is a cocycle, continuous or not: λ(1,w) = 0 and (−1)·w = w give 2λ(−1,w) = 0, but exp λ(−1,w) = −1. So the note is right.

**Numerics.** An own script outside the repository, not the one of the brief. The lift f(t) is computed from the angle of g·v(t) and f(0). 20000 random pairs with f(0) of the generators in
(−3, 3), with |w|² and |z|² up to 0.998.

| Test | Largest error |
|---|---|
| the pairs and their products satisfy the condition of `mobius-cover` | 3e-13 |
| (b), relative | 5e-14 |
| (c) | 6e-13 |
| (c) with the factors in the wrong order (control) | 5.2, so it fails |
| (e) | 3e-13 |
| λ on n full turns, n from −3 to 3 | 0 |
| (c) with n full turns on the left or on the right | 7e-13 |
| ⟨1⟩6, the imaginary part on the circle | 5e-14 |
| λ against a logarithm of the denominator continued step by step along 100 paths from the identity, f(0) up to ±3 | 4e-14 |

The last line is the test of the branch: it uses no formula for λ, and the paths cross the cut of the principal logarithm of ᾱ. At x = 1.5 and x = 2 the principal logarithm of ᾱ is wrong by 2πi, and λ is right.

**Not checked.** The Lean file, which was being written at the same time, and the modules that use this one, beyond the value on rotations.
