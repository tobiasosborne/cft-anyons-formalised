# Review 1 of probe-trials
Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

## Findings

1. **Minor**, `module.toml`, statement of `gap`. Spell out the cup isometry witnesses required to form the trials, as in the Lean type and the opening of the Lamport statement. The verified `centre-averaging.cup_isometry` supplies those witnesses for each listed unitary puncture.

## Checked

- The two trial maps unfold to the cited probe maps with the common pairing of $c$ and $c'$, including the bend by the actual source half-braiding for the return. The type of `centre-averaging.test` takes unitary half-braidings on both objects and standard solutions on the source and probe. It needs neither a simplicity assumption nor a listed source. Its witness gives $f'=g'$ and exactly the required gap inequality with coefficient $1$, in the source trace form on both Hom spaces.
- For the selected trial, the scalar endomorphism and nonzero identity fields of twist matching supply `probe-kernel.line`. A trace-unit witness $tI$ has $|t|=\|I\|^{-1}>0$, so multiplication by $|t|/t$ gives precisely the specified normalised identity. Linearity preserves the equality of start and return, with $g_0=f_0$, and the solution line is unchanged. For trial $r\ne s$, twist matching supplies the zero-Hom condition in the direction $\zeta_s\to\zeta_r$. `probe-kernel.empty` gives zero for both components. The empty list gives a vacuous gap, while `selects` and `phase` take a specific index.
- I checked the two-character example in graded vector spaces with the two probe grades weighted equally. For a reducible source containing both characters, the matching component has solution $f'=g'=(f+g)/2$, and the other component has zero solution and defect squared $|f|^2+|g|^2$. This checks the constant on an unlisted, nonsimple source and the zero kernel on a mismatched character.
- For $N>0$, the phase raised to $N$ is $e^{-2\pi i\lambda_s}$. The matching equation multiplies the inverse twist by the positive exponential, giving exactly the required negative exponential times the identity. At spin $1/3$, $N=3$ yields $e^{-2\pi i/3}$, which distinguishes the two signs. This agrees with the negative mark phase of L68 §1.
