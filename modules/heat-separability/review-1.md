# Review 1 of heat-separability

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.

Verdict: ACCEPT

## Findings

1. **minor**, `notes` in `module.toml`. The sentence "L94 ... uses a separable Hilbert space without a word on it" is
   wrong. `research/uniform-inverse.md` §1, Inputs, at the recorded commit a19ec78 says "in its vacuum representation on
   a separable Hilbert space $H$". Repair: say that L94 assumes $H$ separable and that this module shows the assumption
   to follow from the heat hypothesis of L40 §1. The outputs are not affected.
2. **minor**, step <1>2. The existence of a Hilbert basis is re-proved from Zorn's lemma, although the database has it as
   the truth `mathlib-exists-hilbert-basis`, which `heat-trace` and `thermal-probe-criterion` already cite. Repair:
   declare that truth as an input and justify the step by it; density of the span follows because every $x$ is the
   unconditional sum of its expansion. The argument as written is also correct.

## Checked

- Statement. `of_trace` is true, also for $H=0$ (empty basis). Both main hypotheses are needed: on a nonseparable $H$,
  $X=0$ has finite trace norm but is not injective, and $X=\one$ is injective but has infinite trace norm.
  `of_dynamics` uses only fields that `NetDynamics` has.
- Types. Both output types elaborate against `CftAnyons.Defs.NetDynamics`. In the same file I proved
  `extendedTraceNorm X ≠ ⊤` from the field at $t=1$ with `CFC.rpow_one X h.nonneg`, which is step <1>7. `of_trace`
  itself was only stated there, with `sorry`.
- Step <1>1. Expanded $\ip{z}{Xz}$ at $z=x-sXx$: both cross terms equal $-s\norm{Xx}^2$ by self-adjointness, and the
  quadratic term is $s^2\ip{Xx}{X(Xx)}$. The limit $s\to0$ gives $Xx=0$.
- Step <1>4. The same finite orthonormal family is allowed in both places of the definition of the extended trace norm,
  so $m/(n+1)\le\xtnorm{X}$ with a finite bound that does not depend on the subset.
- Steps <1>3, <1>5, <1>6 and the QED: positivity of all $d_i$, the countable union, and density of the
  rational-coefficient span, including the empty index set.
