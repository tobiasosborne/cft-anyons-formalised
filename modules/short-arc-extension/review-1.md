# Review 1 of short-arc-extension
Reviewer: Claude Opus 5.6, independent. Prover: Claude Opus 5.6. 2026-12-22.
Verdict: ACCEPT

Read at 3f87be9, against `research/net-junction.md` §3 and `research/rational-time-zero.md` §3 at cft-anyons a19ec78.
I found no false statement, no vacuous hypothesis and no unjustified step.

## Findings

No blocker. No major.

1. **minor**, `module.toml` (`reviewer`, `notes`) and the first remark of `lamport.tex`: they say that the audit of 2026-12-22 counts as the
   review of this module, and the remark says that `covariant_symm`, `line_intertwiner` and step 3 are not covered by a review. This is
   no longer true. Repair before `accept`, which locks both files: name this review in `reviewer`, delete the sentence on the
   audit in `notes`, and delete the paragraph "What the review covers" of the remark.
2. **minor**, `module.toml`, `rows` and `source_files`: `line_intertwiner` is not in L38. Its source is one sentence of L76 §3 ("Normality,
   inner continuity and strong additivity at infinity extend that identity to the circle"). As recorded, `scripts/upstream.py` cannot tie
   a change of L76 to this module. Repair: add `L76` to `rows`, and `research/rational-time-zero.md` with its review to
   `source_files`. The row is `reviewed` at a19ec78.
3. **nit**, title: "extends uniquely". No output says "uniquely". It is true and follows in one line from
   `arc-generation.short` (checked in Lean), as the last remark says. Say so in `notes`, or drop the word from the title.
4. **nit**, step 2(c): `L` is introduced in (b) with `L ⊆ I`. Steps 8 and 11 use (c) for an arc that need not lie in the arc of
   the representation (`I` against `gI`, `L` against `gL`). Write "(c) If `L` is any proper arc, ...". The proof of (c) does not use `L ⊆ I`.
5. **nit**, step 13: `λ(1) = 1` is not a condition "for `I`". Add that a bounded arc exists and that `1` lies in its algebra.

## Checked

**Statements.**
- *`extension`.* It is formula (3) of L38 §3 with its consistency, for a general target. The quantifiers are right: `δ` is given, the
  commutation is assumed only for two arcs that are both short, and the values agree on every arc shorter than the same `δ`. For
  `δ > 1` every arc is short, and the proof still works with `ε = 1/2`. For arcs near the full circle only the existence of a
  shrinking diffeomorphism is used.
- *`covariant`.* The direction agrees with (D1): `U(g)A(I)U(g)* = A(gI)`, and `π_J(U(g))` carries `π_I` to `π_{gI}`. The arc `J` need not
  contain or meet `I`. For `g = 1` the closed support is empty, every `J` is allowed, and the rule reduces to `π_I(a) = π_I(a)` because
  `U(1)` is a scalar (Lean).
- *`covariant_symm`.* `U(g)*aU(g) = U(g⁻¹)aU(g⁻¹)*` by (D3) (Lean), so the right side lies in `A(g⁻¹I)` and the arc `g⁻¹I` is the right one.
  The hypothesis stays on the support of `g` and the unitary stays `π_J(U(g))`, as gate (4) of L38 §4 needs. No phase appears.
- *`line`.* One map on the bounded arcs only. This is the form that `single-cell-transport` takes as `hlam`.
- *`line_intertwiner`.* The hypothesis concerns only arcs whose closure misses `∞`. Nothing is assumed on arcs that end at `∞` or
  contain it, so the statement does not assume its conclusion. The form `π_I(a)S = Sa` is the one that
  `vacuum-from-conjugate.intertwiner` produces. `S` need not be isometric.
- *Both net hypotheses of `line_intertwiner` are needed* (by hand). Take `H = K = ℂ²`, `M` the diagonal matrices, `π_I = id` and `S` a matrix
  that is not diagonal. (i) Let `A(I) = M` if `I` contains some `(n, ∞)`, and `ℂ1` otherwise. This net is local and strongly additive,
  since after a cut one piece keeps the end. It is not inner continuous. The relation holds on the bounded arcs and fails on
  `(0, ∞)`. (ii) Let `A(I) = M` if `∞ ∈ I`, and `ℂ1` otherwise. This net is local and inner continuous and not strongly additive at `∞`. The
  relation holds on the bounded arcs and fails on every arc that contains `∞`.
- *Not vacuous.* The trivial net satisfies all hypotheses of `extension` together for every `δ > 0` (Lean). It is also inner continuous.
- *Usable.* `extension`, restriction to the bounded arcs, `line` and `line_intertwiner` compose, with the intertwining hypothesis stated
  for the line map `λ` (Lean).

**Proof.** I re-derived every step.
- *Step 3 (new).* `G = G*` makes `ρ(G)'` a norm-closed star algebra. A unitary `V` in it gives a second representation `Vρ(·)V*` that agrees
  with `ρ` on `G`, and `normal-extension.agree` has all its hypotheses, including equal values at `1`. The unitaries span.
- *Step 14 (new).* `σ(a)T = Tσ(a)` is exactly `ρ(a)S = Sa`, for `T(x,y) = (0,Sx)`. `σ` is unital and normal on bounded sets.
- *Steps 15 and 16.* `J ⋐ I` and `∞ ∉ I` give `∞ ∉ cl J`, also if `∞` is an end of `I`. The two pieces at `∞` do not contain `∞`, so step 15
  applies to them although neither is known to be bounded.
- *Step 9.* Step 8 is used for the arc `g⁻¹I` with the same `g` and `J`, so the support hypothesis is unchanged.
- *Steps 5, 6, 10.* The case distinction is on the arc `J_k`, not on the support, which repairs the imprecise sentence of the source.
  `2ε ≤ 1` and `2ε ≤ δ` are what step 5 and the choice of `X` need. The shift by an integer turn is treated. `cI ⊆ L` holds by
  injectivity of `c`. The order `c_k s_k = s_{k+1}` agrees with `V_{k+1} = π⁰(U(c_k))V_k`.
- *Step 7.* The complement arcs `(b, t+1)` and `(t, a+1)` are proper. Complementary `I` and `J` are covered.
- *Steps 8, 11, 12.* `off_finite` allows arcs that end in `F`, so no inner continuity enters. `η_L` depends on `L`, and step 12 takes the
  minimum of two of them, as it must.
- *Remark on hypotheses.* (D3) enters only through step 1, hence only `extension`. Inner continuity enters only in step 15. Correct.

**Text against Lean.** I compared all steps with `ShortArcExtension.lean`, `Covariance.lean`, `Line.lean` and the superarc lemma in
`Defs/ShortArc.lean`. The routes agree, step for step, and each result of another module that Lean uses is a declared input. The only
differences are of form. Step 8 <2>1 argues by connectedness, where Lean cites a lemma for an arc that meets `J` and misses its ends. In
step 9 Lean takes `b` from the image in (D1) instead of writing `U(g)*aU(g)`.

**Lean.** `scratch/review-short-arc/Checks.lean` (local, not tracked) elaborates without error. The six outputs depend on `propext`,
`Classical.choice` and `Quot.sound` only.

## Not checked

The proofs inside the input modules, which are `verified`, and any net other than the trivial one and the two nets above. I did not
repeat the comparison of the Lean types with the interface.
