# Review 1 of split-from-trace-class
Reviewer: Claude Opus 5.6. Prover: not recorded in `module.toml`. 2026-12-23.
Verdict: ACCEPT

No blocker, no major, no minor. Both statements are true as written and the proof is complete, given its four inputs.
`vacuum-pairing` is still `draft` (its review 1 says ACCEPT). Only the interfaces of the inputs were used, so the verdict rests on
those outputs as stated.

## Findings
1. **nit**, notes of `module.toml`: the counterexample does not name its vacuum. Add "vacuum (1,1)/√2". With the vacuum (1,0) the
   diagonal algebra on ℂ² is no local Möbius-covariant net, because the vacuum is not cyclic.
2. **nit**, notes of `module.toml`: "spatial needs strong additivity and Haag duality in spatial-split-from-split-property" can be
   read as a claim that they are necessary. Write "spatial-split-from-split-property.main assumes strong additivity, Haag duality and a
   separable space".
3. **nit**, interface: `circle-net` is a declared input that the Lamport proof never cites. Drop it, or cite it in the conventions.
4. **nit**, remark, hint for <1>3: there is a shorter way than turn coordinates. $V$ is open and not empty, so it contains a finite
   point $x$ (`OnePoint.denseRange_coe`), and then `ProperArc.ofIoo (x - ε) (x + ε)` for a small ε. This compiled. `inferInstance` does
   not find `LocallyConnectedSpace Circle` with the imports I used, so the argument of <2>2 is not the one to copy.
5. **nit**, remark, hint for <1>5: the lemma after the exchange of the factors exists twice already as the private
   `exists_eq_map_one_right`, in `Results/Nets/TensorSplit.lean:40` and `Results/Nets/FixedPointSplit.lean:84`. Make one public next to
   `exists_eq_map_one_left` rather than write a third.
6. **nit**, database, not this module: the notes of `circle-net-spatial-split` still say "The split property itself is not defined".
   It is defined now, as `split-property`.

## Checked
- **Lean skeleton.** I compiled <1>2 to <1>8 against the current `Defs` and the verified Reeh–Schlieder theorem. `sorry` stood only for
  `arc-algebra-factor.main`, `vacuum-pairing.main` and `split-of-commuting-factors.main`, with the types of the interface, and for the
  private lemma of finding 5. Both outputs follow, with the types of `module.toml` word for word. <1>3 has no `sorry`
  behind it. The file was scratch and is not in the repository.
- **Hypotheses of `split-of-commuting-factors.main`** for $M=A(J)$, $N=A(I)'$, $\Omega$. `hMN`: $J\subseteq\overline J\subseteq I$ and
  isotony. `hM`: `factor` at $J$. `hN`: $N'=A(I)''=A(I)$, so $z\in A(I)\cap A(I)'$, and `factor` at $I$. `hΩM`: Reeh–Schlieder at $J$.
  `hΩN`: at $I^c$, with $A(I^c)\subseteq A(I)'$. `hΩMN`: at $L$, with $A(L)\subseteq A(J)'\cap A(I)=M'\cap N'$. `hχ`: the output of
  `vacuum-pairing.main` letter for letter, with $X=\mathbb R\times\mathbb N$. Nothing is missing, and no σ-finiteness or
  separability is asked for.
- **The arc $L$.** $I\setminus\overline J$ is open. If it were empty, $I=\overline J$ would be open and closed and not empty, so the whole
  circle, against the nonempty interior of its complement. $L\subseteq I$ gives $L$ a complement with nonempty interior. $L$ is
  disjoint from $\overline J$, and only disjointness from $J$ is needed for locality. This covers every pair $J\Subset I$.
- **$F$.** The set $S$ is closed under adjoints, so $S'$ is a von Neumann algebra. <1>5 re-derived:
  $(1\otimes\theta_y)\zeta=R^*\zeta\otimes y$, and $\theta_yu=y$ with the inner product linear in the second slot. The condition
  $T\in F\iff WTW^*=c\otimes1$ is that of `IsTypeIFactor` with $K_1=K_2=H$, both in the universe of $H$, as the definition asks.
- **Order.** $a\in A(J)$ goes to the first factor, so $A(J)\subseteq F$. $T\in F$ commutes with $W^*(1\otimes b)W=b$ for $b\in A(I)'$, so
  $F\subseteq A(I)''=A(I)$. This is `A.algebras J ≤ F ∧ F ≤ A.algebras I`.
- **Spatial form.** $I_2^c=\mathrm{int}(\complement I_2)=\complement\overline{I_2}$, so disjoint closures say exactly
  $\overline{I_1}\subseteq I_2^c$. Then $A(I_2)\subseteq A(I_2^c)'$ by locality, with $I_1$ in the first factor as in `HasSpatialSplit`.
- **Where the hypotheses enter.** Uniqueness of the vacuum only in <1>4 <2>2 and <2>3, trace class only in <2>5. Haag duality
  and strong additivity occur nowhere, neither in the steps nor in the types of the inputs. $A(I)''=A(I)$ is the bicommutant property of
  one algebra and not duality.
- **Diagonal net on ℂ², $U=1$, $\Omega=(1,1)/\sqrt2$.** It is a local Möbius-covariant net with trace-class heat: the weight space of 0 is
  ℂ² and all others vanish. Every vector is invariant, so the vacuum is not unique. All other hypotheses of the tensor input hold,
  since $M=N=M'=N'$ is the diagonal algebra $D$ and $D\Omega=\mathbb C^2$. Exactly `hM` and `hN` fail. Both conclusions fail too: $F$ would be
  $D$, of dimension 2, while a type I factor on ℂ² has dimension 1 or 4, and there is no unitary $\mathbb C^2\to\mathbb C^2\otimes\mathbb C^2$.
  So uniqueness is needed in both outputs.
- **Net on ℂ.** All hypotheses hold, $W\colon\mathbb C\to\mathbb C\otimes\mathbb C$ exists, and $F$ is the scalars. This agrees with
  `trivialCircleNet_hasSplitProperty` and `trivialCircleNet_hasSpatialSplit`.
- **Finite dimension.** $W\colon H\to H\otimes H$ forces $\dim H\in\{1,\infty\}$. This is consistent: in finite dimension $U$ is trivial, so a
  unique vacuum gives $\dim H=1$. $H=0$ is excluded by $\|\Omega\|=1$.
- **Not vacuous beyond ℂ.** The interface of the verified `conformal-net-example` gives a net with `HasUniqueVacuum` and
  `HasTraceClassRotationHeat`, the even part of the real free fermion.
- **Lean types and notes.** Both types say what the statements say: `A`, unique vacuum, heat of `A.U`, conclusion for `A.toCircleNet`, no
  separability of $H$ assumed. The notes claim no more than is proved, apart from the wording in finding 2. The comparison with
  Corollary 6.4 agrees with the database entry of `trace-class-implies-split`, which the proof does not use.
