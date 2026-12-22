# Proposal for `reference-vacuum-copy`

Sources at a19ec78: `rational-time-zero.md` (L76) §§1–3, `chiral-cells.md` (L62) §§1–2, `net-junction.md` (L38) §1,
`net-random-cuts.md` (L39) §2, and their reviews. Lean: `CftAnyons.Results.Nets.ReferenceVacuumCopy`.

**State.** The draft of this proposal is now in the library: the definition in `Defs/SpatialArcRepresentations.lean`, the results in
`Results/Nets/ReferenceVacuumCopy.lean`, the auxiliary lemmas in the files named in section 4. Axioms: `propext`, `Classical.choice`, `Quot.sound`.

## 1. Definition (one new entry)

- id `circle-net-spatial-arc-representations`, term "spatial representations of the arc algebras".
- Statement: *A net on the circle $A$ on $H$ has spatial arc representations if for every proper arc $I$ and every locally
  normal representation $\pi$ of $A$ on $\{I\}$ on $H$ \dref{locally-normal-representation} there is a unitary $V$ on $H$ with
  $\pi(a)=VaV^{*}$ for all $a\in A(I)$. A representation on a space $K$ that is isometric to $H$ reduces to this case (derived rule).*
- Lean:
  ```lean
  def CircleNet.HasSpatialArcRepresentations (A : CircleNet H) : Prop :=
    ∀ (I : ProperArc) (π : (H →L[ℂ] H) → (H →L[ℂ] H)), A.IsLocallyNormalRep {I} π →
      ∃ V ∈ unitary (H →L[ℂ] H), ∀ a ∈ A.algebras I, π a = V * a * star V
  ```
- File: `Defs/SpatialArcRepresentations.lean`, imports `Defs/LocallyNormalFamily` (the rule uses `starAlgHom_comp`).
- Notes: a hypothesis in conclusion form. For separable $H$ and every $A(I)$ a type III factor it follows from
  `type-iii-normal-representation-equivalence` with $K=H$. The derivation uses that bounded strong continuity (`normal-map`) implies
  normality in the sense of the truth. Separability cannot be dropped. For separable infinite-dimensional $H$ with the vacuum cyclic for
  every arc, the predicate holds if and only if every $A(I)$ is a type III factor (paper argument in the review). Type III is not defined
  in the library.
- Example: the trivial net (`trivialCircleNet_hasSpatialArcRepresentations`, proved). Non-example, on paper only: the constant
  diagonal net on $\mathbb C^2$ (as in `Defs/TwoCopyTransition.lean`) with $\mathrm{diag}(a,b)\mapsto a\,\mathbf 1$, which is normal,
  unital and not faithful. The predicate implies that every such $\pi$ is faithful on $A(I)$.
- Rule: `HasSpatialArcRepresentations.exists_equiv` (proved): for `e : H ≃ₗᵢ[ℂ] K` and `π` on `K` there is `V : H ≃ₗᵢ[ℂ] K`.

Comparison of three forms of the hypothesis:

| Form | Universe | Separability | Trivial net | Judgement |
|---|---|---|---|---|
| all nonzero separable $K$ | fixes a universe for $K$ | a clause on $K$; must be proved for $H^{\otimes n}$ | **false** ($K=\mathbb C^2$) | reject: no example in the library |
| $K=H^{\otimes n}$ only | none | none | true | mentions $n$; ties a hypothesis on the net to the tensor power |
| $K=H$ (**proposed**) | none | none in the Lean form; $H$ separable to derive it | true | same style as `HasLocalRigidity`; one transfer step |

The transfer $H^{\otimes n}\cong H$ needs no Hilbert basis: a transition is a unitary $W\colon H\to H\otimes H$, and induction
gives $H^{\otimes(n+1)}\cong H$ (`HilbertTensorPow.exists_equiv_of_square`, proved). Given $W$, forms 2 and 3 are equivalent.

## 2. Statements

- **vacuum** (`IsPasted.exists_vacuum_isometry_of_cell`). $A$ strongly additive, inner continuous, with local rigidity and spatial
  arc representations; $n\ge2$; $x,r$ circle cuts; $W_i$ a two-copy transition at $x_i,r_i$; $\pi$ pasted along $x,r,W$; and a
  cell $i$ with $\infty\notin\{\text{points at turns }t\in[x_i-r_i,\ x_i^+ + r_{i+1}]\}$, where $x_i^+$ is `nextCut x i`. Then there is
  $S\colon H\to H^{\otimes n}$ with $S^*S=1$ and $\pi_I(a)S=Sa$ for every proper arc $I$ and $a\in A(I)$.
- **vacuum_three** (`IsPasted.exists_vacuum_isometry`). The same for $n\ge3$ without the hypothesis on a cell.
- **criterion** (`IsLocallyNormalFamily.criterion`). For a locally normal family on all proper arcs on $K\cong H$ whose line map is
  $\lambda$, spatial arc representations give the DHR criterion of `HasLocalRigidity.exists_of_criterion` for every arc $I$.
- **cell** (`IsCircleCuts.exists_cell_off_infty`). For $n\ge3$ such a cell exists.
- **transporter** (`IsTransportable.exists_unitary_of_bounded`). For transportable $\eta$ and $a<b$ there is one unitary $u$ with
  $u\eta(T)u^*=T$ on $A((a,b))$. This is `huK`.

## 3. Your reading, checked

1. Right. $V$ comes from $\pi_{I'}$ and is the only use of the type III truth; $J\cap I=\emptyset$ gives $J\le I'$.
2. Right. `huK` follows: transport $\eta$ to $L=(b+1,b+2)$, so $\rho'(T)=T$ on $A((a,b))$ and $u\eta(T)=Tu$. Only disjointness from the
   open enlarged cell is needed. For the right-hand middle use `commute_place_middle` at cut $i+1$ in slot $(i+1)-1=i$.
   For $n\ge3$ no point lies in all closed enlarged cells. For $n=2$ they share both closed middles, so ∞ may lie in both.
3. Done: `circleTurnPoint_eq_tan`, `image_circleTurnPoint_Ioo`, `exists_int_of_infty_notMem`; the chart is $t\mapsto\tan(\pi(t-k))$.
4. Right, see section 6.

## 4. Module split

One module `reference-vacuum-copy`, rows L76 and L62, outputs `criterion`, `vacuum`, `vacuum_three`. Rules of existing entries go to
their files first: chart lemmas to `Defs/CellArc.lean` (`circle-turn-point`, `turn-arc`), `cell` stays
private in the results file (`Cuts.lean` is a part of another module and must not be imported), `exists_equiv_of_square` to `Defs/HilbertTensorPow.lean`
(`hilbert-tensor-power`), `transporter` to `Defs/LocalisedEndomorphism.lean` (`transportable-endomorphism`), so it is no output. The chart is
written out as `Real.tan (Real.pi * (t - k))`; it cannot be a private `def`, since public statements use it.

Inputs: definitions `circle-net`, `circle-net-strongly-additive`, `circle-net-inner-continuous`, `circle-net-local-rigidity`,
`circle-net-two-copy-transition`, `circle-cuts`, `next-cut`, `pasted-representation`, `locally-normal-family`, `locally-normal-representation`, `transportable-endomorphism`, `bounded-arc`,
`circle-turn-point`, `hilbert-tensor-power` and the new one;
outputs `pasted-representation.{commute_middle, commute_place}`, `short-arc-extension.{line, line_intertwiner}`,
`single-cell-transport.transport`, both outputs of `vacuum-from-conjugate`. A Lamport proof has about 15 steps. The result is
conditional, so by AGENTS.md it gets the usual review; I do not see a ground for `review_waived`.

## 5. Hypotheses

Literature inputs that become hypotheses, exactly two: `HasLocalRigidity` (KLM; exists) and `HasSpatialArcRepresentations`
(type III truth; new). The remaining hypotheses are net axioms or data that `pasted-representation.exists` supplies.

| Output | additive | inner cont. | rigidity | spatial | cuts, $W$, pasted | cell | Trivial net |
|---|---|---|---|---|---|---|---|
| criterion | – | – | – | yes | family, $K\cong H$ | – | proved |
| transporter | – | – | (transportable $\eta$) | – | – | – | yes ($\eta=\mathrm{id}$), not in Lean |
| cell | – | – | – | – | cuts, $n\ge3$ | – | no net involved |
| vacuum | yes | yes | yes | yes | yes, $n\ge2$ | yes | hypotheses proved |
| vacuum_three | yes | yes | yes | yes | yes, $n\ge3$ | – | proved (last `example`) |

The trivial net has a pasted representation for all cuts (`Defs/PastedRepresentation.lean`), so the hypotheses hold together.
**Not checked:** any non-trivial net. For completely rational nets with separable $H$ the hypotheses are expected from the
literature; nothing in the library shows it. Haag duality, the split property and diffeomorphisms are not hypotheses here; they enter through $W$, $\pi$ and rigidity.

## 6. Light translations and modular PCT: documentation only

§3 of L76 uses them only through KLM. What a net must have so that `HasLocalRigidity` follows, with truth ids (all blessed):
1. $U_\pm$ commuting, strongly continuous, nonnegative generators, fixing $\Omega$; $U_+(s)MU_+(-s)\subset M$, $U_-(s)M'U_-(-s)\subset M'$ for
   $s\ge0$, $M=A((0,\infty))$; $T(s)=U_+(s)U_-(-s)$ implements translations. Then $JU_\pm(s)J=U_\pm(-s)$: `borchers-half-sided-translations`,
   applied to $(M,U_+)$ and to $(M',U_-)$; $M$ and $M'$ have the same $J$ by `tomita-modular-commutant-covariance`.
2. $J$ reflects half-lines and bounded intervals: `tomita-modular-commutant-covariance`, Haag duality, modules `line-interval-duality` and
   `half-line-reflection`. This is `klm-modular-pct`.
3. Split, additivity, duality, irreducibility and finite two-interval index: `klm-complete-rationality`. The type I intermediate factor of the split
   comes from `split-tensor-product`.
4. Criterion ⇒ localised transportable endomorphism: `klm-dhr-line-restriction` (separable $H$, properly infinite algebras; the latter by
   `type-iii-countable-isometries`).
5. Finite-statistics summand: `klm-sector-decomposition` (infinite multiplicity rests on one sentence of the KLM proof).
6. Conjugate and $R$: `klm-pct-sector-conjugates`; placed in any $C$: `klm-dhr-charge-transportability`.

No blessed truth states: completion of the union of the $A(J)$ to a C*-algebra; normality against bounded strong continuity; the
local range and restriction arguments; the passage from equivalence and summands to the isometry equations; the passage from
the circle hypotheses to KLM Definition 8 on the line (irreducibility, half-line algebras generated by bounded intervals, equality of the circle
and line two-interval index), argued in L76 §2.

## 7. Differences from the source, and doubts

- I found no false step and no gap that needs a new idea in L76 §3 or L62 §§1–2 up to the vacuum isometry. Not re-derived: L76 §§2 and 4 and the KLM proofs.
- L76 §3 does not say how far a cell off ∞ exists. L39 uses many cuts, so $n\ge3$ costs nothing there; $n=2$ stays conditional.
- The source localises $\eta$ strictly inside the core and transports it off $\overline K$. Here: in the open core, off the open $K$.
- The source invokes separability for the type III fact. Here it is hidden in the two hypotheses; the star has $H$ separable.
- Doubt: `HasLocalRigidity` is strong (a conclusion of KLM §§3–5). The target adds little beyond it and the single-cell step.
- Doubt: $S$ depends on choices of $\eta,u,R$. Nothing is said about uniqueness, measurability in the cuts or covariance; L39 §2 chooses one $S$ at the reference partition only.
