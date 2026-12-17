# Lean review of fock-dgamma

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-fock-dgamma-band-transfer`, reviewed at commit `3e00e8a`.
Files: `lean/CftAnyons/Defs/DGamma.lean`,
`lean/CftAnyons/Results/Modes/FockDGamma.lean`,
`lean/CftAnyons/ForMathlib/ExteriorPowerReorder.lean`,
`lean/CftAnyons/ForMathlib/UnitaryIntertwining.lean`.

Verdict: PASS

## Semantics

Conventions used in every unfolding below. The section variables of
`FockDGamma.lean` are `E F : Type*` with `[NormedAddCommGroup E]
[InnerProductSpace ℂ E] [FiniteDimensional ℂ E]` and likewise for `F`; a
variable is part of a theorem only when the theorem mentions it.
`⋀[ℂ]^p E` is `exteriorPower ℂ p E` with the inner product of
`exteriorPower.instInnerProductSpaceComplex` (db: `exterior-inner`), and
`ιMulti ℂ p x` is `x_0 ∧ ⋯ ∧ x_{p-1}`. For a linear map `T` between
finite-dimensional spaces, `T.toContinuousLinearMap` is `T` itself with its
(automatic) continuity bundled, and `‖T.toContinuousLinearMap‖` is the
operator norm; `exp` is `NormedSpace.exp`, the series `∑ X^k/k!` of
db: `operator-exponential`, in the Banach algebra of continuous endomorphisms.
`h.adjoint` is `LinearMap.adjoint h` for these inner products.
`CftAnyons.dGamma` is treated first, since all six outputs refer to it.

### The definition `dGamma` against db: `dgamma`

Database entry, quoted: "For a linear map $h$ on a complex vector space $E$ and
$p\in\NN$, $\dG{p}{h}$ is the linear map on $\Ext{p}{E}$ with
$\dG{p}{h}(x_0\wedge\cdots\wedge x_{p-1})=\sum_{i\in\upto{p}}x_0\wedge\cdots\wedge
hx_i\wedge\cdots\wedge x_{p-1}$. It is linear in $h$, $\dG{0}{h}=0$ and
$\dG{1}{h}=h$ under $\Ext{1}{E}=E$."

Lean, unfolded: for any commutative ring `R` and `R`-module `E`,
`dGamma p : (E →ₗ[R] E) →ₗ[R] (⋀[R]^p E →ₗ[R] ⋀[R]^p E)` is the bundled linear
map sending `h` to `alternatingMapLinearEquiv (dGammaAlternating p h)`, where
the private alternating map `dGammaAlternating p h` is the sum over
`i : Fin p` of `ιMulti R p` precomposed with `(id, …, h at place i, …, id)`.
The alternating-map proof obligation inside that definition has no semantic
content beyond making the sum descend to `⋀[R]^p E`; the value is pinned by
the `@[simp]` lemma `dGamma_ιMulti`:
`dGamma p h (ιMulti R p x) = ∑ i, ιMulti R p (update x i (h (x i)))`, i.e. the
sum over the `p` places of the product with `h (x i)` at place `i`.

Agreement, clause by clause:

- *The formula on products* is `dGamma_ιMulti` verbatim. Products span
  `⋀[R]^p E` (Mathlib's `ιMulti_span`), so this formula determines the linear
  map uniquely; hence the constructed map is *the* map of the database entry,
  not merely a map agreeing with it somewhere.
- *Linearity in `h`* is stronger in form than the entry's words: `dGamma p` is
  itself a term of `(E →ₗ[R] E) →ₗ[R] _`, so `map_add`, `map_smul` and
  `map_zero` for `h ↦ dGamma p h` are the bundled linearity, proved from
  `dGammaAlternating_apply` in `map_add'`/`map_smul'`. No hypothesis is added.
- *`p = 0`*: `dGamma_zero : dGamma 0 h = 0`. On products this is the empty sum
  over `Fin 0`; `⋀[R]^0 E` is spanned by the single empty product, so the map
  is `0`, as the entry says.
- *`p = 1`*: `oneEquiv_comp_dGamma : (oneEquiv R E).toLinearMap ∘ₗ dGamma 1 h
  = h ∘ₗ (oneEquiv R E).toLinearMap`, where `oneEquiv R E : ⋀[R]^1 E ≃ₗ[R] E`
  is Mathlib's identification. Since `⋀[R]^1 E` and `E` are different types,
  "equal under the identification" can only be this intertwining equality; it
  says exactly that transporting `dGamma 1 h` along the identification gives
  `h`. On the product `ιMulti R 1 x` it is the one-term sum `ιMulti R 1 (h x)`.
- *Generality*: the definition is made over a general commutative ring, the
  entry only needs `ℂ`. Lean assumes strictly less; nothing about the
  complex, finite-dimensional, inner-product case changes.

### Output `hop`: `CftAnyons.Modes.dGamma_rankOne_wedge`

Interface (type field), quoted:
"(n p : ℕ) (j k : Fin n) (J : Set.powersetCard (Fin n) p) :
dGamma p (|δ_k⟩⟨δ_j|) δ_J = if j ∈ J then (if j = k then δ_J else if k ∈ J
then 0 else ε • δ_{(J \ {j}) ∪ {k}}) else 0,
where ε = (-1)^#{i ∈ J | min j k < i < max j k}".

Interface (statement field), quoted: "On $\Ext{p}{\Cn{n}}$, for sites $j,k$ and
$J\in\Sub{p}{\upto{n}}$ with $b=(\sv{i})_{i\in\upto{n}}$ the site basis:
$\dG{p}{\sv{k}\adj{\sv{j}}}\wb{b}{J}=0$ if $j\notin J$; $=\wb{b}{J}$ if
$j=k\in J$; $=0$ if $j\in J$, $k\in J$, $k\ne j$; and
$=(-1)^m\wb{b}{(J\setminus\{j\})\cup\{k\}}$ if $j\in J$, $k\notin J$, where $m$
is the number of elements of $J$ strictly between $j$ and $k$. In particular a
hop to an adjacent empty site ($k=j\pm1$) carries no sign, and
$\dG{p}{\sv{j}\adj{\sv{j}}}$ is the occupation number of site $j$."

Lean, unfolded: for `n p : ℕ`, `j k : Fin n` and
`J : Set.powersetCard (Fin n) p` (a `p`-element finset of sites with its
cardinality proof), write `b` for `EuclideanSpace.basisFun (Fin n) ℂ`, the
orthonormal site basis `(δ_i)` of `EuclideanSpace ℂ (Fin n)`, and `δ_J` for
`b.toBasis.exteriorPower p J` (`Module.Basis.exteriorPower`, db:
`wedge-basis`), the wedge of the `δ_i`, `i ∈ J`, in increasing order. The
one-body operator is `(InnerProductSpace.rankOne ℂ (b k) (b j)).toLinearMap`,
and `rankOne ℂ (b k) (b j)` sends `z` to `⟪δ_j, z⟫_ℂ • δ_k` (Mathlib
`rankOne_apply`), i.e. it is `|δ_k⟩⟨δ_j|` with the inner product conjugate
linear in the first slot. The claim is

`dGamma p (|δ_k⟩⟨δ_j|) δ_J = if hj : j ∈ J.1 then (if j = k then δ_J else
if hk : k ∈ J.1 then 0 else (-1)^(#{i ∈ J.1 | min j k < i ∧ i < max j k}) •
δ_{⟨insert k (J.1.erase j), _⟩}) else 0`,

where `J.1` is the underlying finset, `min`/`max`/`<` are the order on
`Fin n`, and `_` is an explicit cardinality proof that
`insert k (J.1.erase j)` has `p` elements (using `hj`, `hk` and `J.1.card =
p` with natural subtraction `p - 1 + 1 = p` discharged from `0 < p`; the
subtraction is exact because `j ∈ J.1` forces `0 < J.1.card = p`).

Agreement, case by case. The two `if`s are dependent (`dite`), the equation
`j = k` case is an `ite`; since all conditions are decidable propositions the
nesting reads as the ordinary case distinction, in the order written:

1. `j ∉ J.1` gives `0` — the first case of the statement. Here `δ_J` has no
   `δ_j` factor, so every term of the defining sum of `dGamma` vanishes; Lean
   says `0` outright.
2. `j ∈ J.1` and `j = k` gives `δ_J`. This branch is tested *before* the
   `k ∈ J.1` branch, which matters: for `j = k ∈ J` both conditions hold and
   the statement demands `δ_J`, not `0`. The statement's third case has the
   side condition `k ≠ j`, which is exactly what this ordering encodes.
3. `j ∈ J.1`, `j ≠ k`, `k ∈ J.1` gives `0` — the third case: the replaced
   product contains `δ_k` twice and vanishes by alternation.
4. `j ∈ J.1`, `k ∉ J.1` (hence `j ≠ k`) gives
   `(-1)^(filter card) • δ_{insert k (erase j J.1)}`. The set
   `insert k (J.1.erase j)` is `(J \ {j}) ∪ {k}` as a finset. The exponent
   counts `i ∈ J.1` with `min j k < i < max j k`, the elements of `J` strictly
   between `j` and `k` — symmetric in `j, k` as the statement's `m` is (the
   prose counts exchanges whether `k > j` or `k < j`; the sign itself is
   proved in `exteriorPower.ιMulti_update_ordered`, whose exponent is the same
   filter cardinality, via the sign of the reordering permutation).

Both directions: the four cases are exhaustive and pairwise incompatible in
both formulations (`j ∉ J`; `j = k ∈ J`; `j ≠ k`, `j, k ∈ J`; `j ∈ J`,
`k ∉ J`), and in each case the values above coincide, so neither side assumes
more or concludes less. The "in particular" sentences are consequences, not
extra Lean declarations: for adjacent `k = j ± 1` the filter is empty (no
site lies strictly between consecutive sites), so the factor is `(-1)^0 = 1`;
and cases 1–2 with `k = j` say that `dGamma p (|δ_j⟩⟨δ_j|)` fixes `δ_J` when
`j ∈ J` and kills it otherwise, on every basis vector, which is the
occupation-number operator.

Extraction test: the dependent `if`s and the cardinality proof inside the
statement are the one awkwardness. In `scratch/HopCases.lean` (not in the
library, compiled against the branch) I extracted each of the four cases as a
standalone equation: cases 1–3 are two lines each
(`simpa only [hj, hk, hjk, dite_true, dite_false, ite_…]`), case 4 is four
lines in the form `∃ J', J'.1 = insert k (J.1.erase j) ∧ …`. Naming the target
`J'` by a fresh `Set.powersetCard.ofCard` term forces the caller to redo the
six-line cardinality proof before `Subtype.ext` can identify the two indices.
Since the consuming modules will repeatedly use this case by case, I added the
four corollaries to the library (see "Refactored"); the registered theorem is
unchanged. Edge cases: `p = 0` forces `J.1 = ∅`, case 1 applies and both
sides are `0` (also `dGamma 0 _ = 0`); `p > n` makes
`Set.powersetCard (Fin n) p` empty and `n = 0` makes `Fin n` empty, so the
claim is vacuous over `J` resp. `j`, as the interface's quantification over
the same types is; `j = k ∉ J` falls in case 1 and gives `0`, matching the
statement (the `j = k` case there requires `j ∈ J`).

### Output `adjoint`: `CftAnyons.Modes.adjoint_dGamma`

Interface, quoted: type "(h : E →ₗ[ℂ] E) : LinearMap.adjoint (dGamma p h) =
dGamma p (LinearMap.adjoint h)"; statement: "For a linear map $h$ on a
finite-dimensional complex inner product space $E$ and $p\in\NN$,
$\adj{\dG{p}{h}}=\dG{p}{\adj{h}}$. Hence $\dG{p}{h}$ is self-adjoint if $h$
is."

Lean, unfolded: for `E` a finite-dimensional complex inner product space,
`p : ℕ` explicit and `h : E →ₗ[ℂ] E`,
`(dGamma p h).adjoint = dGamma p h.adjoint` in
`⋀[ℂ]^p E →ₗ[ℂ] ⋀[ℂ]^p E`, where the left adjoint is taken for the
db: `exterior-inner` inner product on `⋀[ℂ]^p E` and the right one for the
given inner product on `E`. (`LinearMap.adjoint` needs finite dimensionality
of these spaces, which the section variables supply; `⋀[ℂ]^p E` is
finite-dimensional by Mathlib's instance.)

Agreement: this is the type field token for token (`h.adjoint` is
`LinearMap.adjoint h` by dot notation). No hypothesis on `h` at all, as in
the statement. The "hence" sentence is not a separate declaration: if
`h.adjoint = h` then rewriting with this theorem gives
`(dGamma p h).adjoint = dGamma p h` (checked as an `example` in
`scratch/Conversions.lean`), so Lean concludes it in one step; nothing is
lost. Edge cases: `p = 0` gives `0 = 0` by `dGamma_zero`; `p` larger than
`dim E` gives the zero operator on the zero space `⋀[ℂ]^p E`, and the
equality holds there without any side condition — the statement quantifies
over all `p ∈ ℕ` in the same way.

### Output `intertwine`: `CftAnyons.Modes.extMap_comp_dGamma`

Interface, quoted: type "(S : E →ₗ[ℂ] F) (x : E →ₗ[ℂ] E) (y : F →ₗ[ℂ] F)
(h : S ∘ₗ x = y ∘ₗ S) : exteriorPower.map p S ∘ₗ dGamma p x =
dGamma p y ∘ₗ exteriorPower.map p S"; statement: "If $S\colon E\to F$ and
linear maps $x$ on $E$, $y$ on $F$ satisfy $Sx=yS$, then
$\Extm{p}{S}\,\dG{p}{x}=\dG{p}{y}\,\Extm{p}{S}$. In particular
$\Extm{p}{u}\,\dG{p}{x}\,\adj{\Extm{p}{u}}=\dG{p}{ux\adj{u}}$ for unitary
$u$."

Lean, unfolded: for any commutative ring `R`, any `R`-modules `M, N` (no
inner product, no finite dimensionality), `p : ℕ`, `S : M →ₗ[R] N`,
`x : M →ₗ[R] M`, `y : N →ₗ[R] N` and the hypothesis `S ∘ₗ x = y ∘ₗ S` (as
linear maps, `S ∘ₗ x` being `v ↦ S (x v)`), the equality of linear maps
`⋀[R]^p M →ₗ[R] ⋀[R]^p N`:
`exteriorPower.map p S ∘ₗ dGamma p x = dGamma p y ∘ₗ exteriorPower.map p S`,
where `exteriorPower.map p S` is db: `second-quantisation`.

Agreement: the Lean theorem specialises at `R = ℂ`, `M = E`, `N = F` to the
type field verbatim, so it assumes strictly less (no inner product or
finite dimensionality is used) and concludes the same equation in the
interface's situation; the composition order `S ∘ₗ x` is `Sx` in both. The
"in particular" unitary formula is, as in the Lamport proof (`⟨1⟩7`), a
corollary rather than part of the type, and it is not a separate Lean
declaration. It follows from the names already declared as inputs of this
module: for a unitary `u : E ≃ₗᵢ[ℂ] F`, put `y = u ∘ₗ x ∘ₗ u.symm`; then
`u ∘ₗ x = y ∘ₗ u`, `extMap_comp_dGamma` applies, and composing on the right
with `(Λ^p u)†` finishes once `(Λ^p u) (Λ^p u)† = 1`, which is
`exteriorPower.map_adjoint` (input `fock-functor.adjoint`) plus
`exteriorPower.map_comp`/`map_id` (input `fock-minors.comp`) together with
`u† = u.symm` for an isometry equivalence. I verified this derivation as a
standalone `example` in `scratch/Conversions.lean` (~15 lines), so a
consumer loses nothing, but the record should be clear that the unitary
conjugation formula itself is not registered in Lean. Edge cases: `p = 0`
makes both sides `0` (`dGamma 0 _ = 0`), matching the statement's
quantification over all `p`.

### Output `exp_dgamma`: `CftAnyons.Modes.exp_dGamma`

Interface, quoted: type "(h : E →ₗ[ℂ] E) (t : ℂ) : exp (t • dGamma p h) =
exteriorPower.map p (exp (t • h)) (as continuous linear maps in finite
dimension)"; statement: "For a linear map $h$ on a finite-dimensional complex
inner product space $E$, $t\in\CC$ and $p\in\NN$,
$\ee^{t\,\dG{p}{h}}=\Extm{p}{\ee^{th}}$." The exponential is
db: `operator-exponential`: $\ee^X = \sum_{k\ge0} X^k/k!$, Lean
`NormedSpace.exp X`.

Lean, unfolded: for `E` finite-dimensional, `p : ℕ`, `h : E →ₗ[ℂ] E`,
`t : ℂ`, an equality in `⋀[ℂ]^p E →L[ℂ] ⋀[ℂ]^p E`:
`exp (t • (dGamma p h).toContinuousLinearMap) =
(exteriorPower.map p (exp (t • h.toContinuousLinearMap)).toLinearMap).toContinuousLinearMap`.
Both exponentials are `NormedSpace.exp` over `ℂ` in the respective
continuous-endomorphism algebras; the scalar multiples are the algebra scalar
multiplications by `t : ℂ`; `(exp (t • h.toContinuousLinearMap)).toLinearMap`
is the underlying linear map `e^{th} : E →ₗ[ℂ] E`, to which
`exteriorPower.map p` (a construction on linear maps) is applied, and the
result is re-bundled as a continuous linear map.

Agreement: the interface's parenthetical "(as continuous linear maps in
finite dimension)" is exactly what makes its informal equation well typed —
`dGamma p h` and `h` are linear maps, `exp` in Mathlib is for elements of a
normed algebra such as continuous endomorphisms — and the Lean statement is
that reading with every coercion made explicit. In the other direction:
forgetting the `toContinuousLinearMap`/`toLinearMap` bundlings (which are
identity on the underlying functions) gives precisely
$e^{t\,\dG{p}{h}} = \Extm{p}{e^{th}}$ as linear maps, and since in finite
dimension every linear endomorphism is continuous, no linear map is excluded
and no extra hypothesis (self-adjointness, small `t`) appears on either
side. `t : ℂ` is complex on both sides, not real. Edge cases: `p = 0` gives
`exp 0 = 1` on the left and `Λ^0` of anything, the identity on `⋀[ℂ]^0 E`,
on the right; `t = 0` gives `1 = Λ^p 1`; for `p > dim E` both sides are the
identity of the zero space. The statement covers all of these as written,
with no junk value (the series converges in operator norm in finite
dimension; completeness of `⋀[ℂ]^p E` is the standard finite-dimensional
instance).

### Output `commutator_bound`: `CftAnyons.Modes.norm_dGamma_extMap_sub_le`

Interface, quoted: type "(S : E →ₗ[ℂ] F) (hS : ‖S‖ ≤ 1) (hN : E →ₗ[ℂ] E)
(hM : F →ₗ[ℂ] F) : ‖dGamma p hM ∘ₗ exteriorPower.map p S −
exteriorPower.map p S ∘ₗ dGamma p hN‖ ≤ p * ‖hM ∘ₗ S − S ∘ₗ hN‖"; statement:
"Let $E,F$ be finite-dimensional complex inner product spaces, $S\colon E\to
F$ a contraction, and $h_N$, $h_M$ linear maps on $E$ and $F$. Put
$D=h_MS-Sh_N$. Then for every $p\in\NN$,
$\norm{\dG{p}{h_M}\Extm{p}{S}-\Extm{p}{S}\dG{p}{h_N}}\le p\norm{D}$."
Contraction is db: `contraction`: norm `≤ 1`, i.e. Lean `‖A‖ ≤ 1`.

Lean, unfolded: for finite-dimensional `E, F`, `p : ℕ`, `S : E →ₗ[ℂ] F`,
`hS : ‖S.toContinuousLinearMap‖ ≤ 1`, `hN : E →ₗ[ℂ] E`, `hM : F →ₗ[ℂ] F`:
`‖(dGamma p hM ∘ₗ exteriorPower.map p S − exteriorPower.map p S ∘ₗ
dGamma p hN).toContinuousLinearMap‖ ≤ (p : ℝ) *
‖(hM ∘ₗ S − S ∘ₗ hN).toContinuousLinearMap‖`. All norms are operator norms
for the given inner products and the db: `exterior-inner` product; the
subtractions and compositions are formed as linear maps and then bundled,
which is the same continuous linear map as forming them after bundling.
`(p : ℝ)` is the natural-number cast of the exterior degree.

Agreement: hypothesis by hypothesis this is the type field with `‖·‖`
spelled out as the operator norm of the bundled continuous map — for a
linear map between finite-dimensional spaces that is the only reading of the
interface's `‖S‖` and `‖·‖` (db: `contraction` says "a bounded operator `A`
with `‖A‖ ≤ 1`", and `S.toContinuousLinearMap` is `S` as a bounded operator,
with the same values). `hN, hM` are unrestricted linear maps on both sides
(no self-adjointness, no relation between them and `S`); `S` is only a
contraction, not an isometry, on both sides. The conclusion is the same
difference of the same two composites in the same order, bounded by the same
`p · ‖h_M S − S h_N‖`; the interface's `D` is only an abbreviation for the
defect term that Lean writes out. Neither side says anything when the
contraction hypothesis fails, and neither could be strengthened by removing
it (the bound is false in general for `‖S‖ > 1` at `p ≥ 2`, by
`fock-functor.norm_le` scaling). Edge cases: `p = 0` gives `‖0‖ ≤ 0 · ‖D‖`,
i.e. `0 ≤ 0`; if the defect is `0` the bound says the two composites agree,
which is `intertwine`; `dim E = 0` or `p` above either dimension make both
sides `0`. No coercion changes a value: the only cast is `(p : ℝ)`.

### Output `time_bound`: `CftAnyons.Modes.norm_exp_dGamma_extMap_sub_le`

Interface, quoted: type "(S : E →ₗ[ℂ] F) (hS : ‖S‖ ≤ 1) (hN, hM self-adjoint)
(t : ℝ) : ‖exp (-(t * I) • dGamma p hM) ∘ₗ Λ^p S − Λ^p S ∘ₗ
exp (-(t * I) • dGamma p hN)‖ ≤ |t| * p * ‖hM ∘ₗ S − S ∘ₗ hN‖"; statement:
"Under the hypotheses of commutator_bound, with $h_N$ and $h_M$
self-adjoint, for every real $t$,
$\norm{\ee^{-\ii t\dG{p}{h_M}}\Extm{p}{S}-\Extm{p}{S}\ee^{-\ii t\dG{p}{h_N}}}
\le\abs{t}\,p\norm{D}$."

Lean, unfolded: for finite-dimensional `E, F`, `p : ℕ`, `S : E →ₗ[ℂ] F` with
`hS : ‖S.toContinuousLinearMap‖ ≤ 1`, `hN : E →ₗ[ℂ] E`, `hM : F →ₗ[ℂ] F` with
`hNsa : hN.adjoint = hN` and `hMsa : hM.adjoint = hM`, and `t : ℝ`:
`‖exp ((-(t:ℂ) * Complex.I) • (dGamma p hM).toContinuousLinearMap) ∘L
(exteriorPower.map p S).toContinuousLinearMap −
(exteriorPower.map p S).toContinuousLinearMap ∘L
exp ((-(t:ℂ) * Complex.I) • (dGamma p hN).toContinuousLinearMap)‖
≤ |t| * (p : ℝ) * ‖(hM ∘ₗ S − S ∘ₗ hN).toContinuousLinearMap‖`,
an operator-norm inequality in the continuous linear maps
`⋀[ℂ]^p E →L[ℂ] ⋀[ℂ]^p F`, with `∘L` continuous composition and `|t|` the
real absolute value.

Agreement: the self-adjointness hypotheses are the one place where the form
differs from the database's Lean name. db: `self-adjoint` is stated in words
as `adj(T) = T` with Lean form `IsSelfAdjoint T`; Lean here takes the words
literally, `h.adjoint = h`. The two forms are equivalent for a linear map on
a finite-dimensional inner product space, because `star` on such maps is the
adjoint (`LinearMap.star_eq_adjoint`) and `IsSelfAdjoint h` unfolds to
`star h = h`; I checked `IsSelfAdjoint h ↔ h.adjoint = h` as an `example` in
`scratch/Conversions.lean`. So Lean assumes neither more nor less — a
consumer holding either form converts in one step. The scalar
`-(t:ℂ) * Complex.I` is `-it` (negation and multiplication commute), so the
exponentials are $e^{-it\,\dG{p}{h}}$ as in the statement, for real `t`
(including negative `t`, where the right side's `|t|` is what both sides
write). Compositions are `∘L` because `exp` produces continuous linear maps;
on underlying linear maps this is the interface's `∘ₗ` with `Λ^p S` bundled,
as in `exp_dgamma`. The factor is `|t| * p * ‖D‖` in the same order and with
the same real absolute value and cast. Edge cases: `p = 0` gives `‖1 − 1‖ ≤
0` after `dGamma 0 = 0` and `exp 0 = 1`; `t = 0` gives `‖Λ^p S − Λ^p S‖ ≤ 0`;
nothing is asserted for non-self-adjoint `hN, hM` or complex `t`, matching
the statement (for either relaxation the bound as written is not claimed by
the interface either).

## Refactored

- `@[expose]` per `lean/ARCHITECTURE.md` decision 10, in all four files of
  this module and in `BandTransfer.lean`. `Defs/DGamma.lean` needed the
  twofold adjustment already familiar from
  `ForMathlib/ExteriorPowerInner.lean`: the section is now
  `@[expose] public noncomputable section` and `dGamma` is marked
  `@[no_expose]`. Reason: `dGamma`'s body refers to the private
  `dGammaAlternating`, an exposed definition may not do that, and making
  `dGammaAlternating` public would create a public `def` that the database
  does not name (AGENTS.md, Databases 2). `noncomputable` must stay because
  `alternatingMapLinearEquiv` is noncomputable (removing it is a compile
  error, checked). Nothing downstream needs to delta-unfold `dGamma`:
  `dGamma_ιMulti` is the unfolding lemma and every use goes through it; the
  full build confirms this. The two `ForMathlib` files and the two
  `Results` files only expose theorem signatures and needed no `no_expose`.
- Four case corollaries of `dGamma_rankOne_wedge` added after it, keeping the
  registered theorem untouched: `dGamma_rankOne_wedge_of_notMem`,
  `dGamma_rankOne_wedge_self_of_mem`,
  `dGamma_rankOne_wedge_of_mem_of_mem_of_ne`,
  `dGamma_rankOne_wedge_of_mem_of_notMem`. Justification and extraction test
  are in the `hop` section above; the fifth variant tested in
  `scratch/HopCases.lean` (case 4 with a caller-written `ofCard` term) was
  not added, since the existential form is what a caller wants and the
  equivalence of the two indices is one `Subtype.ext`.
- Style only: the private imports of `FockDGamma.lean` are one alphabetically
  sorted block (they were split and unsorted); double blank lines removed in
  `FockDGamma.lean` (4 places) and `BandTransfer.lean` (1 place).

No output theorem was renamed, restated or weakened; the only new public
names are theorems.

## Left as is, with the reason

- No instance diamonds to fix: the four files declare no instances at all.
  The only instances in the statements are the given ones on `E, F`, the
  (single, project) exterior inner product, and standard
  finite-dimensionality/completeness of exterior powers. The local
  `let := FiniteDimensional.completeSpace …` and
  `NormedAlgebra ℚ … := .restrictScalars …` in proofs are proof-local and do
  not enter any statement.
- The `change` tactics (3 in `DGamma.lean`, 13 in `FockDGamma.lean`, 7 in
  `ExteriorPowerReorder.lean`) all unfold a `let` or a private definition
  (`dGammaAlternating`, `create`, the local `K`, `L`, `w`, `τ`); each target
  is definitionally the goal and kernel-checked. None papers over a missing
  lemma about a public concept, so I left them rather than churn working
  proofs. No `erw`, no non-terminal `simp` findings, no `sorry`/`axiom`/
  `native_decide` (also gate-checked).
- The private `exp_neg_mul_exp'` in `FockDGamma.lean` (and the inline twin
  in `UnitaryIntertwining.lean`) is not a Mathlib duplicate: Mathlib's
  `NormedSpace.exp_neg` needs a division ring, which `V →L[ℂ] V` is not; the
  four-line proof via `exp_add_of_commute` under the `ℚ`-algebra is the
  available route. Left in both places; merging them would mean a new public
  `ForMathlib` lemma used exactly twice.
- `extMap_comp_dGamma` is stated over a general commutative ring inside a
  section whose variables are complex inner product spaces. The extra
  generality costs nothing, its own binders shadow the section variables, and
  the same-pattern proof works; left, but noted in the `intertwine` section
  so the specialisation is explicit.
- `FockDGamma.lean` is 457 lines after the corollaries, above the
  "about 400 lines" convention. Splitting it would change the module named
  in the interface, which a reviewer should not do; the file is one module
  of the DAG by design. Flagged here for the orchestrator.
- Private helper names (`create`, `annihilate_ιMulti`, `continuousWedge`)
  and the long private proofs are as the prover left them: they are
  `private`, correctly so, with the public surface exactly the six outputs,
  the `DGamma` API, `exteriorPower.ιMulti_update_ordered` and
  `ContinuousLinearMap.norm_exp_comp_sub_comp_exp_le`. The latter two are
  genuinely general facts in Mathlib namespaces with docstrings, correctly
  placed in `ForMathlib/`; I checked their statements as part of the `hop`
  sign and the `time_bound` arguments above.
- `UnitaryIntertwining.norm_exp_comp_sub_comp_exp_le` assumes
  `CompleteSpace` where `FockDGamma` has finite dimensionality; that is the
  right Mathlib-level hypothesis and the specialisation at the use site is
  through instances. Left as is.
