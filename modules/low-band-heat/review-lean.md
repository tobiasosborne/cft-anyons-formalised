# Lean review of low-band-heat

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/implement-low-band-heat`, reviewed at commit `ba01611`.
File: `lean/CftAnyons/Results/Carrier/LowBandHeat.lean`.
Definitions used: `lean/CftAnyons/Defs/LowBand.lean` (db: `low-band-setting`),
`lean/CftAnyons/Defs/TraceNorm.lean` (db: `trace-norm`), both verified.

Verdict: PASS

## Semantics

Conventions. The file's section variables are `K H : Type*` with
`[NormedAddCommGroup _] [InnerProductSpace ℂ _] [FiniteDimensional ℂ _]` on
both, and `{U : K →L[ℂ] H} {A B : H →L[ℂ] H} {β Γ : ℝ}` implicit; a variable is
part of a theorem only when mentioned. `exp` is `NormedSpace.exp` (db:
`operator-exponential`), the series `∑ X^k/k!` in the Banach algebra of
continuous endomorphisms; `traceNorm X = (trace |X|).re` with `|X| = CFC.abs X`
(db: `trace-norm`, `Tr((X†X)^{1/2})`); `≤` on operators is Mathlib's Loewner
order (db: `loewner-order`); `.adjoint` is `ContinuousLinearMap.adjoint`;
`∘L` is composition, applied right to left.

### The hypothesis package `LowBand` against the setting of `heat_bound`

The interface's setting is: `U` an isometry (`U.adjoint ∘L U = 1`), `P := U ∘L
U.adjoint`, `A ∘L P = 0`, `Γ • (1 - P) ≤ A`, `IsSelfAdjoint B`, `‖B‖ ≤ β`,
`4 * β < Γ`, on finite-dimensional `K, H`. The Lean theorems do not repeat
these binders; they take one hypothesis `h : LowBand U A B β Γ`.

Unfolded, `CftAnyons.LowBand` (a `Prop`-valued structure over
`[CompleteSpace K] [CompleteSpace H]`) is the conjunction of exactly:
`adjoint_comp_self : U† ∘L U = 1` (where `U†` is `U.adjoint`),
`comp_proj : A ∘L (U ∘L U†) = 0`, `smul_compl_le : Γ • (1 - U ∘L U†) ≤ A` with
the real scalar `Γ` and the Loewner order, `isSelfAdjoint : IsSelfAdjoint B`,
`norm_le : ‖B‖ ≤ β`, `four_mul_lt : 4 * β < Γ`. So the package contains neither
more nor less than the six interface hypotheses: I checked the `↔` between
`LowBand U A B β Γ` and the explicit sixfold conjunction as an `example` in
`lean/scratch/ReviewA.lean` (not in the library). Two form differences carry
no content: `CompleteSpace` is automatic from `FiniteDimensional` in the
theorems' context (the standard instance), so no interface situation is
excluded; and `U, A, B, β, Γ` are implicit in Lean, explicit in the type
field, but they are determined by `h`, so the quantification is the same.
Derived facts the proofs use (`0 ≤ β` from `‖B‖ ≤ β`, hence `0 < Γ` and
`β < Γ - β`, self-adjointness of `A` from the Loewner hypothesis) are proved
in the verified `LowBandAngles` API, not assumed. In particular `Γ ≠ 0`
follows, so every division by `Γ` below is a genuine quotient, not a junk
value; conversely the interface excludes `Γ ≤ 0` by the same route.

### Output `heat_bound`: `CftAnyons.LowBand.traceNorm_heat_sub_le`

Interface, quoted (type): "`(U) (hU) (A B) (β Γ) (let P := U ∘L U.adjoint)
(hAP) (hA) (hB) (hBn) (hΓ) (let K₀ := U.adjoint ∘L B ∘L U) (κ : ℝ)
(hκ : -κ • 1 ≤ K₀) (D) (hD : ‖D‖ ≤ 1) (ζ) (hζ : ‖D - U‖ ≤ ζ) (t : ℝ) (ht : 0 ≤ t)
(let ε := 8 * β ^ 2 / Γ) : traceNorm (exp (-(t:ℂ) • (A + B)) - D ∘L
exp (-(t:ℂ) • K₀) ∘L D.adjoint) ≤ (finrank ℂ H - finrank ℂ K) *
Real.exp (-t * (Γ - β)) + (t * ε * Real.exp (t * (κ / 2 + ε)) +
2 * (4 * β / Γ + ζ) * Real.exp (t * κ / 2)) *
(trace (exp (-(t/2:ℂ) • K₀))).re`".

Lean, unfolded: given `h : LowBand U A B β Γ` (above), `κ : ℝ` with
`hκ : -κ • 1 ≤ U.adjoint ∘L B ∘L U` (Loewner, `1` the identity on `K`, `-κ`
a real scalar), `D : K →L[ℂ] H` with `‖D‖ ≤ 1`, `ζ : ℝ` with `‖D - U‖ ≤ ζ`,
`t : ℝ`, `0 ≤ t`, and the local definitions `K₀ := U.adjoint ∘L B ∘L U`
(an operator on `K`) and `ε := 8 * β ^ 2 / Γ` (real division), the claim is
`traceNorm (exp (-t • (A + B)) - D ∘L exp (-t • K₀) ∘L D.adjoint) ≤
((finrank ℂ H : ℝ) - finrank ℂ K) * Real.exp (-t * (Γ - β)) +
(t * ε * Real.exp (t * (κ / 2 + ε)) + 2 * (4 * β / Γ + ζ) * Real.exp (t * κ / 2)) *
(LinearMap.trace ℂ K (exp (-(t / 2) • K₀) : K →L[ℂ] K)).re`, an inequality of
real numbers. The substraction inside `traceNorm` and the composites
`D ∘L exp _ ∘L D.adjoint` are operators on `H`, in that order.

Agreement, point by point:

- *Real against complex scalars in the exponentials.* Lean writes `exp (-t • X)`
  with the real scalar `-t`; the type field writes `exp (-(t:ℂ) • X)`. These
  are the same operator: for a complex operator algebra, real scalar
  multiplication by `s` is complex scalar multiplication by `(s : ℂ)` (the
  `ℝ`-module structure is restriction of scalars along `ℝ → ℂ`). I verified
  `(-t • X) = (-(t:ℂ) • X)`, its `exp` form, and the whole interface-form
  statement (with `-(t:ℂ)` and `-((t:ℂ)/2)`) as `example`s derived from the
  registered theorem in `lean/scratch/ReviewA.lean`. The heat operators are
  `e^{-tT}` and `e^{-tK_0}` with `T = A + B`, as the statement says; there is
  no factor `i` and no complex time on either side.
- *The half time in the trace.* The last factor is
  `(trace (exp (-(t/2) • K₀))).re` on both sides: the trace is
  `LinearMap.trace ℂ K` of the heat operator of `K₀` at time `t/2` (real
  division of `t` by `2`), on the space `K`, and `.re` is `Complex.re`, as in
  the type field. (For the self-adjoint `K₀ = U†BU` the trace is in fact a
  nonnegative real, but neither side needs or states that.)
- *`(dim H - dim K)` as a real difference.* Lean has
  `((Module.finrank ℂ H : ℝ) - Module.finrank ℂ K)`: both dimensions are cast
  to `ℝ` and subtracted in `ℝ`. It is not truncated natural subtraction. The
  distinction is in any case vacuous under the hypotheses, since the isometry
  `U : K → H` is injective and `finrank ℂ K ≤ finrank ℂ H`, but the Lean form
  is the genuine difference the statement writes, also if read without that
  remark.
- *Every constant.* Left factor of the second summand:
  `t * ε * Real.exp (t * (κ / 2 + ε))` with `ε = 8 * β^2 / Γ` — the `8`, the
  square on `β`, the `/2` on `κ` inside the exponential, and the prefactor
  `t * ε` all match; right factor: `2 * (4 * β / Γ + ζ) * Real.exp (t * κ / 2)`
  — the outer `2`, the `4 * β / Γ` (and not `4 * β / (Γ + ζ)` or similar), and
  the exponent `t * κ / 2 = (t * κ)/2` match `e^{tκ/2}`. The first summand's
  exponent is `-t * (Γ - β)`, matching `e^{-t(Γ-β)}` with `λ = Γ - β`, and it
  is multiplied by `Real.exp`, not by a complex exponential then real-parted.
  `κ` enters only through `hκ : -κ • 1 ≤ K₀` and these two exponentials; `ζ`
  enters only through `‖D - U‖ ≤ ζ` and the `2(4β/Γ + ζ)` term. `ζ` is
  unconstrained as a real on both sides (a negative `ζ` makes `hζ`
  unsatisfiable unless the norm is `0`-bounded accordingly — equally on both
  sides).
- *Both directions.* The `let`s `K₀` and `ε` occur in both the type field and
  the Lean statement and unfold definitionally to the same terms (`hκ` in
  Lean has `K₀` already inlined, which is the same hypothesis). With the
  `LowBand` unpacking above, every hypothesis of one side is a hypothesis of
  the other and the conclusions are identical real inequalities, so the Lean
  theorem is neither weaker nor stronger. Edge cases: `t = 0` is included
  (`0 ≤ t` both sides) and gives `traceNorm (1 - D ∘L D.adjoint) ≤
  (dim H - dim K) + 2(4β/Γ + ζ) * dim K`; `dim K = 0` or `dim H = 0` make the
  operators and traces `0` with no division by a dimension anywhere; there is
  no assertion for `t < 0` on either side.

### Output `evolution_bound`: `CftAnyons.LowBand.norm_evolution_sub_le`

Interface, quoted: "(setting of heat_bound, κ not needed) (t : ℝ) :
`‖exp ((-(t:ℂ) * I) • (A + B)) ∘L D - D ∘L exp ((-(t:ℂ) * I) • K₀)‖ ≤
2 * (4 * β / Γ + ζ) + |t| * ε`", statement: for every real `t`,
`‖e^{-itT}D - De^{-itK_0}‖ ≤ 2(4β/Γ + ζ) + |t|ε`.

Lean, unfolded: `h : LowBand U A B β Γ`, `D : K →L[ℂ] H`, `_hD : ‖D‖ ≤ 1`,
`ζ : ℝ`, `hζ : ‖D - U‖ ≤ ζ`, `t : ℝ` unrestricted, `K₀ := U.adjoint ∘L B ∘L U`
as a `let`, conclusion
`‖exp ((-(t:ℂ) * Complex.I) • (A + B)) ∘L D - D ∘L exp ((-(t:ℂ) * Complex.I) • K₀)‖
≤ 2 * (4 * β / Γ + ζ) + |t| * (8 * β ^ 2 / Γ)` in the operator norm on
`K →L[ℂ] H`.

Agreement: this is the type field verbatim. The scalar `-(t:ℂ) * Complex.I`
is `-it`; the first exponential acts on `H` and is composed on the right with
`D`, the second acts on `K` and is composed on the left with `D`, in that
order; `|t|` is the real absolute value multiplying `ε = 8β²/Γ`, written out
since this theorem has no `let ε`. No `κ` and no lower-bound hypothesis
appear, as the interface prescribes; `t` ranges over all of `ℝ`, negative
included, where both sides use `|t|`. The contraction hypothesis `_hD` is
present (the "setting of heat_bound" includes it) although the proof, via
`effective-heat.evolution_bound`, does not need it — that makes the Lean
statement exactly the interface's, not weaker; dropping `_hD` would
strengthen it beyond what was registered, so I left it (see below).

### Output `heat_limit`: `CftAnyons.LowBand.tendsto_traceNorm_heat_sub`

Interface, quoted (type): families `K H : ℕ → Type*` with instances and
`U n, A n, B n, D n, β n, Γ n` as in `heat_bound` for every `n`; a common
`κ` with `∀ n, -κ • 1 ≤ K₀ n`; `htr : ∀ s > 0, ∃ C, ∀ n,
(trace (exp (-(s:ℂ) • K₀ n))).re ≤ C`;
`β n ^ 2 / Γ n → 0`, `β n / Γ n → 0`, `‖D n - U n‖ → 0`;
`hdim : ∀ t > 0, finrank ℂ (H n) * Real.exp (-t * (Γ n - β n)) → 0`;
conclusion `∀ t > 0, traceNorm (exp (-(t:ℂ) • (A n + B n)) -
D n ∘L exp (-(t:ℂ) • K₀ n) ∘L (D n).adjoint) → 0`, all limits along `atTop`
to `𝓝 0`.

Lean, unfolded: `{K H : ℕ → Type*}` with `[∀ n, NormedAddCommGroup (K n)]`,
`[∀ n, InnerProductSpace ℂ (K n)]`, `[∀ n, FiniteDimensional ℂ (K n)]` and
likewise for `H`; implicit families `{U : ∀ n, K n →L[ℂ] H n}`,
`{A B : ∀ n, H n →L[ℂ] H n}`, `{β Γ : ℕ → ℝ}`; hypotheses
`h : ∀ n, LowBand (U n) (A n) (B n) (β n) (Γ n)` (the six conditions above,
for every `n`), `D : ∀ n, K n →L[ℂ] H n` with `hD : ∀ n, ‖D n‖ ≤ 1`, then
`κ : ℝ` with `hκ : ∀ n, -κ • 1 ≤ (U n).adjoint ∘L B n ∘L U n`,
`htr : ∀ s : ℝ, 0 < s → ∃ C, ∀ n, (LinearMap.trace ℂ (K n)
(exp (-s • ((U n).adjoint ∘L B n ∘L U n)) : K n →L[ℂ] K n)).re ≤ C`,
`hε : Tendsto (fun n ↦ β n ^ 2 / Γ n) atTop (𝓝 0)`,
`hη : Tendsto (fun n ↦ β n / Γ n) atTop (𝓝 0)`,
`hζ : Tendsto (fun n ↦ ‖D n - U n‖) atTop (𝓝 0)`,
`hdim : ∀ t : ℝ, 0 < t → Tendsto (fun n ↦ (finrank ℂ (H n) : ℝ) *
Real.exp (-t * (Γ n - β n))) atTop (𝓝 0)`, and conclusion
`∀ t : ℝ, 0 < t → Tendsto (fun n ↦ traceNorm (exp (-t • (A n + B n)) -
D n ∘L exp (-t • ((U n).adjoint ∘L B n ∘L U n)) ∘L (D n).adjoint)) atTop (𝓝 0)`.

Agreement, with attention to the quantifiers:

- *`κ` is common to all `n`*: one real `κ`, bound before `hκ : ∀ n, …`. Lean
  does not have `∀ n, ∃ κ, …`, which would be a strictly weaker hypothesis
  (hence a stronger theorem) than the interface's "there is κ with … for all
  n"; as stated the two coincide.
- *The trace bound `htr`*: the order is `∀ s > 0, ∃ C, ∀ n` on both sides —
  for each positive time `s` one constant `C : ℝ` (its type is forced by
  `≤ C` against a real part) bounds the traces uniformly in `n`. It is not
  `∀ n, ∃ C` (vacuous) and not `∃ C, ∀ s > 0` (stronger than stated). The
  bounded quantity is `(Tr e^{-sK_{0,n}}).re` with the real scalar `-s`,
  equal to the interface's `-(s:ℂ)` form by the same restriction-of-scalars
  identification as in `heat_bound`. The hypothesis is only an upper bound,
  as written in the statement ("are bounded in `n`" is spelled out in the
  type field as this one-sided bound); no lower bound or `|·|` is smuggled in.
- *The three vanishing quantities* are `β n ^ 2 / Γ n`, `β n / Γ n` and
  `‖D n - U n‖`, each `Tendsto … atTop (𝓝 0)`. Note `hε` has no factor `8`
  and `hη` no factor `4`: exactly as the interface states them (the proof
  supplies the constants by `Tendsto.const_mul` and squeezing, which is
  legitimate since multiplication by a nonzero constant preserves convergence
  to `0` in both directions — so even read as a hypothesis on
  `8β²/Γ` it would be equivalent). There is no `ζ n` family: the interface's
  "`D_n` as in heat_bound" is realised by `hD : ∀ n, ‖D n‖ ≤ 1` plus the
  stated convergence of `‖D n - U n‖` itself, which is the `ζ`-free form the
  type field writes.
- *`hdim`* quantifies `∀ t > 0` outside the limit, and the quantity is
  `(finrank ℂ (H n) : ℝ) * Real.exp (-t * (Γ n - β n))` — `dim H_n` alone, not
  `dim H_n - dim K_n`, matching the statement (this is the form
  `effective-heat.heat_limit` consumes; the interface deliberately assumes
  the complement term in this stronger-looking but stated form).
- *The conclusion* is `∀ t > 0` outside, `Tendsto (fun n ↦ traceNorm …)
  atTop (𝓝 0)` inside, with the same difference of heat operators, the same
  composition order `D n ∘L exp _ ∘L (D n).adjoint`, and real time scalars as
  in `heat_bound`. No uniformity in `t` is claimed or needed on either side;
  `t = 0` is excluded on both sides (at `t = 0` the trace norm is
  `‖1 - D_nD_n†‖_1`, which need not tend to `0`, so the exclusion is
  essential and present).
- Divisions `β n ^ 2 / Γ n`, `β n / Γ n` are genuine for every `n`, since
  `h n` gives `0 < Γ n` as above; the limits are therefore about the stated
  ratios, with no `Γ n = 0` junk values. Implicitness of the families again
  changes nothing: they are determined by `h` and `D`.

Hence in both directions the Lean `heat_limit` assumes and concludes exactly
what the interface does.

## Refactored

Nothing. The three registered statements already match the interface with no
form change needed, and the small private API (`threshold_lt`,
`polarIsometry_reduces`, `le_re_inner_polarIsometry`,
`norm_sub_polarIsometry_le`) is correctly `private`. The conversion checks
above were done in `lean/scratch/ReviewA.lean`, which is not part of the
library.

## Left as is, with the reason

- No instance diamonds to fix: the file declares no instances. The only
  instances in the statements are the given ones on `K, H` (resp. the
  dependent families `∀ n, …` in `heat_limit`, which is the form
  `lean/ARCHITECTURE.md` decision 3 prescribes) and the standard
  finite-dimensional completeness used to view `LowBand`'s `CompleteSpace`
  fields.
- `norm_evolution_sub_le` keeps its unused contraction hypothesis `_hD`
  (underscore-named, so no linter noise): the interface's "setting of
  heat_bound" includes `‖D‖ ≤ 1`, and removing it would restate a registered
  output. The supplied input `effective-heat.evolution_bound` makes the same
  choice in the other direction and documents it; here the registered form
  wins.
- The real scalar `-t • X` (rather than `-(t:ℂ) • X`) in the heat
  exponentials was left: it is the form of the verified input
  `effective-heat.heat_bound`, the two are equal on the nose as operators
  (checked above), and rewriting the registered statements to the complex
  form would churn the proofs without changing meaning.
- `threshold_lt` duplicates a two-line arithmetic consequence that also
  exists privately inside `LowBandAngles.lean`; that copy is `private` to
  its file, so there is nothing public to reuse, and a new public lemma for
  two lines of `linarith` is not warranted.
- No `erw`, no non-terminal `simp`, no `sorry`/`axiom`/`native_decide`
  (also gate-checked); imports are the three DAG inputs of the module
  (`EffectiveHeat`, `LowBandCompression`, `SpectralGap`), each used.
