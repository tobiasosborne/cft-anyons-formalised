# Lean review of virasoro-limit

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-four-lean-modules`, Lean files of commit `51e381d`, reviewed at head `5305ae0`.
File: `lean/CftAnyons/Results/Limits/VirasoroLimit.lean`.
Definitions used, already verified: `Defs/LocalModeSystem.lean`, `Defs/Virasoro.lean`,
`Defs/StageComparison.lean`.

Verdict: PASS

## Semantics

### The bracket instances

Three kinds of bracket occur. (1) Inside `IsMobiusWard` and `IsVirasoro` (db:
`mobius-ward`, `virasoro-relations`, in `Defs/Virasoro.lean`), `⁅L m, L n⁆` uses the
`[LieRing A] [LieAlgebra K A]` variables of those definitions. (2) In this file those
propositions are always written
`@IsMobiusWard ℂ (Module.End ℂ M.dom) _ LieRing.ofAssociativeRing LieAlgebra.ofAssociativeAlgebra`
(and likewise `IsVirasoro`), because no `LieRing (Module.End ℂ D)` instance synthesizes —
Mathlib cannot make `LieRing.ofAssociativeRing` a global instance (it would diamond
against the `LieRingModule` of an algebra on itself, as the comment in
`Mathlib/Algebra/Lie/OfAssociative.lean` records), so the interface's bare
`IsMobiusWard ℂ (M.L s)` has exactly this one elaboration. (3) Everywhere else in the
file, `⁅M.L s i, M.L (-s) n⁆` in `hmix` and `⁅M.L 1 m, M.L (-1) n⁆` in the conclusion, the
bracket is the ring `Bracket` instance on `Module.End ℂ M.dom`.

All three are the same commutator. `LieRing.ofAssociativeRing` does not define its own
bracket data: `LieRing` extends `Bracket`, and the field is filled by the ambient ring
`Bracket` instance, which is why Mathlib's `LieRing.of_associative_ring_bracket` is
proved by `rfl`. Both brackets therefore equal `x * y - y * x` with `*` composition of
linear maps (`Ring.lie_def`), and a single `rw [Ring.lie_def]` rewrites a mixed
explicit/ambient bracket equation on both sides at once. I checked, as `example`s in
`lean/scratch/ReviewLimits.lean` (not part of the library): the two bracket terms are
equal for `Module.End ℂ D` and for `E →L[ℂ] E`, and the explicit-instance `IsVirasoro`
is equivalent to its unfolding with the ambient bracket and the ordinary `Module ℂ`-smul
on endomorphisms — that last check also shows the `LieAlgebra.ofAssociativeAlgebra`
instance contributes no different scalar action (it is in fact Mathlib's global instance
at priority 100, and its module structure is the algebra's own). Hence there is no
instance diamond in what the statements *say*: hypotheses (i) and (ii) and the
conclusions all speak about the commutator in the Lie algebra of linear maps
`𝓓 → 𝓓` over `ℂ`, as the Lamport statement declares. The proof's local
`let : LieRing (Module.End ℂ M.dom) := LieRing.ofAssociativeRing` is the same choice,
not a third one.

Unfolded, then: `IsMobiusWard ℂ L` is
`∀ i ∈ ({-1, 0, 1} : Set ℤ), ∀ n : ℤ, L i * L n - L n * L i = ((i : ℂ) - (n : ℂ)) • L (i + n)`,
and `IsVirasoro ℂ L z` is
`∀ m n : ℤ, L m * L n - L n * L m = ((m : ℂ) - (n : ℂ)) • L (m + n) +
((((m : ℂ) ^ 3 - (m : ℂ)) / 12) * (if m + n = 0 then (1 : ℂ) else 0)) • z`
in `Module.End ℂ M.dom`, where the inner product, where used, is linear in the second
slot and `M.dom` elements coerce to `𝓗` preserving norms and scalar multiplication.

### Output `relations`: `CftAnyons.LocalModeSystem.exists_isVirasoro`

Interface, quoted (type): "`[l.NeBot] (M) (hW : ∀ s : ℤˣ, IsMobiusWard ℂ (M.L s))
(hmix : ∀ (s : ℤˣ) (i : ℤ), i ∈ ({-1, 0, 1} : Set ℤ) → ∀ n, ⁅M.L s i, M.L (-s) n⁆ = 0)
(𝒜) (h𝒜) (hloc) : ∃ c : ℤˣ → ℝ, (∀ s, IsVirasoro ℂ (M.L s) (((c s : ℝ) : ℂ) •
(1 : Module.End ℂ M.dom))) ∧ (∀ m n, ⁅M.L 1 m, M.L (-1) n⁆ = 0)`"; statement: there are
real `c⁺, c⁻` with `[L^s_m, L^s_n] = (m - n) L^s_{m+n} + (c^s / 12)(m³ - m) δ_{m+n, 0} 1`
on `𝓓` for both `s`, and `[L⁺_m, L⁻_n] = 0`.

Lean, unfolded (by the previous section): the identical formula. Agreement:

- *Hypotheses.* `hW` is Ward for every `s : ℤˣ` — both chiralities, since `ℤˣ = {1, -1}`
  under the coercion to `ℤ`. `hmix` binds `s`, then `i : ℤ` with the membership
  hypothesis `i ∈ {-1, 0, 1}` before `∀ n`: for each chirality and each Möbius index,
  the bracket with every mode of the opposite chirality `-s` vanishes. `-s` is negation
  in `ℤˣ` and coerces to `-(s : ℤ)` (checked in the probe file by cases on
  `Int.units_eq_one_or`), i.e. the other chirality, as written. (The Lamport proof uses
  only `s = 1, i = 0`; the hypothesis kept is the interface's, neither trimmed nor
  extended.) `𝒜`, `h𝒜`, `hloc` are as in `central-term-scalar.scalar`, in the same order.
- *The existential order.* One function `c : ℤˣ → ℝ` is produced before the conjunction,
  and both conjuncts may use it: `(∀ s, IsVirasoro … (c s)) ∧ (∀ m n, mixed = 0)`. Since
  `ℤˣ` has exactly the two elements `1, -1`, this is the pair `c⁺, c⁻` of the statement,
  chosen simultaneously for both chiralities; it is not `∀ s, ∃ c` (which would say the
  same here only after choice on a two-element type) and, more importantly, the mixed
  commutation is asserted for the same fixed families, with no existential inside the
  second conjunct. Reality is in the codomain `ℝ` of `c`, cast `(c s : ℂ)` in the
  central element `((c s : ℂ)) • (1 : Module.End ℂ M.dom)`.
- *The cocycle, normalisation and delta.* For `z = (c s : ℂ) • 1`, the central summand
  is `((((m : ℂ)^3 - m) / 12) * (if m + n = 0 then 1 else 0)) • ((c s : ℂ) • 1)`
  `= ((((m^3 - m) / 12) * δ * (c s : ℂ)) • 1` by `smul_smul` and commutativity of `ℂ`, i.e.
  `(c^s / 12)(m³ - m) δ_{m+n, 0} 1`. The polynomial is in the first index `m` (the cast of
  the integer `m`, cubed, minus itself, over `12` in `ℂ` — characteristic zero, so no
  junk division), the Kronecker factor is the `if m + n = 0 then (1 : ℂ) else 0`
  multiplied *before* the scalar action, and the `δ` is on `m + n = 0`, not `m = n`.
  Consistency at the values the rest of the strand uses: the cocycle vanishes at
  `m ∈ {-1, 0, 1}` (whence Ward is contained in Virasoro, `IsVirasoro.isMobiusWard`),
  and at `(m, n) = (2, -2)` it is `(8 - 2) / 12 = 1 / 2`, giving the `c / 2` of the
  `vacuum` output and of `central-charge-diagnostic`. The linear term is
  `((m : ℂ) - (n : ℂ)) • L (m + n)`, casts of both indices, difference in `ℂ`.
- *The mixed conclusion.* Only the orientation `⁅M.L 1 m, M.L (-1) n⁆ = 0` for all
  `m n : ℤ` is asserted, with the literals `1, -1 : ℤˣ` — that is `[L⁺_m, L⁻_n] = 0`.
  The reverse orientation follows for a consumer by antisymmetry of the commutator
  (`⁅y, x⁆ = -⁅x, y⁆`), but it is not part of the statement on either side; the
  interface's type field has the same single orientation.
- *Edge cases.* All identities are in `Module.End ℂ M.dom`: on `𝓓` only, nothing about
  closures or boundedness, matching the statement and its remark. If `𝓗 = 0` then
  `𝓓 = 0`, every endomorphism is `0 = (c : ℂ) • 1` for any `c`, and the charges are
  non-unique — the existential still holds, on both sides; uniqueness is not claimed.

### Output `vacuum`: `CftAnyons.LocalModeSystem.centralCharge_eq_norm_sq`

Interface, quoted (type): "`[l.NeBot] (M) (c : ℝ) (Ω : M.dom) (hΩ : ‖(Ω : 𝓗)‖ = 1)
(s : ℤˣ) (h0 : M.L s 0 Ω = 0) (h2 : M.L s 2 Ω = 0) (hc : IsVirasoro ℂ (M.L s)
((c : ℂ) • 1)) : c = 2 * ‖(M.L s (-2) Ω : 𝓗)‖ ^ 2`"; statement: such a unit vacuum gives
`c = 2‖L^s_{-2} Ω‖² ≥ 0`.

Lean, unfolded: the identical formula, `hc` with the explicit instances (same commutator
proposition as above), `(c : ℂ) • (1 : Module.End ℂ M.dom)` as central element. No Ward,
mixed or coarse-locality hypothesis appears — only `[l.NeBot]` from the context, which
the type field also carries (it is what the adjoint input `inner_L_neg` needs; the
statement paragraph does not repeat it because the type field is the contract).
`h0`, `h2` are equalities in the subtype `𝓓`, `hΩ` is the norm in `𝓗` of the coercion
(the same as the subtype norm). The conclusion is an equality in `ℝ`,
`c = 2 * ‖(L s (-2) Ω : 𝓗)‖ ^ 2` with the square of the nonnegative real norm; the
statement's trailing `≥ 0` is a consequence a consumer reads off the right side, not a
second conjunct, on either side. Instantiating `hc` at `(2, -2)` indeed gives
`⁅L 2, L (-2)⁆ = (4 : ℂ) • L 0 + (1/2 : ℂ) • ((c : ℂ) • 1)`: linear coefficient
`2 - (-2) = 4`, cocycle `(2³ - 2) / 12 * 1 = 1 / 2` since `2 + (-2) = 0`, which with
`h0, h2, hΩ` and the adjoint identity returns exactly `c / 2 = ‖L (-2) Ω‖²`. Edge cases:
a `c` not arising from `relations` is allowed (any real satisfying `hc`); if `𝓗 = 0`,
`hΩ` is unsatisfiable and both sides are vacuous; `Ω ∈ 𝓓` but the norm and the mode
output are read in `𝓗`, so no domain subtlety enters the value of the right side.

## Refactored

Nothing. The file is 92 lines, both registered statements match with no form change,
and there was no clearly better local rewrite that keeps names and meaning (see below).

## Left as is, with the reason

- The explicit `@IsMobiusWard`/`@IsVirasoro` instance arguments: forced by the absence
  of a global `LieRing` instance (previous section); writing
  `attribute [local instance] LieRing.ofAssociativeRing` instead, as
  `Defs/Virasoro.lean` floats, would only hide the same choice and would have to be
  repeated in every consuming file to keep the statements elaborating identically.
- `centralCharge_eq_norm_sq` re-derives the `(2, -2)` instance of the Virasoro
  relations (eight lines, repeated once more in `CentralChargeDiagnostic.lean`).
  Extracting a lemma would create a public declaration no database entry names, and a
  `private` copy cannot be shared across the two files; the duplication is the cost of
  the one-definition discipline here and is smaller than the bureaucracy.
- The proof uses only `hmix 1 0` and `hW 1` at `i = 0` for the mixed conclusion, as the
  Lamport remark records; the fuller hypotheses are the interface's and stay.
- No unused imports (the single public import is the DAG predecessor), no `erw`,
  `@[simp]`, `sorry` or `native_decide` (also gate-checked). The one `change` is in
  the arithmetic at the end of `centralCharge_eq_norm_sq`, restating a cast of a squared
  norm; it hides no missing lemma.
