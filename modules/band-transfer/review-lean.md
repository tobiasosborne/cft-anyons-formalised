# Lean review of band-transfer

Reviewer: Muse Wonder Full 1.0. Prover: GPT-6.2 Sol. Date: 2026-12-17.
Branch `t3/formalize-fock-dgamma-band-transfer`, reviewed at commit `3e00e8a`.
File: `lean/CftAnyons/Results/Modes/BandTransfer.lean` (with
`lean/CftAnyons/Defs/DGamma.lean`, reviewed in the fock-dgamma review).
The Lamport review of this module was waived (`review_waived` in the
interface), so this is its only review; Lean has checked the proofs, and what
follows checks that the statements say what the interface says.

Verdict: PASS

## Semantics

Section variables: `E F : Type*`, finite-dimensional complex inner product
spaces. `finrank ℂ E` is `Module.finrank ℂ E`, the complex dimension, written
`n` and `dim E` below. For a symmetric `h : E →ₗ[ℂ] E`,
`hh.eigenvectorBasis rfl : OrthonormalBasis (Fin (finrank ℂ E)) ℂ E` and
`hh.eigenvalues rfl : Fin (finrank ℂ E) → ℝ` are Mathlib's
`LinearMap.IsSymmetric.eigenvectorBasis`/`eigenvalues` at the definitional
`rfl : finrank ℂ E = finrank ℂ E` (db truth
`mathlib-selfadjoint-eigenbasis`). Two facts about them drive everything
below, both checked in the pinned Mathlib
(`Mathlib/Analysis/InnerProductSpace/Spectrum.lean`, file docstring at line
41 and `eigenvalues_antitone` at line 308): the eigenvalues are listed in
**decreasing** order, `Antitone (hh.eigenvalues rfl)`, i.e.
`λ_0 ≥ λ_1 ≥ ⋯ ≥ λ_{n-1}` in the 0-based indexing of `Fin n`, and
`h (eigenvectorBasis i) = (λ_i : ℂ) • eigenvectorBasis i`. So the `r`
*smallest* eigenvalues, with multiplicity, are the *last* `r` in Mathlib's
list: indices `n - r, …, n - 1`. The `r`-th smallest in the interface's
1-based ascending notation is `λ_{n-r}`, and the `(r+1)`-th smallest is
`λ_{n-r-1}` (both 0-based). Also unfolding as needed:
`U.starProjection : E →L[ℂ] E` is the orthogonal projection onto the
submodule `U` (Mathlib `Submodule.starProjection`, equal to
`orthogonalProjectionOnto` composed with the inclusion), `U.subtype` is the
inclusion `U →ₗ E`, `eigenspace A c` and `HasEigenvalue A c` are
`Module.End`'s, and `LinearMap.trace ℂ E` is the trace.

### Output `filled_band`: `CftAnyons.Modes.dGamma_ground_eq_wedge_band`

Interface, quoted: type "(h : E →ₗ[ℂ] E) (hh : h.IsSymmetric) (r : ℕ)
(hr : r ≤ finrank E) (hgap : 1 ≤ r → r < finrank E → λ_r(h) < λ_{r+1}(h)) :
the eigenspace of dGamma r h for its least eigenvalue is the line
Λ^r(P) := range (exteriorPower.map r (subtype of ran P)), where P is the
spectral projection of h onto its r lowest eigenvalues (counted with
multiplicity), and that eigenvalue is tr(hP)"; statement: "Let $h$ be
self-adjoint on a finite-dimensional complex inner product space $E$,
$r\le\dim E$, and assume that the $r$-th smallest eigenvalue of $h$ is
strictly smaller than the $(r+1)$-th if $1\le r<\dim E$. Let $P$ be the
spectral projection onto the eigenvectors of the $r$ smallest eigenvalues,
so $\operatorname{rank}P=r$. Then the least eigenvalue of $\dG{r}{h}$ is
$\Tr(hP)$ and its eigenspace is the line $\Ext{r}{(PE)}\subset\Ext{r}{E}$."

Lean, unfolded: for `h : E →ₗ[ℂ] E`, `hh : h.IsSymmetric`
(`∀ x y, ⟪h x, y⟫ = ⟪x, h y⟫`), `r : ℕ`, `hr : r ≤ finrank ℂ E`, and

`hgap : ∀ (hr₀ : 0 < r) (hr₁ : r < finrank ℂ E),
hh.eigenvalues rfl ⟨finrank ℂ E − r, by omega⟩ <
hh.eigenvalues rfl ⟨finrank ℂ E − r − 1, by omega⟩`,

set (the statement's two `let`s)

`U := span ℂ (eigenvectorBasis '' {i : Fin (finrank ℂ E) | finrank ℂ E − r ≤
i.val})`, `τ := LinearMap.trace ℂ E (h ∘ₗ U.starProjection.toLinearMap) : ℂ`.

The conclusion is the fourfold conjunction

1. `τ = (τ.re : ℂ)`,
2. `IsLeast {t : ℝ | (dGamma r h).HasEigenvalue (t : ℂ)} τ.re`,
3. `(dGamma r h).eigenspace τ = (exteriorPower.map r U.subtype).range`,
4. `finrank ℂ ((dGamma r h).eigenspace τ) = 1`.

Agreement of the hypotheses:

- *Self-adjoint*: the interface's own type field says `h.IsSymmetric`; the
  statement's words "self-adjoint" match because `IsSymmetric` and
  `IsSelfAdjoint` are equivalent for linear maps on inner product spaces
  (`LinearMap.isSymmetric_iff_isSelfAdjoint`, re-checked in
  `scratch/Conversions.lean`). Identical, in both directions.
- *`r ≤ dim E`*: identical (`hr`). Its role is to make the natural
  subtraction `finrank − r` exact rather than truncated; see below.
- *The gap*: in Mathlib's decreasing list, `eigenvalues ⟨n − r⟩` is the
  `r`-th smallest eigenvalue with multiplicity (the largest of the `r`
  smallest) and `eigenvalues ⟨n − r − 1⟩` is the `(r+1)`-th smallest (the
  smallest outside the band), so `hgap` says `λ_r < λ_{r+1}` in the
  interface's 1-based ascending notation — the inequality points the right
  way, «small inside the band < next outside», precisely because the indices
  are read in decreasing order. The natural subtractions are exact under
  the hypotheses in context: `hr` gives `r ≤ n`, `hr₀ : 0 < r` gives
  `n − r < n`, and `hr₁ : r < n` gives `n − r − 1 ≤ n − 1 < n` (this is what
  the two `by omega` membership proofs of the `Fin` indices are). The form
  `∀ (hr₀ : 0 < r) (hr₁ : r < n), …` is the interface's implication
  `1 ≤ r → r < n → …` (a `∀` over proofs of propositions is an implication;
  `0 < r` and `1 ≤ r` are the same proposition on `ℕ`), up to proof
  irrelevance of the `Fin` indices, whose `.val`s do not depend on which
  proofs are supplied. In particular the hypothesis is vacuous when `r = 0`
  (no `hr₀`) and when `r = n` (no `hr₁`), exactly "vacuous when `r = 0` or
  `r = dim`" in the module notes.

Agreement of the band and of `τ`: `U` is the span of the eigenvectors with
indices `i.val ≥ n − r`, i.e. the `r` eigenvectors of the `r` smallest
eigenvalues — the subspace the interface calls `PE`/`ran P`. Three things
need an argument, and all three hold. (i) *It has `r` generators*: the
index set `{i | n − r ≤ i.val}` has cardinality `r` for `r ≤ n` (the private
`card_tail`), and the generators are distinct members of an orthonormal
basis, so `U` has rank `r`, as the statement says of `P`. The subtraction is
again exact under `hr`; at `r = 0` the condition `n ≤ i.val` is impossible
(`i.isLt`), so `U = ⊥`, and at `r = n` it is `0 ≤ i.val`, always true, so
`U = ⊤`. (ii) *It does not depend on Mathlib's chosen eigenbasis*: any
eigenbasis ambiguity is inside eigenspaces. All eigenvalues at tail indices
are `≤ λ_{n−r}` and all at non-tail indices are `≥ λ_{n−r−1}` (antitonicity);
when `0 < r < n` the gap `λ_{n−r} < λ_{n−r−1}` forbids one eigenvalue from
occurring on both sides of the cut, so the cut never splits an eigenspace
and `U` is the sum of the eigenspaces for the eigenvalues `≤ λ_{n−r}`, a
basis-independent subspace. At `r = 0` and `r = n`, `U` is `⊥` resp. `⊤` in
any basis. This is exactly the content the interface packages as "the
spectral projection onto the `r` smallest eigenvalues" — without the gap
that phrase would not determine a projection, and both sides exclude that
case the same way. (iii) *`U.starProjection` is that spectral projection*:
the spectral projection of a self-adjoint `h` with range `U` is, by the
definition in db: `projection`, the orthogonal projection with that range,
and the orthogonal projection onto a subspace is unique; on the eigenbasis
it fixes the tail vectors and kills the rest (the private
`starProjection_span_basis`). So `τ = tr(h ∘ₗ P)` with `P` the interface's
projection, as an element of `ℂ` (composition as linear maps after
`toLinearMap`, the same operator as `hP`).

Agreement of the conclusions: conjunct 1 says the complex trace `τ` is the
real number `τ.re` (true because it is a sum of real eigenvalues), which is
what lets "the least eigenvalue is `Tr(hP)`" be a statement about a real
number at all. Conjunct 2 says `τ.re` belongs to, and is least in, the set
of real numbers `t` such that `(t : ℂ)` is an eigenvalue of `dΓ_r h` —
i.e. `τ` is an eigenvalue and no smaller real eigenvalue exists. The one
place where Lean's quantifier is visibly narrower than the words is here:
the words "least eigenvalue" range over all eigenvalues, Lean's set only
over real ones. The two agree after the standard argument that there is
nothing else to range over: `h` symmetric makes `dΓ_r h` self-adjoint on
`⋀[ℂ]^r E` (by `adjoint_dGamma` of fock-dgamma, or directly from the same
eigenbasis diagonalisation the proof uses: every eigenvalue of `dΓ_r h` is
a sum of `r` eigenvalues of `h`), and a self-adjoint operator has only real
eigenvalues. So the least real eigenvalue is the least eigenvalue; neither
direction loses content, but a consumer must take that one step to read
conjunct 2 as the interface's sentence. Conjunct 3 is the interface's
`range (exteriorPower.map r (subtype of ran P))` with `ran P = U`, for the
eigenspace at the complex number `τ` — the same eigenvalue as `τ.re` by
conjunct 1 — so "its eigenspace is the line `Λ^r(PE)`" holds with `PE = U`
and the inclusion `U.subtype` as the map of db: `second-quantisation`.
Conjunct 4 spells out "line" as finrank exactly `1` (not `≤ 1`: the
eigenspace is nonzero, so `τ` is a genuine eigenvalue and the range is not
collapsed to `⊥`). Lean thus concludes marginally *more* explicitly (the
dimension count) and, modulo the reality argument above, nothing less.

Edge cases: `r = 0` gives `U = ⊥`, `τ = tr(0) = 0`; `dΓ_0 h = 0` on the
one-dimensional `⋀[ℂ]^0 E`, whose `0`-eigenspace is everything, and
`(Λ^0 of ⊥.subtype).range` is likewise everything (both are the line `ℂ`),
so the claim is "the ground space is the line, ground energy `0`", which is
what the notes record for `r = 0`. `r = dim E`: `U = ⊤`, `P = 1`,
`τ = tr h` = sum of all eigenvalues; there is only the one `r`-subset, the
whole set, so the least (only) eigenvalue of `dΓ_r h` is that sum, with
eigenspace the one-dimensional top exterior power, and `Λ^r` of the identity
inclusion has full range. `n = 0` forces `r = 0` by `hr` and reduces to the
`r = 0` case on the zero space, where `⋀[ℂ]^0 E` is still the line — no
junk value (no `Fin 0` index is ever formed, since `hgap` is vacuous there
and `card_tail` handles `Fin 0`). For `r > dim E` both sides are silent:
the interface assumes `r ≤ dim E` and Lean has it as `hr` (without it,
`n − r = 0` would silently give `U = ⊤`, exactly the truncation trap, so it
is good that the hypothesis is present and used for the subtractions).

### Output `transfer`: `CftAnyons.Modes.extMap_ground_eq_ground`

Interface, quoted: type "(hN on E, hM on F, both as in filled_band with the
same r, spectral projections P_N, P_M) (S : E →ₗᵢ[ℂ] F) (hS : (ran P_N).map
S = ran P_M) : exteriorPower.map r S maps the ground space of dGamma r hN
onto that of dGamma r hM"; statement: "Let $h_N$ on $E$ and $h_M$ on $F$
satisfy the hypotheses of filled_band with the same $r$, with band
projections $P_N$, $P_M$. If $S\colon E\to F$ is an isometry with
$S(P_NE)=P_MF$, then $\Extm{r}{S}$ maps the ground space of
$\dG{r}{h_N}$ onto the ground space of $\dG{r}{h_M}$."

Lean, unfolded: for `hN : E →ₗ[ℂ] E`, `hM : F →ₗ[ℂ] F`, both `IsSymmetric`, a
common `r : ℕ` with `r ≤ finrank ℂ E` and `r ≤ finrank ℂ F`, the same two
`hgap` hypotheses as in `filled_band` (with `eigenvalues ⟨dim − r⟩ <
eigenvalues ⟨dim − r − 1⟩` whenever `0 < r < dim`, separately for `E` and
`F`), and `S : E →ₗᵢ[ℂ] F` (a linear isometry, db: `isometry`'s Lean form),
set `U, V` to the two band spans and `τN, τM` to the two traces exactly as
in `dGamma_ground_eq_wedge_band`. The conclusion is the implication

`U.map S.toLinearMap = V →
(eigenspace (dΓ_r hN) τN).map (exteriorPower.map r S.toLinearMap) =
eigenspace (dΓ_r hM) τM`.

Agreement: "both as in filled_band with the same r" is reproduced hypothesis
for hypothesis (symmetry, both `r ≤ finrank`s, both gaps, one shared `r` —
the "equal rank is essential" point of the notes), with the same readings
of ordering and subtraction as above, in each dimension separately. The
band-matching hypothesis stands in the conclusion as the antecedent of an
implication only because it needs the `let`s `U, V` to be stated; logically
it is the type field's `(ran P_N).map S = ran P_M`, since `U = ran P_N` and
`V = ran P_M` by the discussion under `filled_band`, and `U.map S` is
`S(U) = S(P_N E)`. The conclusion is an *equality* of submodules under
`Submodule.map`, i.e. the image of the source space under `Λ^r S` is the
target space: "maps onto", not merely "into" (`≤`). `S` enters as
`S.toLinearMap`, the linear map of the isometry, which is what
`exteriorPower.map` and `Submodule.map` take; the isometric property of `S`
is part of the bundled type on both sides. (For the record: the proof uses
only that `S` is linear with `U.map S = V` — the exterior power of the
restriction `U → V` is then surjective — so the conclusion would hold for
any linear `S` matching the bands; but the interface asks for an isometry
and Lean assumes exactly an isometry, so neither side is stronger than
asked.)

The one thing a reader must supply, and what makes these two eigenspaces
*the ground spaces of the interface*, is the companion output: the spaces
named in the conclusion are `eigenspace (dΓ_r hN) τN` and
`eigenspace (dΓ_r hM) τM` for the specific scalars
`τN = tr(hN P_N)`, `τM = tr(hM P_M)`, and it is
`dGamma_ground_eq_wedge_band` — applied to `hN` and to `hM` under the same
hypotheses repeated here, with `let`-identical `U, V, τN, τM` — whose second
conjunct says `τN.re`, `τM.re` are the least eigenvalues and whose third
identifies these eigenspaces as the band lines. So, read together with
`filled_band`, the conclusion says exactly: `Λ^r S` carries the ground
space (least-eigenvalue eigenspace) of `dΓ_r hN` onto that of `dΓ_r hM`.
Read alone, this theorem says the same thing for the two explicitly named
eigenspaces at the two traces, which is neither more nor less than the
interface once "ground space" is unfolded the way the module notes define
it ("'Ground space' is the eigenspace of the least eigenvalue of
$\dG{r}{h}$"). The proof's own first step is precisely this invocation
(`.2.2.1` of both instances), so there is no hidden second notion of ground
space.

Edge cases: `r = 0` gives `U = V = ⊥`, so the antecedent is automatic, both
ground spaces are the full line `⋀[ℂ]^0`, and `Λ^0 S` is an isomorphism of
lines, so the map equality holds. `r = dim E < dim F` is allowed and
non-vacuous: `U = ⊤`, the antecedent says the isometry's whole range is the
`r`-dimensional band `V` of `F`. `r = dim E = dim F` forces `S` onto and
both bands are `⊤`. If the two gaps fail, neither side asserts anything;
if `S` does not match the bands, the implication is vacuous on both
readings.

## Refactored

- `@[expose] public noncomputable section` in place of
  `public noncomputable section` (same change as in the fock-dgamma
  review, including `@[no_expose]` on `dGamma` itself).
- One double blank line removed.

No output theorem was renamed, restated or weakened.

## Left as is, with the reason

- The four-part conjunction with two leading `let`s in
  `dGamma_ground_eq_wedge_band` is the interface's own shape ("where P is
  …"): the `let`s are how the statement names `P`'s range and `tr(hP)`, and
  `extMap_ground_eq_ground` depends on referring to the identical `τN, τM`.
  Extracting the conjuncts is easy (`.2.2.1` style projections, as the
  proof of `transfer` itself does), so no wrapper lemmas were added.
- `∀ (hr₀ : 0 < r) (hr₁ : …)` instead of an implication: same content, and
  it puts exactly the facts the two `Fin` index proofs need into context.
  Changing the form would change the statement's term for no gain to a
  consumer.
- The private helpers (`sum_lt_sum_of_band`, `coord_apply_of_diagonal`,
  `card_tail`, `starProjection_span_basis`, the ~110-line `ground_of_basis`)
  are correctly `private`; the public surface is exactly the two outputs.
  `ground_of_basis` is long but is one coherent diagonalisation argument
  already factored out of the output theorem; splitting it further is
  possible but would churn a proof nobody else can use.
- `open … Module.End` brings `eigenspace` and `HasEigenvalue` into scope
  unqualified in the statements. That is pervasive Mathlib style for this
  namespace and the elaborated statements are unambiguous; left.
- No instances are declared in the file, so there are no diamonds; the
  inner product on `⋀[ℂ]^r E` is the project instance, and
  `HasOrthogonalProjection` for `U` comes from the finite-dimensional
  instances. The four `change` tactics unfold the statement's own `let`s
  (`τ`, `U`) or `Subtype` coercions of `eigenvectorBasis`; kernel-checked
  definitional unfoldings, left as is. No `erw`, no forbidden constructs
  (gate-checked).
