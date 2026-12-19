# Lean architecture

Toolchain and Mathlib are pinned at `v4.36.0`. All checkouts share one read-only Mathlib, linked by
`scripts/setup-worktree.sh`. Builds go through `scripts/lake.sh`, which caps CPU and memory for the whole
project and queues beyond four concurrent builds. `scripts/check.sh` is the gate: full build, forbidden
constructs, and the axioms of every module output.

Prefer narrow imports, also in scratch files. `import Mathlib` costs about 30 s and 4 GB.

## Layers

Imports go downward only. Within `Results/` they follow the argument DAG.

| Directory | Content |
|---|---|
| `CftAnyons/ForMathlib/` | General facts missing from Mathlib, in Mathlib namespaces and style |
| `CftAnyons/Defs/` | Every project definition, one concept per file, with its basic API |
| `CftAnyons/Results/<Strand>/` | One file per module of the DAG, named in its interface. A long module may add parts in `Results/<Strand>/<Module>/`, which only that module imports. An output is stated in the module's file or in a part that the file imports publicly |

A definition is stated in `db/definitions/` before it is written in Lean.

The text of a definition may characterise an object by rules that its Lean form satisfies only by a theorem.
If that proof needs a module, the rules go in their own file under `Results/<Strand>/`, named in the entry as
`rules = "CftAnyons.Results.Modes.RatioBankRules"`. It proves only that the Lean form agrees with the database
text. A module that imports it declares every module that file imports. `scripts/db.py check` enforces this.

## Decisions

1. **Operators.** A Hilbert space is `H` with `[NormedAddCommGroup H] [InnerProductSpace ℂ H]` and
   `[CompleteSpace H]` where needed. Bounded operators are `H →L[ℂ] H` with Mathlib's norm, star and
   order. The inner product is `⟪x, y⟫_ℂ`, linear in the second slot. Finite matrices act through
   `EuclideanSpace ℂ ι`. Do not open the scoped matrix norms.
2. **Unbounded operators.** Algebraic relations on a common invariant dense domain are stated for
   linear maps `D →ₗ[ℂ] D` on a `Submodule`. Self-adjointness and closures use `LinearPMap`. A theorem
   says which of the two it means.
3. **Scaling limits.** A sequence of finite systems is a family `H : ℕ → Type*` with instance arguments
   for every `n`, and comparison maps into one limit space as explicit data. Limits are `Filter.Tendsto`
   along `Filter.atTop` or along an arbitrary filter when the proof allows it.
4. **Rings and modes.** Sites of a ring of `N` sites are `ZMod N` with `[NeZero N]`. Where an order of the
   sites matters, as for wedges and minors, they are `Fin N`. A module that uses both passes between them by
   `ZMod.finEquiv` and says so in its statement, with the mode labels' sign. Twisted boundary
   conditions are quasi-periodic functions on `ℤ`, never a second copy of `ZMod N` with hidden signs.
5. **Antisymmetric Fock space.** Build it on Mathlib's exterior power and its inner product
   (`Mathlib/Analysis/InnerProductSpace/ExteriorPower.lean`). Coordinates by subsets are a theorem.
6. **Categories.** Use Mathlib's non-strict `MonoidalCategory` with `Preadditive`, `Linear ℂ`,
   `MonoidalPreadditive` and `MonoidalLinear`. The adjoint of morphisms is one data-carrying class, and
   positivity, semisimplicity and finiteness are separate `Prop` mixins over it. Strictness in an
   informal proof is replaced by `⊗≫` and the `monoidal` tactic. A result that uses only fusion
   multiplicities is stated for an abstract fusion ring, so that it needs no category.
7. **Several structures on one carrier** are explicit data or bundled structures, never competing
   instances and never type synonyms that inherit instances by accident. Each new instance on a type
   that already has some gets an `example : _ = _ := rfl` for every path to a shared parent.
8. **Von Neumann algebras** are Mathlib's `VonNeumannAlgebra H`. Nets of algebras are explicit monotone
   maps from a type of regions.
9. **Literature results** are named `Prop`s stated in `Defs/` or inline, taken as explicit hypotheses.
   They are never axioms and never instances.
10. **Module system.** A file has the copyright header with the line
    `Released under AGPL 3.0 license as described in the file LICENSE.`, then `module`, `public import`s, a module
    docstring and `@[expose] public section`, as in current Mathlib.

## Conventions

Mathlib naming and style. `autoImplicit` is off and Mathlib's standard linters are on. Every public
declaration has a docstring that cites its database id or module output, as in
`` `db: isometry` `` or `` `module: bank-functor.comp` ``. Files stay below about 400 lines. Constants
that other files use are named definitions together with the inequalities they satisfy.
