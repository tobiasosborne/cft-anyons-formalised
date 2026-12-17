import Lake

open Lake DSL

/-- Options for every file of the project: Mathlib's own settings and its standard linter set
(`weak.` so that files not importing Mathlib's linters still build). -/
abbrev projectLeanOptions : Array LeanOption := #[
  ⟨`pp.unicode.fun, true⟩,
  ⟨`autoImplicit, false⟩,
  ⟨`relaxedAutoImplicit, false⟩,
  ⟨`maxSynthPendingDepth, .ofNat 3⟩,
  ⟨`weak.linter.mathlibStandardSet, true⟩,
  ⟨`weak.linter.style.header.license, "Released under AGPL 3.0 license as described in the file LICENSE."⟩,
  ⟨`weak.linter.unreachableTactic, false⟩,
  ⟨`weak.linter.unnecessarySeqFocus, false⟩
]

require "leanprover-community" / "mathlib" @ git "v4.36.0"

package cftAnyons where
  leanOptions := projectLeanOptions

@[default_target]
lean_lib CftAnyons where
