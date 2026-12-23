# Review 1 of majorana-multiplet

Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6. 2026-12-23. Read at commit 3f2d5292.

Verdict: ACCEPT

## Findings

1. **minor**, ⟨1⟩6, ⟨1⟩7 and the line before them: the local symbol B(a,b) is the database notion `turn-arc`, written `\TurnArc{a}{b}`,
   so the proof states a defined object a second time. Repair: write `\TurnArc{a}{b}` \dref{turn-arc} for B(a,b), declare the
   definition `turn-arc` in `module.toml`, and justify ⟨1⟩6 by that definition, which contains both claims (proper arc, closure).
   ⟨1⟩7 may stay as it is; it is also `arc-lifts.exists_turn_arc`, if the orchestrator prefers an input to a proof. The Lean
   file `MajoranaMultiplet/CommonArc.lean` on this branch already works with `ProperArc.ofTurnIoo`.
2. **nit**, remark: the finiteness of ι is needed for the argument of ⟨1⟩9 and ⟨1⟩11, not for property (iv) itself. For infinite ι
   one can first cut x off to finitely many components. It is needed for the sum in ⟨1⟩17, since D₁ ≠ 0. Say "the argument needs" for
   the first two.

No blocker and no major.

## Checked

**Statement.** Judged before the audit `audits/2026-12-23-multiplet-definitions.md` was opened.
- `one`: the five fields of `IsFermionicLocalisation` agree with the five verified theorems of `majorana-one-particle`, including
  the implicit arguments and the order of the hypotheses. I compared them with the Lean sources.
- All four output types, copied from `module.toml`, elaborate in Lean with `sorry` as proof. The structure was copied from its
  source file, because its olean is not built here. No proof was checked in Lean.
- There is no upstream row to compare with. This is ruling 1 of `briefs/goals-2026-12-23.md`.
- ι = ∅: h = 0 and every V(S) = 0. Then rperp(0) = 0, 0 is standard in 0, inner continuity holds with y = 0, the basis is indexed by
  the empty set, and R : 0 → 0 ⊕ 0 is onto. All four outputs hold. For one index the statements reduce to the single fermion.

**Points named in the task.**
- Measurability: duality and additivity ask it of S only, in the definition, in the inputs and in ⟨2⟩2 of ⟨1⟩10. T is arbitrary.
  The set of turns is the same for V and for V^ι, so nothing new has to be measurable.
- Closed sum: ⟨1⟩5 takes complements in the order (K∨L)^ι → (K∨L)^⊥ by component → K^⊥ ∩ L^⊥ → back. ⟨1⟩3 is applied to the closed
  spaces K∨L, K and L only, and the double complement to two closed spaces. Correct, and no closedness of K+L is used.
- Standard subspaces: ⟨1⟩3 needs only vectors with one nonzero component. Separating is (K ∩ iK)^ι = 0, cyclic is ⟨1⟩5 with L = iK, which is closed.
- Common arc: the cut c is an interior point of the complement of I, so I is the image of (a,b) with c < a < b < c+1. This covers arcs through
  infinity, which is the turn 1/2. The ends are strictly inside because a neighbourhood of the cut point misses I. For δ ≤ (b−a)/3 the
  interval (a+δ, b−δ) is not empty, and its closed version lies in (a,b). The K_δ are nested, so a finite subcover has a largest member. For ι = ∅
  the compact set is empty and δ = (b−a)/3 is taken.
- ⟨1⟩11: |ι| η² = ε² |ι|/(|ι|+1)² < ε², also for |ι| = 0.
- `split`: `split-rotation.exists` is applied to the same pair J ⋐ I and once to the standard basis of ℓ²(ℕ), whose index type ℕ is in `Type`.
  The component i of Dx is D₁x_i, because i acts in every component of h and of h ⊕ h. So the sum over ℕ × ι of nonnegative terms is |ι| Σ_n ‖D₁δ_n‖².
  `hilbert-schmidt-absorption.basis` needs a bounded real-linear map into a complete space. R is an isometry and h ⊕ h is complete. The equality is in
  [0,∞], so finiteness passes to every Hilbert basis, and there `Summable` is the same as a finite sum in [0,∞].
- D₁ ≠ 0, so ι must be finite in `split`: otherwise R₁ is complex linear, equals (x,0) on the dense space V(I') + iV(I'), and is not onto.

**Other steps.** ⟨1⟩1 to ⟨1⟩18 re-derived. The dependencies have no cycle, and every module input is used and verified.
