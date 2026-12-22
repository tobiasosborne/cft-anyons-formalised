# Review 1 of moving-vacuum-data-exists

Reviewer: Claude Opus 5.6. Prover: Claude Opus 5.6 (high). 2026-12-22.
Verdict: ACCEPT

## Findings

1. **nit**, `notes` in `module.toml`: "each is a field of the structure of hypotheses of the star ... or, for separability of H, a consequence of its heat" is not right for inner continuity. The table in
   `modules/uniform-inverse/proposal.md` §2 has no such field; it lists inner continuity as a consequence, by `circle-net-consequences.inner`. Say "for separability and inner continuity, a consequence".
2. **nit**, the final remark calls `circle-net-consequences` and `tensor-commutation` drafts. Both are `accepted` now.

## Checked

There is no source row. I compared with `cyclic-vector-code-exists/proposal.md` §3.2, §3.5 (R4, R5, R8, R9) and `definitions.md` (d), and read the five inputs in Lean.

- **Hypotheses against the inputs.** Every hypothesis has the same Lean form in the module and in the input that uses it.

  | Input, Lean | Needs |
  |---|---|
  | `exists_twoCopyTransition` | `IsHaagDual`, `HasSpatialSplit`, `HasTomitaAt` at `.ofTurnIoo (-(1/128)) (1/128)`, `LocalImplementers A circleDiffeoGroup U` |
  | `exists_twoCopyTransition_family` | `SeparableSpace H`, the same `U` and its `LocalImplementers`, `IsProjectivelyContinuous U`, `IsRotationCovariant R`, `W₀` at centre `0` and radius `1/128` |
  | `exists_absorb_family` | `HasSpatialSplit`, `IsRotationCovariant R` |
  | `exists_isPasted` | `IsStronglyAdditive`, `LocalImplementers`, `2 ≤ n`, circle cuts, transitions |
  | `IsPasted.exists_vacuum_isometry` | `IsStronglyAdditive`, `IsInnerContinuous`, `HasLocalRigidity`, `HasSpatialArcRepresentations`, `3 ≤ n`, circle cuts, transitions, `IsPasted` |

  None is missing and none is unused. One `U` serves all three inputs that need implementers, and one `R` serves both families. The middle arc of the Tomita hypothesis is the same term. No input asks for
  irreducibility. All module inputs are `verified`.
- **Fields of `MovingVacuumData`.** All are supplied. `rotation`: hypothesis. `m = 18`, `neZero`, `even`; `ξ i = i/18`, `ξ_zero`; `r = 1/128`. `isCircleCuts`: `0 < 1/128 < 1/8`, and the gap condition is
  `1/64 < 1/18`. `q = 18`, `q_pos`. `le_gap` holds with equality, `1/18 ≤ 1/18`. `gap_lt`: `1/18 < 1/16`. All 18 gaps are `1/18`, the last one through `nextCut ξ 17 = ξ 0 + 1 = 1`. `r_le`: `1/128 ≤ 1/32`.
  `jitter_add_radius_le`: `1/1152 + 4/1152 = 5/1152 ≤ 9/1152 = 1/128`. The numbers were recomputed exactly in `scratch/review-vacuum-data/check_data.py`. `V`, `isTransition_V`: ⟨1⟩7, at the reference
  centre and the radius `1/128`, the closed end of the range `Ioc 0 (1/128)`. `J`, `isVacuumIntertwiner_J`: ⟨1⟩8; `S.adjoint ∘L S = 1` gives the linear isometry, and the second clause of `vacuum_three` is
  `IsVacuumIntertwiner` word for word. `W`, `isTransition_W`, `covariant_W`: ⟨1⟩5. `S`, `absorb`, `covariant_S`: ⟨1⟩6.
- **Radii of the stages.** `ρ_k = 1/(288·2^k) ≤ 1/288 < 1/128`, so every `ρ_k` lies in the range of the family. This gives the positivity and `< 1/8` that `isTransition_W` takes as arguments.
- **From the reals to the circle.** Covariance at `u = 1`, with `R 1 = 1` (a field of `IsRotationCovariant`) and `1 ⊗ 1 = 1`, gives `T_{x+1} = T_x` exactly, with no phase. So the function descends to
  `UnitAddCircle`. The covariance on the circle for real `u` follows from `[t] + [u] = [t+u]`. The Lean fields `isTransition_W` and `absorb` quantify over all real `x` at the class of `x`; the proof gives
  this for every lift `t`, since `W_{k,[t]} = W_{t,ρ_k}` and `S_{[t]} = B_t`. No continuity or measurability in `x` is needed for the data.
- **Database entry against Lean.** `moving-vacuum-data` and the structure agree clause by clause. In `isTransition_W` the hypotheses `0 < ρ_k < 1/8` are arguments, but they follow from
  `ε₀ + ρ₀ ≤ r_i ≤ 1/32`, so the field is never vacuous.
- **Typed form of the output.** It says what the statement says. It records `m = q = 18`; the cuts and radii of the construction are not exported, and the statement does not claim them.
- **Not vacuous.** The trivial net satisfies all hypotheses. No other net in the library is known to, as the interface says.
