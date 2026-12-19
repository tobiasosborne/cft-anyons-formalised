# Review 1 of heat-functions
Reviewer: Claude Opus 5.5 (high). Prover: Claude Opus 5.5 (high). Date 2026-12-19.
Verdict: ACCEPT
## Findings
1. **nit**, interface, output `functions` (steps ⟨1⟩2, ⟨1⟩13): `ext g` in the type is not defined. By ⟨1⟩2(a) every extension of `g` gives the same operator, so the statement is not ambiguous, but the Lean type needs one. Use the form the library already has in `ForMathlib/FunctionalCalculusIntertwining.lean`, `fun z : ℂ ↦ Set.IccExtend zero_le_one g z.re`. The right side of the typed output `strip-generator-calculus.basic` is `cfc (fun z ↦ z * exp (-(t * Real.log ‖z‖) * I)) X`. It agrees with `g_t` on `[0,1]`, also at `0`, so ⟨1⟩2(a), in Lean `cfc_congr`, identifies the two in ⟨1⟩13 ⟨2⟩1.
2. **nit**, interface, output `unitary` (step ⟨1⟩14): the TeX statement of the interface says `T > 0`, the type and `lamport.tex` say any real `T`. The proof covers any real `T`, and ⟨1⟩15 uses `T = 0`. Write `T ∈ ℝ` in the interface, with the supremum as the case `T > 0`.
3. **nit**, interface, input `trace_norm` (step ⟨1⟩5 ⟨2⟩3): the short type names the norm bound and the triangle inequality, but the step also uses `‖cT‖_tr = |c| ‖T‖_tr` at `c = -1`. The cited output contains it. Only the short type is incomplete.
4. **nit**, step ⟨1⟩15: `identity` does not need the unitaries. `(1 − j_i j_i†) Y_i = 0` gives `(1 − j_i j_i†) J X η = (1 − j_i j_i†)(Y − Y_i) J η`, of norm at most `‖Y_i − Y‖ ‖η‖`, and ⟨1⟩11 finishes. The proof as written is correct. This one is shorter in Lean and does not use `strip-generator-calculus.basic`.
5. **nit**, step ⟨1⟩1 and the proposed optional inputs `mathlib-cfc-order`, `mathlib-selfadjoint-spectrum`: do not add them. The proof by hand is complete, and the Lean prover should use Mathlib: `spectrum_nonneg_of_nonneg`, `CFC.le_one_iff`, `IsSelfAdjoint.mem_spectrum_eq_re`. The combination is already proved in this repository as the private lemma `spectrum_re_mem_unitInterval` of `FunctionalCalculusIntertwining.lean`.
6. **nit**, steps ⟨1⟩7 to ⟨1⟩9, for the Lean prover: most of this is in the library. The public lemma `ContinuousLinearMap.tendsto_cfc_comp_sub` (same file, any filter, any compact set of functions), with `A i = Y_i`, `Λ = Y` and the intertwiner `1` on `G`, gives `g(Y_i) → g(Y)` uniformly on the compact set. It needs `0 ≤ Y_i ≤ 1` and `0 ≤ Y ≤ 1`, which follow from `V S V† ≤ V V† ≤ 1`. What remains is `g(V S V†) = V g(S) V†` for `g(0) = 0`: either by polynomials as in ⟨1⟩7 and ⟨1⟩8, or by `NonUnitalStarAlgHom.map_cfcₙ` for `S ↦ V S V†` together with `cfcₙ_eq_cfc`. I checked hypotheses and signatures by reading, not by compiling.
7. **nit**, facts used without a declared source. All are in Mathlib or in `ForMathlib`, and no new truth is needed:
   - ⟨1⟩11, dense range: `IsSelfAdjoint.denseRange_of_injective` in `ForMathlib/ContinuousLinearMapBounds.lean`.
   - ⟨1⟩9 ⟨2⟩1, finite net: `IsCompact.finite_cover_balls`.
   - ⟨1⟩10 ⟨2⟩2: `Real.log_le_sub_one_of_pos`; ⟨2⟩3: `Real.norm_exp_I_mul_ofReal_sub_one_le`.
   - ⟨1⟩10, compactness of the image: `isCompact_Icc.image`. Continuity of the symbol is `continuous_stripUnitary_symbol` in `Defs/StripUnitary.lean`.

No blocker, no major and no minor.

## Checked
**Statements, before the proof.**
- The filter. Every output says that for each `ε` a set belongs to `l`. No sequence along `l`, no countable basis and no nontriviality is used. The only sequence in the proof is in ⟨1⟩1, on a fixed Hilbert space. For `l = ⊥` all four outputs are trivially true, as typed.
- `consequences`. `.toReal` is not a junk value, since `‖X‖_tr < ∞` is a field of the heat limit. `.re` loses nothing, since `Tr X_i` is a nonnegative real by `trace-in-bases.finite`. `‖Y_i − Y‖_tr` may be `∞` for some `i`, but not eventually, and the proof subtracts only then. The cases `K_i = 0` and `𝓗 = 0` are fine.
- `functions`. Complex `g` is fine, as `X_i` and `X` are normal with spectrum in `[0,1]`. The type has the uniform order "eventually, for all `g`", which is what the proof gives. The empty set is fine. `g(0) = 0` is needed: the example of the remark is a heat limit, and for `g = 1` the difference has norm `1`. Compactness is what the net uses. For the bounded, non-compact family `g_t`, `t ∈ ℝ`, uniformity fails, as it should: perturb one eigenvalue of `X` slightly and let `t` grow.
- `unitary`. The sign is that of the source: `X = e^{-βH}` gives `U_t = e^{iβtH}`. For `T < 0` the claim is empty.
- `identity`. `j_i j_i†` need not be close to `J J†`. The extra directions of `K_i` may be of any number, may lie anywhere in `G` and may change with `i`, as long as `X_i` is small on them. In the numerics below `‖j_i j_i† − J J†‖ = 1` throughout. The claim is only about vectors `Jξ`, and there it follows from finding 4: `J X η = Y J η` is close to `Y_i J η`, which is in the range of `j_i`. For vectors outside `ran J` it fails, and the module does not claim it.

**Against the source**, `thermal-probes.md` §§1 to 3 and `physical-time.md` §1 at 7ca309f, which agree with the present files.
- Hypothesis (1) is the trace-norm field. `physical-time.md` (2) for the actual evolutions `j e^{itH} j†` is `unitary`, locally uniformly in `t`, with `β` absorbed. The note's family `y^{1 − it/τ}` is `g_t`.
- Nothing that the later steps of L60 use is missing or weaker. Norm convergence of band projections and the constant rank (§2) follow from `functions` and are the module `heat-bands`. The multiplier `F(−β^{-1} log y − E)` of §3 is one fixed function with value `0` at `0`, covered by `functions`. The heat inside a trace uses the trace-norm field itself.
- Convergence on moving vectors and uniformity on compact sets of vectors are not stated. They follow from `unitary` and norm bounds. `output-words` has to do this step, as the note does.
- The represented evolutions `σ(e^{itH})` of both notes are not covered. The upstream review of L60 rests on the actual evolutions only, so this is the right scope. A later module for L57 must not cite `unitary` for them.

**Steps, all re-derived.**
- ⟨1⟩1: `|⟪x,(Q − z)x⟫| = |s − z| ‖x‖²` with `s ∈ [0,1]`, the same for `z̄`, then closed range and zero orthogonal complement. Right also for `H = 0`.
- ⟨1⟩2: needs only congruence, additivity, the norm bound and the polynomial rule of `mathlib-cfc-calculus`. The order of the two sides of (b) is right, and subtraction needs no extra rule.
- ⟨1⟩3, ⟨1⟩7: the power formula is used for `k ≥ 1` only. The polynomials have no constant term, so `V V†` never appears.
- ⟨1⟩5: the traces are finite by `trace-in-bases.finite`, `‖Y‖_tr = ‖X‖_tr` by the isometry output, and `‖Y_i − Y‖_tr < ε` by the assumption of ⟨2⟩4. Only then are the two inequalities read in `ℝ`.
- ⟨1⟩8: `δ/4 + δ/4`, then `|q(0)| < δ/2` from `g(0) = 0`, total `< δ` pointwise and `≤ δ` in norm.
- ⟨1⟩9: `ε/8 + ε/8`, doubled by ⟨1⟩6, plus a strict `ε/2`. The index `i` is chosen before `g`.
- ⟨1⟩10: `x |log x| ≤ 1 − x ≤ 1`, so the modulus `|t − s|` is right. The sharp constant is `1/e`, and 2000 random pairs give at most `0.3679`.
- ⟨1⟩12, ⟨1⟩13: `j_i† Y_i = X_i j_i†` and `Y J = J X` give the first identity. In the second one the terms `j_i g_t(X_i) j_i† J η` cancel and leave `j_i U_{X_i} j_i† J X η − J g_t(X) η`. The existence and the equation of `U` are used as typed in `basic`, with `X_i` and `X` injective and between `0` and `1`.
- ⟨1⟩14: `η` and `c` are fixed before `i`. The bounds are `2 · ε/8` and `2 · ε/(4c) · ‖η‖ ≤ ε/2`.
- ⟨1⟩15: `U_0 = U_0²` and `U_0` invertible give `U_0 = 1`.

**Inputs.** All eight are used: `heat-limit`, `strip-unitary` (⟨1⟩13), `cfc` (⟨1⟩2), `weierstrass` (⟨1⟩8), `basic` (⟨1⟩13 to ⟨1⟩15), `trace_norm` (⟨1⟩4, ⟨1⟩5), `trace_isometry` and `trace_finite` (⟨1⟩5). Each is used only as its interface states it. No compactness of `X`, spectral theorem or separability enters.

**Numerics** (`scratch/heat-functions/review/check.py`): `G = ℂ^14`, `𝓗 = ℂ^6`, isometries in general position with 1 to 7 extra directions redrawn at each step. As `‖Y_i − Y‖` falls from `1e-1` to `1e-6`, `sup D_i(g_t)` and the error of `unitary` over `|t| ≤ 3` and the error of `identity` fall with it, `D_i(√)` falls like the square root, and `D_i(1)` stays `1`. The bounds of ⟨1⟩5, ⟨1⟩12 and ⟨1⟩13 are never violated. This tests finite dimension only.
