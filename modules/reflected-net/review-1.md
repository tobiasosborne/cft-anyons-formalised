# Review 1 of reflected-net
Reviewer: Claude Opus 5.6 (fresh context). Prover: Claude Opus 5.6 (high). 2026-12-23.
Verdict: ACCEPT
## Findings
1. **nit**, `module.toml`, inputs: `unitary` is cited in the prose but not in `lamport.tex`. Cite it in ⟨1⟩6 ⟨2⟩1 or ⟨1⟩9, or remove the input.

No blocker, no major, no minor.
## Checked
There is no upstream row (goal G9), so the statement was judged on its own and against the database.

**Statement.** True as stated.
- The Lean type in `ReflectedNet.lean` of the worktree product-cylinder is that of the interface and says the same as the text.
  `circleReflection` is x ↦ −x, ∞ ↦ ∞, and `CircleNet.reflect` is I ↦ A(rI) with the same vacuum, as in the database.
- I went through all seven fields of `IsCompletelyRationalVacuumNet` in Lean. ⟨1⟩5 to ⟨1⟩11 cover each of them. No field fixes a sign of the
  rotations: `NetDynamics` asks only that they commute with X, and `IsRotationCovariant` puts no condition on the generator. A positivity
  condition would make the statement false. The remark and the notes of the interface say this correctly.
- The trivial net on ℂ is its own reflected net with R = 1, consistent with the statement. H = 0 is excluded by the norm of the vacuum.

**Signs.** Re-derived, and checked numerically with a random sample of points and a lift f that is not odd.
- C(rp) = C(p)⁻¹ at finite points and at ∞, so r τ(t) = τ(−t).
- r Rot(θ) = Rot(−θ) r, both from C and from the matrix with rows (cos θ/2, sin θ/2), (−sin θ/2, cos θ/2).
- ⟨1⟩6 ⟨2⟩4: R(−x)A(rI)R(−x)* = A(Rot(−2πx) rI) = A(r Rot(2πx) I). So R′(x) = R(−x) moves the reflected net by +2πx, the direction that
  `circle-net-rotations` asks for. With R(x) in place of R(−x) the clause would fail for a general net.
- The lift of r g r is −f(−t). It is increasing, −f(−(t+1)) = −f(−t) + 1, and its inverse is −f⁻¹(−s). So r g r lies in the
  orientation-preserving group although r does not.

**Implementers, ⟨1⟩9.**
- g ↦ r g r is multiplicative and keeps the order, so D3 for V has the phase of U at (ĝ, ĥ).
- D1 uses ĝ(rI) = r(gI). D2 uses that the moved points of ĝ are the image under r of those of g, and that r commutes with closure.
- Continuity: F̂(s,t) = −F(s,−t) is smooth at (s,t) because F is smooth at (s,−t), which is again in S × ℝ. The parameter s and the set S
  stay as they are. So the hypothesis of the definition holds for any n and any S, also when S is not open.

**Arcs and algebras.**
- r fixes ∞, so bounded arcs go to bounded arcs. This is needed in ⟨1⟩11, where only bounded arcs enter.
- ⟨1⟩7: rI′ = (rI)′, from the interior of the complement.
- ⟨1⟩8: the point p may be ∞, and then rp = ∞. Nothing changes.
- ⟨1⟩11: both inclusions of the dual algebras are proved, and r is an involution on the bounded arcs that miss the two given ones. The two
  algebras are equal, not only isomorphic, so finite index passes without a further argument.
- ⟨1⟩10: the same type I factor serves, because the algebras are the same operators.

**Bookkeeping.** Every cited definition is declared. `db.py check` reports only that the generated files are stale, which is why `\CircRefl`
and `\ReflNet` are not yet in `tex/macros.tex`. The prose has the same argument as the Lamport proof. No Lean was built.
