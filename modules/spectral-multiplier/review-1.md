# Review 1 of spectral-multiplier
Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high). Date: 2026-12-21.
Verdict: ACCEPT

## Findings

1. **minor**, step ⟨2⟩1 under ⟨1⟩1 (and the definition entry's last sentence): the junk value
   `cfc f a = 0` for an operator that fails the predicate is cited as Mathlib's
   `cfc_apply_of_not_predicate`. No input truth records it. `mathlib-cfc-star-nonneg` records only the
   junk value for a function that is not continuous on the spectrum, and `mathlib-cfc-calculus` records
   neither. Repair: the orchestrator adds `cfc_apply_of_not_predicate` (Unital.lean, with its locator) to
   `mathlib-cfc-calculus` or to a new blessed truth, and the module declares it as an input. The step
   itself is right.

2. **nit**, `commuting` and step ⟨1⟩16: the primes are the other way round from
   `puncture-off-diagonal`. There `P` acts on the source `E` and `P'` on the target `F`, and the off-block
   part is `Y − Σ P'_τ Y P_τ`. Here `P` acts on the target `K` and `P'` on the source `K'`. Step ⟨1⟩16
   applies the identity correctly (`Q_τ` on `K` plays the part of the definition's `P'_τ`), but a remark in
   the statement would save the Lean prover a moment's confusion. The off-block consequence is prose
   only, not part of the Lean type.

3. **nit**, prose.tex, end of the eigenvector paragraph: "and $a=0$ with $\xi\ne0$ is included by the
   same polynomial argument" says nothing and can go.

4. **nit**, `homotopy`: the hypothesis `w g(w) = 1 − η(w)` leaves `g(0)` free, while the source's `g` is
   the smooth extension with `g(0) = 0`. The statement is therefore slightly more general than the
   source's `s`, and true for every choice of `g(0)` (it only sees `w g(w)`, and forces `η(0) = 1`). Worth
   one clause in the notes so nobody later reads `s = M_g` as fixing `g(0)`.

## Checked

**Definition against the source.** PR114 (1): `g(w) = ∫ ĝ(t) e^{itw} dt`,
`s(X) = ∫ ĝ(t) e^{itD} X e^{−itD'} dt`. For `Dξ = λξ`, `D'ξ' = λ'ξ'`, with the inner product conjugate
linear in the first slot, `⟨ξ, e^{itD} X e^{−itD'} ξ'⟩ = e^{it(λ−λ')} ⟨ξ, Xξ'⟩`, so
`⟨ξ, s(X) ξ'⟩ = g(λ−λ') ⟨ξ, Xξ'⟩`. This is `M_g`, and likewise `R = M_η`. Numerically, for
`φ(w) = e^{−w²/2}` and `φ̂(t) = e^{−t²/2}/√(2π)`, a quadrature of the source integral agrees with the
finite sum `M_φ(X)` to 2e-13 on random self-adjoint matrices with repeated levels. Roles: `d X = DX − XD'`
with `D` on the target `K`, `D'` on the source `K'`, `X : K' → K`, `E = dV` for `V : K' → K`, as in PR114 §2.

**Lean draft of the definition.** `∑ᶠ (a : ℝ) (b : ℝ), …` is the outer finsum over `a` of the inner
finsum over `b`. For each `a` the inner support lies in `spectrum ℝ D'` (the indicator of `b` vanishes on
the spectrum when `b` is outside it, so `cfc_congr` and `cfc_zero` give `P'_b = 0`); for `a` outside
`spectrum ℝ D` every inner term vanishes. Both spectra are finite, so the nested finsum is the finite
double sum over `A × B`, and no finsum falls back to its infinite-support value 0. The indicator is
continuous on a finite spectrum, so every `cfc` used is the genuine value. `cfc` with `f : ℝ → ℝ` on
`K →L[ℂ] K` is the real calculus with predicate `IsSelfAdjoint`; the local `CompleteSpace` instance
supplies the C*-algebra.

**The junk case, output by output.** If `D` or `D'` is not self-adjoint, every `P_a` or every `P'_b` is 0,
so `M_φ = 0` for the pair `(D, D')` and also for `(D', D)` (the same zero factor occurs). Then:
`linear` 0 = c·0 + 0; `linear_function` 0 = c·0 + 0; `product` 0 = 0; `commutator` D∘0 − 0∘D' = 0 = M;
`intertwiner` 0 = 0; `adjoint` 0† = 0 = M for `(D', D)`; `weights` 0 = f(D)∘0∘f'(D') (true also when
only one of `D, D'` is self-adjoint and `cfc f D ≠ 0`); `commuting` 0 = P∘0∘P'. All eight are true as
typed.

**No unused hypothesis.** `eigenvector`, `one`, `homotopy` need `hD`, `hD'`: with `D` not self-adjoint
the left side is 0 while `φ(a−b)⟪ξ, Xξ'⟫`, `X`, `X − R(X) = X` are not. `hξ`, `hξ'` are needed for
`eigenvector`, `hg` for `homotopy`. `hP`, `hP'` are needed for `commuting`: with `D = diag(0,1)`,
`P` the swap and `φ = χ_{0}`, `M_φ(PX) ≠ P M_φ(X)`.

**`adjoint`.** `(φ(a−b) P_a X P'_b)† = conj φ(a−b) P'_b X† P_a`, and the multiplier of `(D', D)` puts
`ψ(b−a)` on `P'_b X† P_a`, so `ψ(w) = conj φ(−w)`. For the source's real odd `g` this gives `−g`, which
is the source's `s'(Y)^* = −s'(Y^*)`.

**`homotopy`.** `commutator` and `intertwiner` turn both sides into `M_{w g(w)}(X) = M_{1−η}(X)`, and
`linear_function` with `c = −1` and `one` give `X − R(X)`. No level difference is divided by; at a common
level `a = b` the coefficient is `0 · g(0) = 0 = 1 − η(0)`, consistent with the hypothesis at `w = 0`.

**Steps that need an idea.** ⟨1⟩2–⟨1⟩3 (finiteness and support): correct as above. ⟨1⟩4: the Lagrange
polynomial `∏_{v∈S∖{u}} (x−v)/(u−v)` agrees with `χ_u` on `S`; `cfc_congr` and `cfc_polynomial` give
`Q_u = p(T)`. ⟨1⟩5: an eigenvector with `ξ ≠ 0` has its level in `S`, so `p(a) = χ_u(a)`; correct also
when `u ∉ S` (`p = 0` and `a ≠ u`). ⟨1⟩6: an operator commuting with `T` commutes with `p(T)`, for an
arbitrary (not necessarily self-adjoint) `U`. ⟨1⟩7, ⟨1⟩11–⟨1⟩15: re-derived termwise; the projection
relations `Q_uQ_v = χ_v(u)Q_u`, `f(T)Q_u = Q_uf(T) = f(u)Q_u` and `Σ Q_u = 1` are what each step cites.

**Numerics** (`scratch/spectral-multiplier/check.py`). 200 random pairs of self-adjoint matrices of sizes
1–5 with levels drawn from {−1, 0, ½, 1, 2} (many repeats), complex `φ, ψ`, a discontinuous real weight
`f`, non-normal `P, P'` commuting with `D, D'`, `η = e^{−w²}` with `g(0) = 0` and with `g(0) = 7`:
all of `linear`, `linear_function`, `one`, `product`, `commutator`, `intertwiner`, `adjoint`, `weights`,
`commuting`, both halves of `homotopy` and `eigenvector` hold with maximal residual 5.3e-14.
