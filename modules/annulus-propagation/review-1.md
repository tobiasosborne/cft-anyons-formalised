# Review 1 of annulus-propagation

Reviewer: Claude Opus 5.5 (high). Prover: GPT-6.2 Sol (high).
Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **minor**, step ⟨1⟩1: complex `g` needs the complex calculus, hence the complex spectrum, but `mathlib-cfc-order` controls only the real spectrum. The comparison of the two calculi by polynomials also needs the complex spectrum to lie in `[0,1]`. Add that the complex spectrum of a self-adjoint `T` is real: for real `r` and `y ≠ 0`, `‖(T - r ∓ iy)v‖² = ‖(T - r)v‖² + y²‖v‖²`, so `T - r - iy` and its adjoint are bounded below and `T - r - iy` is invertible. Alternatively register `IsSelfAdjoint.mem_spectrum_eq_re` and `cfc_real_eq_complex` (`ContinuousFunctionalCalculus/Instances.lean:337`) as a truth and cite it. The second lemma is also what Lean needs to combine ⟨1⟩6 with complex `g`.
2. **minor**, step ⟨1⟩6: `u(T)` is called self-adjoint without a reason, and the cited truth does not say it. Add: `u(T) = exp(-tT/2)` is a norm-convergent real series in the self-adjoint `T`. In Lean this is `cfc_predicate`.
3. **minor**, interface: `A ^ k ∘L X` and `X ∘L Λ ^ k` in `power` do not parse as meant, since `∘L` binds more tightly than `^`. Write `(A ^ k) ∘L X - X ∘L (Λ ^ k)`, and likewise for `(D i) ^ k` and `Δ ^ k` in `heat` and `moments`.
4. **nit**, interface `windows`: one parenthesis too many in the first conjunct. It should read `‖(1 - (spectralSubspaceLE D E).starProjection) (X e)‖`.
5. **nit**, step ⟨1⟩11: "self-adjoint by … by …" should read "By `\dref{loewner-order}`, `D` is self-adjoint, so `\tref{mathlib-selfadjoint-eigenbasis}` applies".
6. **nit**, step ⟨1⟩7: `τ` is fixed in the first sentence and then ranges over `[a,b]`. Say "for `k ∈ ℕ` and every `τ > 0` let …".

## Checked

- **Statement against A3, items 3 to 5, at 213a115.** Functions on `[0,∞]` correspond to functions on `[0,1]` through `x = e^{-td}`. Finite dimension of `H_i` is needed only in `windows`. Boundedness of `X_i` is a hypothesis, where the source has it from `M_0 → G`. The filter may be trivial, and no step uses otherwise. The window bounds use `‖Re‖`, which is stronger than the source, and the lower window includes `E`. Dropping the angular factor is declared in the notes.
- **⟨1⟩2.** Re-derived the recursion, with `k = 0` and the zero space.
- **⟨1⟩3 to ⟨1⟩5.** Re-derived all ε-constants. The added Weierstrass citation is for real functions and is applied to the real and imaginary parts, so it fits.
- **⟨1⟩6, edited argument.** The spectrum is nonnegative by the order equivalence at 0. The exponential truth applied to the self-adjoint `-tT`, with the composition rule, identifies `exp(-tT)`. Then `u(T)u(T) ≥ 0` given finding 2, and a self-adjoint operator of norm at most 1 is at most `1`. Correct.
- **⟨1⟩7, ⟨1⟩8.** Re-derived the bound `(k+1)!/(a^{k+1}d)`, joint continuity at `x = 0` and compactness of the family. The values at `x = 0` agree with Lean's `log 0 = 0` and `0 ^ (τ/t) = 0`.
- **⟨1⟩9.** Re-derived `h_E`, its continuity at `E`, `0 ≤ h_E ≤ E^{k-m}` and the order of choices (`E` before the eventual set). `k = 0` is included.
- **⟨1⟩10 to ⟨1⟩12.** Re-derived both windows. Negative `E`, `e = 0` and the zero space are included, and the denominators are positive. The eigenbasis and Parseval truths are used within their hypotheses.
- **Suprema.** `⨆ g : 𝒦` and `⨆ τ : Set.Icc a b` are over subtypes. An empty index gives `0`, as the statement says. For nonempty index the family is bounded by `2‖X_i‖ sup‖g‖`, so no junk value of an unbounded real supremum occurs and the type agrees with the statement. `ext g` is continuous on `ℂ` and equals `g` on `[0,1]`, so `cfc (ext g)` is `g(A_i)` once finding 1 is in place. The pointwise claim is the case of a singleton `𝒦`.
- **Numerics.** `power` for `k ≤ 4` and both windows, thresholds at eigenvalues included, hold on 300 random complex instances. The scalar bounds of ⟨1⟩7 and ⟨1⟩9 hold on a grid.
- **Lean types.** All five outputs elaborate after findings 3 and 4, with `NormedSpace.exp (-t • D i)` for the exponentials and a local copy of `spectralSubspaceLE` from the database.
