# The linear part of a real projection, the modular unitary and the upper extension (G14)

Reader: Claude Opus 5.6 (high), independent reader, 2026-12-23, without the author's context.
Read: `db/definitions/haag-duality.toml` and its notation, `ModularUnitary.lean`, `UpperExtension.lean`, `StripUnitary.lean` on `t3/haag-duality` (bd172435), and the interfaces of the four modules.

## Verdict: ACCEPT

**No blocker, no major, no minor.** Four nits, all in notes. The three Lean definitions say what the words say, and `modularUnitary K t` is Δ_K^{it} with the usual sign.
The outputs of the four modules are true as stated, by the arguments below. None is proved in Lean yet: every one is `sorry` on the branch.

## Answers

**1. Lean against words.** They agree.
- The real structure is Mathlib's scoped instance of `ClosedSubmodule`. Its scalars are the restriction of the complex ones and its inner product is Re⟨x,y⟩, both by `rfl`. The slot convention does not matter for the real part.
- `realProjLinearPart` is ℂ-linear by construction and is defined for every closed real K (K = H gives 1, checked in Lean). There is no junk value.
- `modularUnitary` takes a `StandardSubspace`. X and 1 − X are then injective and lie between 0 and 1, so neither `stripUnitary` is in its unspecified case.
- In `HasUpperExtension` the closure of {Im z > 0} is {Im z ≥ 0}, so `DiffContOnCl` is the continuity and holomorphy of the text. `H` need not be complete there, which is harmless.

**2. The sign.** `stripUnitary X t` solves U X = X e^{−it log X}, so it is X^{−it}, and D(t) = Y^{it} X^{−it}. Let P, Q be the real projections onto K and iK, and x ∈ H.
- Xx = ½(Px + Qx) with Px ∈ K and Qx ∈ iK. So S(Xx) = ½(Px − Qx) = ½((1−Q)x − (1−P)x).
- (1−Q)x ∈ (iK)^⊥ = K′ and (1−P)x ∈ K^⊥ = iK′, and S* is the operator S of K′ (Longo (2.1.5)). So S*S(Xx) = ½((1−Q)x + (1−P)x) = Yx.
- Hence Δ extends Y X^{−1}. Both are self-adjoint, so Δ = Y X^{−1} and D(t) = Δ^{it}. This holds in every dimension.

The numerical test agrees: 239 standard subspaces of ℂⁿ, n = 1 to 4, Δ computed from S alone. The error of D(t) − Δ^{it} is at most 2e−11, and Δ^{−it} is clearly different.
Longo, Theorem 2.2.1 (pp. 30–31, read in the PDF) has Δ^{it}U(s)Δ^{−it} = U(e^{∓2πt}s) for ±P > 0, the sign used here. The proof there needs only P ≥ 0.

**3. The upper extension.** It is the right notion.
- For P ≥ 0, S(z) = e^{izP} works for Im z ≥ 0. A scalar version is checked in Lean.
- For e^{−iaP} with P ≥ 0, P ≠ 0 it fails. Take ξ ≠ 0 in a spectral subspace of P for [c, C], c > 0. Then ⟨ξ, S(z)ξ⟩ and ⟨ξ, e^{−izP}ξ⟩ agree on ℝ, so by reflection they agree for Im z ≥ 0. At z = iy the second is at least e^{cy}‖ξ‖² > ‖ξ‖². The same argument shows that S is unique for Im z ≥ 0.
- It is not vacuous: it forces ‖T(a)‖ ≤ 1 and strong continuity. It admits families that are no groups, such as a constant contraction or T = 0. The Borchers statement stays true for them (6).

**4. Rieffel and Van Daele.** The remark is correct, read in the PDF. Definition 2.1 starts at the foot of p. 188 and gives R = P + Q at the top of p. 189, for closed subspaces of a real Hilbert space. For K and iK the projection Q is −iPi, so R = 2X (numerically 3e−15).

**5. Already there?** No. Mathlib's `StandardSubspace.lean` lists the Tomita operator as a TODO, and searches of Mathlib and the library found none of the three. The nearest is the private `antiPart` in `HilbertSchmidtAbsorption.lean`, twice the antilinear part of a real-linear map. It does not replace the new entry.

**6. The outputs.** All true.
- *`linear_part`, `unitary`, `add`, `conj`, `invariant`, `complement`.* P = X + B and P² = P give BX = YB and B² = XY. P_{K′} = 1 − Q gives X_{K′} = Y. The rest follows. All are confirmed numerically.
- *`strip`.* The sign is right. g(z) = Δ^{−iz}y has g(t) = D(−t)y, and |Δ^{−iz}| = Δ^{Im z} is bounded on y ∈ D(Δ^{1/2}). Also g(t + i/2) = Δ^{−it}Δ^{1/2}y = Δ^{−it}Jy ∈ K′. With D(+t) the upper values miss K′ (numerically by at least 0.1).
- *`invariant-standard-subspace`.* It is Longo, Prop. 2.1.10. The hypothesis D(t)L ⊆ L for all t gives equality.
- *`one-particle-borchers`.* The function ⟨Δ^{iz̄}x′, S(e^{2πz}a)Δ^{−iz}x⟩ is real on both edges of the strip for a ≥ 0, x ∈ K, x′ ∈ K′. The upper edge uses T(−b) = T(b)* and T(b)K ⊆ K only. So neither the group law nor unitarity is needed. a < 0 follows by adjoints, and a = 0 says that D(t) commutes with T(0).
  Independent check in the model L²(ℝ, dθ), P = e^θ, (Δ^{it}f)(θ) = f(θ − 2πt), J = conjugation: e^{iaP}K ⊆ K for a ≥ 0 and not for a < 0, the KMS relation fixes the sign of Δ, and D(t)T(a)D(−t) = T(e^{−2πt}a).
- *`positive-translations`.* The sign is right. R(θ) moves x by ½θ(1 + x²) to first order, in the direction of τ_a, and U(R(θ)) = e^{iθL₀} with L₀ ≥ 0. The dilation limit in the plan gives τ_a from rotations by positive angles.
- *Degenerate cases.* H = 0: everything holds trivially. K = ℝⁿ in ℂⁿ: X = ½, B is half the conjugation, D(t) = 1, K′ = K, and g is constant (checked numerically).

## Findings (nits)

1. `modular-unitary`, notes. Give the source of Δ = Y/X: Rieffel and Van Daele, p. 190, state Δ = (2 − R)R^{−1}. The present note supports the sign only by `one-particle-borchers`, which is open.
2. `upper-extension`, notes. Add that S is unique for Im z ≥ 0 and that a constant contraction satisfies the definition, so it must not be read as "positive generator" without the group law.
3. `standard-subspace-modular.strip`. The property holds for every y ∈ K, by the argument in 6. Density is enough for Borchers and suits the bounded proof. The notes could say so.
4. `real-projection-linear-part`, notes. The source assumes K ∩ L = 0 and K + L dense for its two subspaces. Our X_K needs neither. One clause would say it.

## What was checked

`scratch/index-reader/modular.py` (2 s) and `scratch/index-reader/Try.lean` (compiles without errors) hold the tests. In the PDFs I read Rieffel and Van Daele pp. 187–190 and Longo p. 31; Longo Section 2.1 and the start of 2.2 in the extracted text.
Not checked: the proof plan beyond the points above, and `standard-net-duality`.
