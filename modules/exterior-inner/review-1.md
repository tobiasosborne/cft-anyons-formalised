# Review 1 of exterior-inner

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.5. 2026-12-17.
Verdict: ACCEPT

## Findings

1. **Minor**, step ⟨1⟩2. The existence of the auxiliary orthonormal basis is an external input. Cite a blessed entry for Mathlib's `stdOrthonormalBasis` or derive it by induction on dimension. In positive dimension, choose a unit vector \(e\) and use \(x=e\langle e,x\rangle+(x-e\langle e,x\rangle)\) to split off its orthogonal complement. In dimension zero the basis is empty.
2. **Nit**, steps ⟨1⟩1 and ⟨1⟩2. Say “finite linearly ordered set” to match the domain of the subset notation, and use “additivity of complex conjugation” for its action on sums.

## Checked

W10(1) uses the orthonormal wedge basis on the position space. This module supplies the inner product that makes that identification possible for any finite-dimensional complex inner product space. I re-derived the coordinate inner product, the two extensions by the linear alternating universal property, the conjugation and transpose between them, and uniqueness on products. The distinct-subset matrix has a zero row, and the same-subset matrix is the identity. At degree zero there is one basis element, the empty product of norm one. Above the dimension the basis is empty and the exterior power is zero, including for a zero input space in positive degree. Exact computation on two complex 2-wedges in dimension three gave \(1+3i\) in both the conjugated coordinate pairing and the Gram determinant.

## Proposed database entries

- Orthonormal basis indexed by `Fin (Module.finrank ℂ E)` for a finite-dimensional complex inner product space. Mathlib v4.36.0, `Mathlib/Analysis/InnerProductSpace/PiL2.lean:1058`, `stdOrthonormalBasis`. The source uses `[RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]`. The complex specialization suffices here.
