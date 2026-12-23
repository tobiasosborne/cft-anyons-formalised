# Review 1 of ramond-multiplet-sector
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6 (high). 2026-12-23. Read at 31e15f8b.

Verdict: ACCEPT

## Findings

1. **nit**, `briefs/g17-multiplet-sectors.md`, table of section 2 (not a file of this module). The row of this module still says "the even part, and for n even the odd part". The output now covers both parts for every
   number of fermions. The brief should say so, and add that for an odd number the two are equivalent, so that nobody counts two sectors there. The notes in `module.toml` already say this.
2. **nit**, ⟨1⟩7. The sum in ⟨2⟩1 is over a Hilbert basis of E whose index set is a subset of E. The input `one_particle` asks for an index in `Type`. This is fine because ι is in `Type`; the Lean prover should not
   generalise the universe of ι.

No blocker, no major.

`ramond-multiplet-representation.exists` and `ramond-multiplet-localisation.one_particle` are not proved yet. I took their statements as given. The local unitaries, the weight n/16, the trace-class heat and the
covariance of the periodic fields rest on them. `ramond-multiplet-irreducible.commutant` is reviewed next to this file, with the verdict ACCEPT.

## Checked

1. **Three forms of the statement.** The text in `module.toml` and the statement environment are the same, compared by script. The Lean type says the same. The range of j₂ is the set of all ξ with Pξ = σξ, σ is a
   free sign, and no hypothesis on σ or on the number of fermions is left in any of the three. The copy of the type in `multiplet-sectors-realised` agrees.
2. **Without the hypothesis "σ = 1 or n even" the statement is true.** I went through every place where σ or the parity of n could matter.
   - ⟨1⟩7, σ = −1: the field of z = Sg exchanges the parts and commutes with the pairs of the arc. S is onto h₂ for every n, so z exists also for odd n. The unit vector g is orthogonal to the localised vectors and has
     nothing to do with the missing direction.
   - ⟨1⟩12: Q = j₂Tj₂* commutes with P, because P is σ on the range of j₂ and −σ on its complement. So **commutant** applies, which holds for every n, and T = z + σw.
   - ⟨1⟩19, σ = −1: the vector c₂(By)Ω₂ for a constant function in one copy has weight n/16, because rotations fix constant functions. It exists for every nonempty ι.
   - For one fermion and σ = −1: h₂ = ℓ²(ℕ) with the identity as the frame, and ζ = c₂(δ₀)Ω₂ is the one-particle vector of the zero mode. It is odd, of norm one and of weight 1/16. The odd part is irreducible for the
     pairs of the frame. It is equivalent to the even part by c₂(iδ₀), so it is a sector, the same one. The characters agree: both parts have q^{1/16}∏_{k≥1}(1 + q^k).
   - In Clifford models with 2 and 3 complex modes the pairs of fields are irreducible on each part, with and without a missing direction (computed).
3. **The hypothesis on U.** It speaks about one operator s on ℓ²(ℕ), the same for all copies. ⟨1⟩15 uses it exactly so: s comes from `ramond-sector.covariance` for one fermion, satisfies the condition for every set S
   and every x with m = [γ], and acts on E component by component. In Lean r is this map on E. W is the second quantisation of that map, with WΩ = Ω and Wc(v) = c(sv)W. The proof uses no operator that mixes the
   copies. The hypothesis agrees with the last clause of the verified output `multiplet-completely-rational.net` and with the one in `multiplet-odd-sector.odd`, so there is a net that satisfies it.
4. **s is unitary (⟨1⟩14).** The cited output gives only a bounded complex-linear map, and the proof supplies the rest: the norm from rC₀ = C_{f(0)}s, and onto from r(iδ₀) = iδ₀, so that r⁻¹ keeps the real mean values.
   Re⟨iδ₀, y⟩ = Im y₀ is right for an inner product that is conjugate linear in the first place.
5. **The maps π_I.** ⟨1⟩2: the sign depends only on the arc and the two numbers, so it is common to all components and both vectors. ⟨1⟩9 follows for every a outside I. ⟨1⟩10: a_J is outside I ⊆ J. The agreement passes
   from the generators to A(I) through the commutant, without a density argument. Conjugation by a unitary is a unital, normal homomorphism that preserves adjoints, on all of B(H).
6. **Covariance.** ⟨1⟩16: clause (b) of `exists` is applied to C_a x′ and C_a x, whose mean values are real, and rC_a = C_{f(a)}s. The number f(a) is outside [γ]I. ⟨1⟩17: with Z = U*W_J V(γ)W_I* both displayed
   equations hold for every X ∈ B(H). They agree on the generators, so Z commutes with A(I).
7. **Weights.** Every weight space of V embeds into that of the representation on F₂. So the least weight is at least n/16, it is attained by ⟨1⟩19, the dimensions are finite and the series converges.
8. **Definition of the sector.** All seven fields of `mobius-sector` are shown: K ≠ 0, the family on all proper arcs, a unitary for every arc, scalars, continuous orbits, covariance for every element of the covering
   group, and no weight below 0.
9. **Inputs.** The types of all cited outputs equal the types in their own modules. Every reference in the proof is declared, and every declared input is used. `even_localisation` is applied with j₊ and not with j₂, as its
   hypothesis demands, and `charge` with the range of j₂ as the complement of the range of j₊, which ⟨1⟩3 gives for σ = −1.
