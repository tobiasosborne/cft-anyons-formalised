# Review 1 of static-chain
Reviewer: Claude Opus 5.6 (high). Prover: Claude Opus 5.6. 2026-12-23. Read at 992c6eb1.
Verdict: ACCEPT

No blocker and no major. The statement is true for all n ≥ 2, given `bottom-band.main`, and every step holds.

## Findings
1. **minor**, `module.toml`, notes: the output is weaker than A20.1 in two ways that the notes do not say. The source has an
   explicit threshold for R, the output only "there is R₀". The source also says that J and the isometry of the band commute with
   the shift by one spin / R sites; only the remark in `lamport.tex` says that this is dropped. Nothing in the module is wrong.
   Repair: add to the notes "The explicit threshold and the covariance under translation by R sites are not claimed." If a later
   module needs one R for a family of P, Q, replace R₀ by the hypotheses 4 ≤ R and n κ ≤ R; the proof gives that as it stands.
2. **minor**, `module.toml`, notes: "The threshold R₀ depends on n, X, S and the norms of P, Q" does not match the proof. It depends
   only on nκ, where κ = Σ_α(‖P_α‖+‖Q_α‖+‖P_α‖²+‖Q_α‖²). Repair: say so. The remark is right that R₀ ≥ |e₀| follows from
   R₀ ≥ nκ: e₀ is an eigenvalue of L and |e₀| ≤ ‖L‖ ≤ n Σ‖P_α‖‖Q_α‖ ≤ nκ/2. Keeping |e₀| in R₀ is harmless and shorter in Lean.
3. **minor**, definitions `chain-site-matrix` and `chain-bond-matrix`: the texts say "the matrix that is c·Σ(A²+B²) on the spin
   letters" (or "gA_α on the spin") and then "the first index is the input". This can be read as entry (x,y) = (A²+B²)(x,y) with x
   the input, which is the transposed operator and would give the pair energy of the transposes. Lean has the entry
   (A²+B²)(y,x), and g·A_α(y,x), −g·B_α(y,x), so after `chainAt` the operators act as A², B², A_α, B_α. That is the intended meaning.
   Repair: add "so the entry from the spin letter x to y is c·Σ(A_α²+B_α²)(y,x)", and likewise g A_α(y,x) and −g B_α(y,x).
4. **nit**, definition `chain-hamiltonian`: the text has no condition on n and R, but `chain-placement` needs k = 2 ≤ nR. For
   n = R = 1 the text is undefined, while Lean gives some operator. Repair: "for nR ≥ 2".
5. **nit**, definition `chain-bond-matrix`: hopping is for 0 < i < R−1 in the text and for i ≠ 0, i+1 ≠ R in Lean. They agree for a
   site of a group, i < R, and differ for i ≥ R, which never occurs since i = j mod R. Repair: say "0 ≤ i < R".
6. **nit**, definition `chain-word-space`: N ≥ 1 is not said. Lean's `ZMod 0` is infinite. Repair: "Let N ≥ 1".
7. **nit**, definition `chain-letter`: Lean is the disjoint union `X ⊕ Option S`, also when X and S overlap. Repair: "the disjoint
   union of X, the empty letter and S".
8. **nit**, definition `chain-insertion`: Lean gives a bounded linear map. That it is an isometry is a claim, proved in ⟨1⟩6. The
   Lean proof must build the `LinearIsometry` that `bottom-band.main` takes. Repair: a word in the notes.
9. **nit**, definition `chain-hamiltonian`: Lean uses `monomialOp`, but `uses` does not name `monomial-operator`. Repair: add it.
10. **nit**, ⟨1⟩5: ‖p_{k,α}‖ ≤ ‖P_α‖ also uses ‖ι(M)‖ = ‖M‖, which is not said. ι(M) is M on ℓ²(X) and 0 on the complement.
    For Lean: the norms in κ are operator norms on ℓ²(X), i.e. of `Matrix.toEuclideanCLM (P α)`, not a default matrix norm.

## Definitions against Lean
Compared one by one with `lean/CftAnyons/Defs/StaticChain.lean`.
- `pair-placement`, `cyclic-pair-energy`: agree for n ≥ 2. Rows are outputs. Lean does not ask for n ≥ 2; the notes say so for
  the first, and the output has the hypothesis `hn`.
- `allowed-chain-letter`, `chain-placement`: agree (for the latter with k ≤ N, as the text asks). The first index is the input.
- `chain-letter`, `chain-site-matrix`, `chain-bond-matrix`, `chain-word-space`, `chain-hamiltonian`, `chain-insertion`: agree in every
  case that the module uses. Findings 3 to 9 are the differences and unclear places.

## Checked
- **Statement.** S = ∅ gives L = 0, e₀ = 0, consistent. n = 2: `pairAt` has no condition on other letters, the bonds 0→1 and 1→0 are
  separate terms with separate registers, and P^{(k)}, Q^{(k+1)} still act at different sites, so PQ = QP in ⟨1⟩10.
- **Matrices, ⟨1⟩4.** All six nonzero cases of `chainBond` and both of `chainSite` against ⟨2⟩1 and ⟨2⟩2, with the transposition, the
  seam and the shift of the squares of Q. The identity holds on all words, also with letters that are not allowed.
- **Gap, ⟨1⟩7 and ⟨1⟩8.** C is diagonal and T ≥ R⁻²m(w) on all words, so D ≥ R⁻²m + R⁴c ≥ R⁻² off ran J. An excitation at a spin site is
  not in m, but it is in c. No comparison of the cost with the norms of V and W is needed.
- **Second order, ⟨1⟩9 and ⟨1⟩10.** Residuals of the affine columns at both ends, DG = VJ, J*G = 0, the signs and the factor R/2.
- **Constants.** r‖V‖+r²‖W‖ ≤ R⁻²/16+R⁻⁶/256 ≤ R⁻²/8. t ≤ r/2 iff R¹² ≥ 32. 2t/r = 32R⁻¹². 2g(t/r)³R³² = 8192R⁻⁶ = δ.
  |e−e₀| ≤ δ in both directions, so 2δ = 16384R⁻⁶. For R ≥ 4, δ ≤ 2 and e ≤ 2R ≤ R³⁰/8, which leaves ¾R³⁰.
  The three bounds and the invariance are those of `IsBandApproximation`; its isometry is the same before and after subtracting e.
- **Numerics.** Operators built entry by entry from the Lean text, with random complex Hermitian P, Q (so a transposition would show).
  Cases (n,R,|X|,|S|) = (2,4,2,1), (2,4,2,2), (3,3,2,1), on the full word spaces (65536, 390625, 262144 words): D, V, W Hermitian,
  DJ = 0 and J*VJ = 0 exactly, DG = VJ and J*(WJ−VG) = L up to 5·10⁻¹⁶, and D, V, W preserve the allowed words.
  Gap of D on the allowed words 0.586, 0.586, 1.000 against R⁻² = 0.0625, 0.0625, 0.111; in the first case also on all words.
  The lowest |X|ⁿ eigenvalues of D+tV+t²W, divided by t², differ from those of L by 5.6·10⁻⁵, 1.7·10⁻⁴, 3.7·10⁻⁵ at t = 0.01,
  about nine times less than at t = 0.03. The coupling t = R⁻¹⁶ itself is out of reach in double precision, so the constants
  rest on the derivation above. R = 3 is below the threshold and tests only the identities.
- **Not checked.** `bottom-band.main` is an input and was `open` at this commit; I used its statement. Nothing was built in Lean.
