# Review 1 of tensor-slot-extension

Reviewer: Claude Opus 5.6 (high), without the prover's context. Lamport proof and interface, status `draft`.

**Verdict: ACCEPT WITH MINORS.** No blocker, no major.

## Findings

1. **minor**, ⟨1⟩4⟨2⟩2, ⟨1⟩9, ⟨1⟩10⟨2⟩1. The proof uses that a unital *-homomorphism between the C*-algebras B(K) does not
   increase norms. This is an external result, used without a citation and missing from the inputs. The database has it in
   `db/truths/vacuum-limit.toml`, blessed. Repair: cite \tref{mathlib-cstar-hom-calculus} at the three steps and add it as an input.
2. **nit**, statements. H is never introduced. Say once "Let H be a complex Hilbert space"; completeness is needed for the adjoints.
3. **nit**, ⟨1⟩14. Say that the factors commute because they are placed on different slots \dref{tensor-place}.

## Statements against Lean types

All nine agree, hypotheses included. `unique` assumes a unital *-homomorphism and not normality, in both forms.
- m = 0: f is empty, SlotExt sends a scalar to the scalar, SlotFill sends 1 to ω⊗…⊗ω; `unique` holds by unitality.
- n = 0 forces m = 0. m = n gives k = 0, and the proof covers it (empty products, ω_0 = 1).
- f not surjective is the general case. i = j is excluded by hypothesis wherever a pair occurs.
- H = 0: B(H^⊗n) is the zero algebra for n ≥ 1, unital maps into it exist, and the proof still holds. `fill`, `pad` and
  `fill_power` are then empty, since there is no unit vector. This is harmless.
- `commute_place` needs n ≥ 3 and `commute_pairs` n ≥ 4 to say anything, as expected. No output is vacuous or misleading.

## Own derivation

- ⟨1⟩1: θ is linear in ξ and conjugate linear in η, so both sets are closed complex subspaces; TP_s = Σ θ_{Tb_l,b_l}.
- ⟨1⟩2: inner products factor over the image of f and its complement; isometry, closed range, dense range.
- Uniqueness: φ and ι agree on θ_{x,y} for product vectors, hence on TP_s and P_s. Then φ(T)ι(P_s) = φ(TP_s) = ι(T)ι(P_s).
  Only ι(P_s) → 1 is used, so only ι must be normal. The step from TP_s to T is correct for φ not known to be normal.
- No circularity: ι = V*(T⊗1)V and F = V*(·⊗ω_k) are built from operator-tensor and ⟨1⟩2 alone, and `unique` is proved for ι
  before SlotExt is named. `pair` uses the existence and uniqueness of PairPlace, which belong to an earlier entry.
- ⟨1⟩10: the good T form a norm closed subspace with all a⊗b, so all TP_s; ‖TP_s‖ ≤ ‖T‖ and normality of PairPlace give T.
- `commute_pairs`: the two uses of ⟨1⟩10 have the right disjointness. `pair_power`: checked with T ≠ T' and a neither normal
  nor invertible. `permute`: the direction i ↦ σ(i) agrees with tensor-permutation.

## Definitions

tensor-slot-extension states existence, normality and uniqueness; ⟨1⟩3 to ⟨1⟩5 prove all three, and "the last property determines
it" is `unique`. tensor-slot-filling agrees with its Lean rule (`Function.extend`, correct since f is injective). Nothing to change.
