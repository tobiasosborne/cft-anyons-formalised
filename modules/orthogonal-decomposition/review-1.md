# Review 1 of orthogonal-decomposition

Reviewer: Claude Opus 5.5. Prover: GPT-6.2 Sol. Date: 2026-12-17.

Verdict: ACCEPT

## Findings

1. **nit**, step <1>3: sesquilinearity also uses bilinearity of composition, which is not cited there. Add `\dref{fusion-category}`.
2. **nit**, step <1>5, <2>3: the sentence "A zero object admits this empty decomposition" adds nothing to the sentence before it and can go.

No blocker, major or minor.

## Checked

- Statement against interface. With `f ≫ g` read as `gf`, `u i ≫ (u j)†` is `u_j* u_i` and `(u i)† ≫ u i` is `u_i u_i*`, so types, interface statements and `lamport.tex` agree for all three outputs. `n = 0` is allowed in all three. `IsUnitary` is `i.hom† = i.inv`, which is what <1>4 proves.
- Inputs. Only the seven declared definitions are used. The biproducts used are the algebraic ones of `IsSemisimpleCategory`. No step assumes that their projections are the adjoints of their inclusions.
- <1>1, <1>2. Schur's lemma by hand. The kernel inclusion is monic, and by simplicity it is zero or invertible. The existence of a root: the disk contains 0, so the minimum on it is global. The polynomial has positive degree because the identity is nonzero, so a lowest nonconstant term exists. For `t < 1` the higher terms are at most a constant times `t^(1+1/k)`, and the ratio is at most `1 - t/2`. A nonzero kernel vector `g` is invertible, so `a = c·1`.
- <1>3. Clause (ii) of the positive adjoint is needed for the sign and is applied to `f : S → X`, which gives `h` in `End S`. Clause (i) gives definiteness.
- <1>4. `a*a = d·1` with `d > 0`, and a left inverse of an invertible morphism is its inverse.
- <1>5. Orthonormalisation with the form conjugate linear in the first slot. The classes run over the simples that occur in `X`, which is enough because each `a_k` factors through a representative. `P a_k = a_k` for all `k` gives `P = 1`.
- <1>6. Both coordinate maps are bijective, the one for `T_j` by the three relations of <1>5. The multiplicities of each class agree, so the families have the same length and a bijection exists. `e_i e_i* = 1` is used for the resolution of the identity and holds because `e_i` is unitary.
- <1>7. I recomputed both double sums, including empty inner families (zero objects `A_i`).
- `prose.tex` gives the same argument.

For the Lean prover: `lean/CftAnyons/ForMathlib/CategoryTheory/EndSimple.lean` already has `End S = ℂ` for simple `S`, so <1>2 need not be repeated.
