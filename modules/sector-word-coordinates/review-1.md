# Review 1 of sector-word-coordinates

Reviewer: GPT-6.2 Sol. Prover: Claude Opus 5.6. Date: 2026-12-22.

Verdict: ACCEPT

## Findings

1. **Minor**, statement. The Lamport statement specifies a finite candidate list \(Q\), whereas `coord` quantifies over an arbitrary `Q`. Use a candidate set in the Lamport statement. Only the payload choices for the fixed word need to be finite.
2. **Minor**, statement and empty-word remark. The database prose for `clock-letter` starts at two sites, but `coord` and `ClockLetter Q N` allow \(N=0,1\). Clarify the prose scope to cover all \(N\) as in Lean, with no indexed \(D\) or \(G\) letters at the small sizes. This preserves the empty-word case already stated in the proof.
3. **Minor**, cited definition in steps ⟨1⟩6–7. The database prose for `word-sector` gives \(X\) a pairing. Its `lean_form` uses just the pairing of \(a\), as does `RingSpace`. Align the definition prose with its span formula by dropping the pairing on \(X\).
4. **Nit**, prose proof, “The copies of a word”. Keep the decorated-word equality in scope when identifying \(w=w'\) and concluding \(x=y\). Equality of the underlying words alone leaves the payloads free. Lamport step ⟨1⟩3 states the two implications correctly.

## Checked

- L68 §2 explicitly keeps distinct trials orthogonal when their underlying objects agree. `coord` gives the local word-coordinate statement used for this construction. The `HomSpace` and `wordSector` declarations are still database drafts, so the Lean type was checked against their intended definitions. `EuclideanSpace.single` needs classical decidability of payload equality at statement elaboration, as the interface notes anticipate.
- Steps ⟨2⟩1–5. The proposed `HomSpace` and the implemented `RingSpace` use the same `traceFormCore` for the supplied pairing of \(a\). In Lean, `traceForm a' f g` traces `g ≫ f†`, so the form is conjugate linear in the first slot. For example, with \(g=if\) and a single isometric copy the trace is \(i\langle f,f\rangle\) both before and after the inclusion. On the tensors \(f\otimes e_s\) and \(g\otimes e_t\), the two inner products agree by the dagger-composite calculation and the orthonormality of the payload basis. Sesquilinearity extends this to all tensors. Bilinearity gives the map, and its range is exactly the span of the images of the spanning tensors.
- Steps ⟨1⟩2–5. The fusion-category instances supply the biadditive tensor and the monoidal dagger required by `object-words.inner`. On `SectorLetter`, the object is `T.obj` of the first projection. Thus the object of a decorated word over \(w\) is \(A_w\) for every payload choice. For fixed \(w\), the dependent pairs recover the payloads cell by cell. Across words, their first projections recover the full clock letters, including their candidates. `ClockLetter.forget` indexes only the payload, so even candidate-only changes with identical trial objects yield distinct decorated words and zero cross-composites.
- Steps ⟨1⟩6–7 and QED. The database span defining the sector is the range established in ⟨2⟩5, so the isometry is onto the sector. The mixed dagger-composites vanish for all its generators and those of a different sector, and sesquilinearity gives orthogonality of the spans. The proof uses an exact pairing of \(a\). Standardness and the half-braiding are unused.
- For \(N=0\) the unique empty payload choice labels one basis vector, the empty `objectWord` is the unit identity, and the sector is the whole ring space. A \(P\) or \(D\) cell has one empty-register assignment. For \(V=\emptyset\), a \(G\) cell has no payload since its constructor forces \(2\le N=nR\), hence \(n>0\), and its payload requires a function `Fin n → V`. A word with no payload choices has zero span and tensor domain. When the Hom space is zero, every sector generator is zero and the tensor domain is again zero.
