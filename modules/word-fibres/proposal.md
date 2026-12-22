# `word-fibres` (step 4, stage 2): proposal

**State on 2026-12-22, work stopped here.** The interfaces of `run-operators`, `word-fibres` and `label-creation` and nine definition entries (all `todo`)
are on main (a9063ef). This branch adds `Draft.lean`, which is not reviewed. Its author reports it free of `sorry`. `run-operators.action` has a new form with an
isometry, which the draft does not prove in that form. Next: library files (`Defs/CutLetters.lean` first), then prose, Lamport proofs and one review for each module.

2026-12-22. `Draft.lean` in this folder: about 940 lines, **every statement in it is proved**, no `sorry`, standard axioms only (`#print axioms` for the four
main results). Not reviewed. General alphabets $I$ (countability is never used), finitely many labels $\{0,\dots,N-1\}$, any number $n\ge1$ of bins.
It rests on part (a) of the shared definitions only, repeated in the draft as LOCAL COPY. This is not the argument of L39.

**Result.** The part with the least certain size is done, within the estimate of 800–1200 lines. I found no wrong statement and no obstacle.

## Route

One operator on ℓ²(words of the run), tensored with the identity. Everything else is a way to build that operator.

1. `onRun B A o` $=o\otimes\one$ for $o\in\BH{\ell^2(\beta^A)}$. Any set $A$ of bins, any alphabet. It is unital, multiplicative, respects adjoints,
   $\norm{\cdot}\le\norm{o}$, unitary if $o$ is, and `IsBinSupportedOn` $A$. Rule `onRun_glue`: with the letters off the run fixed, it acts as $o$.
2. `blockOp V t z`: for finitely many isometries $V_c$ with orthogonal ranges, $t_c$ on the range of $V_c$ and the scalar $z$ on the rest.
3. `windowOp`: 1 and 2 with one block for each *mask* $c$, that is, what a word shows in the run apart from the basis letters. There are finitely many masks.
4. `createOp`: 1 with an exchange of two orthonormal families, a reflection.

**One statement or two?** `onRun` is the one general statement that covers both gates, with words of the run as the basis. Above it the two
constructions differ: the window operator keeps the places and acts on the letters, creation changes the places and touches no old letter. A common
form of these two would be `onRun` again, so I did not look for one.

## Statements

| Lean | Content |
|---|---|
| `wordFibre_ptmul`, `inner_wordFibre`, `shift_wordFibre` | $\iota_x$ on product vectors; ranges for $x\ne x'$ are orthogonal; $S\iota_x=\iota_{x+\text{bin}}$ for every `IsBinShift` $S$ |
| `IsSlotLocal c S` | $S$ on $\HTensorPow{H}{N}$ commutes with $\Place{l}{a}$ for all $a$ and all labels $l$ that do not occur in $c$ |
| `windowOp b B i₀ T z` | from a family $T_c\in\BH{\HTensorPow{H}{N}}$, one for each mask $c$, and $z\in\CC$ |
| `windowOp_wordFibre` | $\mathrm{Op}(T,z)\,\iota_x=\iota_x\,T_{c(x)}$ if $T_{c(x)}$ is slot local, $c(x)$ the mask of $x$ in the run |
| `isBinSupportedOn_windowOp`, `norm_windowOp_le` | support on the run; norm $\le M$ if $\norm{T_c}\le M$ for all $c$ and $\abs{z}\le M$ |
| `windowOp_one`, `_mul`, `_star`, `_mem_unitary` | unital, multiplicative and compatible with adjoints; unitary if all $T_c$ are unitary and slot local and $\abs{z}=1$ |
| `createOp_mem_unitary`, `isBinSupportedOn_createOp` | for **every** family of amplitudes, without hypothesis |
| `createOp_partialWord` | the word of $x$ without $t$ goes to $\sum_y a_{p,p'}(y)\,\lvert x,\ t\text{ at }y\text{ with letter }i_0\rangle$ |
| `createOp_partialWord_of_not` | a window whose condition fails, or in which $s$ or $s'$ is missing, leaves the word alone, also if $t$ is already there |

- **Missing and doubled labels.** A mask may show any label never, once or several times. The caller chooses $T_c$ for it: $\one$ for gates, $0$ for lifts. Words
  in which a doubled label has two different letters belong to no block and get $z$, so $z=1$ for gates and $z=0$ for lifts.
- **Why $T_c$ acts on all $N$ slots.** The consumers have it in this form. For $\PairPlace{i}{j}{G}$ slot locality is `commute_place_placePair` of `refinement-gates`, for
  $\pi_{\hat x}(a)$ it is `commute_place`. No power over a subset of the slots appears, and `tensor-slot-extension` is not needed.
- **$\Omega$.** The created letter is a basis letter $i_0$, so the basis of $H$ must contain $\Omega=b_{i_0}$. One can always choose it so
  (`Orthonormal.exists_hilbertBasis_extension`). `windowOp` uses $i_0$ only as an auxiliary letter; its action does not depend on it.
- **R1 and R2 are in the gate.** `pairAmplitude s s' cond a` is zero unless $s$ and $s'$ each occur exactly once in the run, at places with `cond`. `CreationCond j₀ lo hi` is R1 (left
  label in the first two bins of the run, the first parent) and R2 (distance between `lo` and `hi`). On words without $t$ in the run the gate acts only
  if the amplitudes have total square one; words with $t$ at one place are the other half of the exchange, and words with $t$ twice are fixed (paper, not a lemma).
  Since the normalisation is tested inside the gate, unitarity does not depend on `lo`, `hi`. R1 is still needed so that only one window acts.
- For moves and insertion R1 is a condition on the mask, so it belongs in $T_c$, in `cut-circuit`.

## Definitions

Public, beside part (a) and to be named in the database: `run-operator` (`onRun`), `label-mask` (`Mask`, with `Present`, `placeMask`), `slot-local` (`IsSlotLocal`), `window-operator`
(`windowOp`), `label-creation` (`createOp`, with `putLabel`), `partial-placement-word` (`partialWord`), and with the pair gate `pairAmplitude`, `OccursOnlyAt`, `CreationCond`.
`blockOp`, `tens`, `exists_exchange` and ℓ² with its basis are general and can go to `ForMathlib/`. `tens` and `placeAll` of the shared definitions are the same product,
once for operators and once for unitaries; one of them, for operators, is enough. All else is private.

## Modules

| Module | Parts of the draft | Lines | Inputs |
|---|---|---|---|
| `run-operators` | 0–2: `onRun`, `blockOp`, `exists_exchange` | about 330 | `bin-support`, `hilbert-tensor` |
| `word-fibres` | 3–5: fibres and the window operator | about 370 | the first, part (a), `tensor-place` |
| `label-creation` | 6 | about 240 | `run-operators`, part (a) |

`cut-code-lifts` needs the first two, `cut-circuit` all three.

## What `cut-circuit` still has to do

- The parent isometry gives words in which all odd labels are absent. The two creation layers therefore act on basis words (`partialWord`), not on
  a fibre; when all labels are present, `partialWord_some` leads back to $\iota_x$ with $\Omega$ in the odd slots. This bookkeeping is not in the draft.
- The amplitudes $h_{k+1}^{1/2}g(\dots)$ must have total square one over the places *in the run*: `sum_hat` together with "the support lies in the run".
- One gate for each pair of labels; the window is their product, unitary and supported on the same run.

**Not checked.** The gates of the circuit have not been written down with these operators. There is no numerical test. The fit with the lifts is read off the statements only.
