# Unused hypotheses, 2026-12-22

By the orchestrator of the tranche site (Claude Opus 5.6), at main 4a864d8. A list for later, not a list of errors: every
hypothesis here is true where the theorem is used, and without it the theorem is stronger. Ruling of the advisor: only
`collar-arithmetic` is changed now, everything else goes when its module reopens for another reason. Then:

- search the Lamport proof for a use of the hypothesis. "The Lean proof does not use it" does not mean that the paper proof does not;
- read the statement without it. If it now covers a case that holds only by a junk value, say so;
- a caller that only passed the hypothesis on now has an unused one itself, and that may be another accepted interface.

## Redundant

- `mark-wave.split`: `0 < R` follows from `R ∣ 2 * R'` and `0 < R'`. The ruling included it. It was tried and taken back, because
  `refinement-step` then has an unused `hR` of its own. Change the two together.
- `collar-arithmetic.tail`: the Lean theorem no longer assumes `0 < n k`; the interface keeps it, since the statement divides by `n k`.

## Found by the linter `unusedArguments`

| File | Theorem | Hypothesis |
|---|---|---|
| Results.Carrier.HoppingCompression | `inner_kernelVec_markHopping` | `hθ : ‖θ‖ = 1` |
| Results.Carrier.SelectorSectors | `markHopping_preserves_count` | `δ : ℝ` |
| Results.Carrier.SelectorSectors | `markHopping_preserves_count` | `α : (e : CftAnyons.MoveEdge Q n) → F e.src →L[ℂ] M e` |
| Results.Carrier.SelectorSectors | `markHopping_preserves_count` | `β : (e : CftAnyons.MoveEdge Q n) → F e.tgt →L[ℂ] M e` |
| Results.Carrier.SelectorSectors | `le_clockSelector_of_illegal` | `hn : 2 ≤ n` |
| Results.Carrier.SingleOffsetProgram | `singleOffset_heat` | `hK : IsSelfAdjoint K` |
| Results.Carrier.UnitCodeRing | `ringRotation_comp_unitWord` | `hz : z.snd.IsUnitary` |
| Results.Limits.ObservableLimit | `limitRep_commute_proj` | `hj : ∀ (k : ℕ) (ψ : K k), (j (k + 1)) ((T.V k) ψ) = (j k) ψ` |
| Results.Limits.ObservableLimit | `limitRep_centralizer` | `hσα : ∀ (k : ℕ) (a : O.𝔄 k), (σ (k + 1)) ((O.α k) a) = (σ k) a` |
| Results.Limits.ObservableLimit | `dense_limitRep_orbit` | `hσα : ∀ (k : ℕ) (a : O.𝔄 k), (σ (k + 1)) ((O.α k) a) = (σ k) a` |
| Results.Limits.ThermalEscapeTest | `band_le_thermalDefect` | `hr : r ≤ 1` |
| Results.Nets.PairStepApproximation | `exists_spin_pair_step` | `he1 : ContinuousLinearMap.adjoint e ∘SL e = 1` |
| Results.Nets.PastedRepresentation | `commute_place_middle` | `hj : j = i - 1 ∨ j = i` |
| Results.Reconstruction.DominationTest | `exists_trace_exp_le_of_dominationTest` | `hH : ∀ (N : ℕ), 0 ≤ H N` |
| Results.Reconstruction.DominationTest | `exists_trace_exp_le_of_dominationTest` | `hβ : 0 < β` |
| Results.Reconstruction.DominationTest | `exists_preparation_of_dominationTest` | `hΩ : ∀ (N : ℕ), ‖Ω N‖ = 1` |
| Results.Reconstruction.DominationTest | `dominationTest_of_separation` | `hΩ : ∀ (N : ℕ), ‖Ω N‖ = 1` |
| Results.Reconstruction.DominationTest | `dominationTest_of_separation` | `hβ : 0 < β` |

The linter also reports 118 instance arguments, mostly finite dimension and completeness from shared variable blocks, and `IsStandard` and
`NeZero`. They stay by the ruling. To get them again: `#lint only unusedArguments in CftAnyons` in a file that imports `CftAnyons` and
`Batteries.Tactic.Lint` (15 seconds).

## Marked with an underscore, which the linter skips

| File | Theorem | Hypotheses | Output |
|---|---|---|---|
| ForMathlib/GridExcited.lean | `card_filter_gridLabel_sub_lt` | `_hw0` | - |
| ForMathlib/GridRouting.lean | `card_routed_excited` | `_hb`, `_hab` | - |
| ForMathlib/IsometryConjugation.lean | `finrank_range_le_of_isStarProjection_of_norm_sub_lt_one` | `_hq` | private |
| ForMathlib/SpectralMultiplierBounds.lean | `norm_cfc_sub_one_apply_le` | `_hA` | - |
| Results/Carrier/ClockGapSpin.lean | `clockForm_eq_zero_iff` | `_hn` | clock-gap-spin.kernel |
| Results/Carrier/ClockGapSpin.lean | `le_clockForm_of_orthogonal` | `_hn` | clock-gap-spin.gap |
| Results/Carrier/LowBandHeat.lean | `norm_evolution_sub_le` | `_hD` | low-band-heat.evolution_bound |
| Results/Carrier/ProgramCompression.lean | `kernelVec_compression_of_head` | `_hf₀`, `_hg₀` | program-compression.l14_form |
| Results/Carrier/ProgramCompression.lean | `kernelVec_compression_of_sweep` | `_hf₀`, `_hg₀` | program-compression.l10_form |
| Results/Fusion/BankCutIndependence.lean | `bankTransportAt_comp` | `_hz₁`, `_hz₂` | bank-cut-independence.natural |
| Results/Fusion/BankCutIndependence.lean | `traceForm_bankTransportAt` | `_hc` | bank-cut-independence.isometry |
| Results/Fusion/BendFullTurn.lean | `bend_tensorUnit` | `_hz` | bend-full-turn.full_turn |
| Results/Fusion/BendUnitary.lean | `bend_comp_tensorHom` | `_hz` | bend-unitary.covariance |
| Results/Fusion/BendUnitary.lean | `bend_centre_comp` | `_hz` | bend-unitary.source |
| Results/Fusion/BendUnitary.lean | `bend_bend` | `_hz` | bend-unitary.compose |
| Results/Fusion/RingRotation.lean | `inverseTwist_comp_ringRotation_pow` | `_hM` | ring-rotation-power.power |
| Results/Fusion/SupportIteration.lean | `isFusionSubset_iUnion_supp_pow` | `_hunit` | support-iteration.closure |
| Results/Limits/AlternatingRegister.lean | `exists_of_weights` | `_ha` | alternating-register.exists_register |
| Results/Limits/AnnulusCounterexamples.lean | `exists_one_ratio` | `_hc` | annulus-counterexamples.one_ratio |
| Results/Limits/AnnulusCounterexamples.lean | `tendsto_weight_loss` | `_ht`, `_hΔ`, `_hE`, `_hne` | annulus-counterexamples.weight_loss |
| Results/Limits/AnnulusPropagation.lean | `norm_window_le` | `_hΔ` | annulus-propagation.windows |
| Results/Limits/AnnulusThreeWidths.lean | `sewing_defect` | `_hΛ` | annulus-three-widths.sewing |
| Results/Limits/BoundedRankProjections.lean | `tendsto_zero_of_hasRankLE` | `_hcl` | bounded-rank-projections-vanish.strong |
| Results/Limits/BoundedRankProjections.lean | `eventually_weight_lt_of_hasRankLE` | `_hcl` | bounded-rank-projections-vanish.states |
| Results/Limits/CentralChargeDiagnostic.lean | `tendsto_inner_smearedBracket_one` | `_hmix`, `_h𝒜`, `_hloc` | central-charge-diagnostic.smeared |
| Results/Limits/FilterCurrent.lean | `lie_current_eq_flux` | `_hQ` | filter-current.current_flux |
| Results/Limits/FilterOrderBound.lean | `norm_staggered_part_le` | `_hk` | filter-order-bound.converse |
| Results/Limits/FilterZeroOrder.lean | `staggered_summand_le` | `_ha` | filter-zero-order.staggered |
| Results/Limits/HeatBands/Band.lean | `trace_comp_one_sub_energyBand_le_of_le` | `_h1`, `_hr` | - |
| Results/Limits/HeatBands/Spectrum.lean | `finite_spectrum_Ici` | `_h1` | private |
| Results/Limits/ProtectedBand/Commutator.lean | `compression_commutator` | `_hD`, `_hn` | protected-band.commutator |
| Results/Limits/RangeCentralCharge.lean | `eq_zero_of_commRange_one` | `_hC`, `_hΩ` | range-central-charge.range_one |
| Results/Modes/FourierInjection.lean | `fourierInjection_isometry_comp` | `_hML` | fourier-injection.isometry_comp |
| Results/Modes/FourierInjection.lean | `norm_energy_commutator` | `_hQ` | private |
| Results/Modes/GevreyNormRules.lean | `gevreyNorm_le_of_deriv` | `_hF` | gevrey-norm-rules.primitive |
| Results/Modes/RatioBankDecay.lean | `lineKernel_decay` | `_hG`, `_hr` | ratio-bank-decay.decay |
| Results/Modes/RatioBankPhase.lean | `card_excited` | `_hbound` | - |
| Results/Reconstruction/OverlapContinuity/Finite.lean | `trace_posPart_le_tail` | `_hs1` | overlap-continuity.defect_le |
| Results/Reconstruction/OverlapContinuity/Finite.lean | `sqrt_tail_le` | `_hs1` | overlap-continuity.tail_le |

The scan is a regular expression over the sources, so it can miss a hypothesis. The hypotheses inside the quantifiers of `finite-records` and
the fields of `NetDynamics` are not listed and stay by the ruling.
