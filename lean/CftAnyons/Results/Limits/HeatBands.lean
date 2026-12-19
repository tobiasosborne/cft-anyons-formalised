/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.HeatBands.Band
public import CftAnyons.Results.Limits.HeatBands.Convergence
public import CftAnyons.Results.Limits.HeatBands.LimitTail
public import CftAnyons.Results.Limits.HeatBands.Spectrum
public import CftAnyons.Results.Limits.HeatBands.TraceTail

/-! # Low energy bands converge in norm and carry all but a small part of the heat

A positive contraction of finite extended trace norm has finitely many
spectral points above each positive threshold, and below a small regular
threshold its tail has small extended trace norm
(`HeatBands.Spectrum`, `HeatBands.LimitTail`). In a heat limit, at a regular
threshold the embedded energy bands of the stages converge in operator norm
to the band of the limit and eventually have the same rank
(`HeatBands.Convergence`), and the stage trace tails are eventually
arbitrarily small uniformly below some positive threshold
(`HeatBands.TraceTail`).
-/

@[expose] public section
