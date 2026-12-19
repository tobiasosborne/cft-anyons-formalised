/-
Copyright (c) 2026 Tobias Osborne. All rights reserved.
Released under AGPL 3.0 license as described in the file LICENSE.
Authors: Tobias Osborne
-/
module

public import CftAnyons.Results.Limits.HeatFunctions.Cfc
public import CftAnyons.Results.Limits.HeatFunctions.Proj
public import CftAnyons.Results.Limits.HeatFunctions.Strip
public import CftAnyons.Results.Limits.HeatFunctions.Trace

/-! # Functions and real times of a heat limit

In a heat limit the embedded heats converge in operator norm and their traces
converge to the extended trace norm of the limit heat
(`HeatFunctions.Trace`). Continuous functions of the heats vanishing at `0`
converge in operator norm, uniformly on compact families of functions
(`HeatFunctions.Cfc`). The strip unitaries converge locally uniformly in the
time parameter on vectors of the limit space (`HeatFunctions.Strip`), and in
particular the finite-stage projections converge on the range of the limit
embedding (`HeatFunctions.Proj`).
-/

@[expose] public section
