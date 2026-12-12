module

public import Purelib.Curves.Legendre.Periods.ModularMonodromy
public import Purelib.Curves.Hyperelliptic.Periods.PeriodTheorem

/-!
# Bridging hyperelliptic period-theorem results to Legendre fibre data

Leaf adapter reading `NormalizedFibreData` from a `PeriodTheorem.Result` without
pulling the full period theorem into `LegendreModularMonodromy`.
-/

public section

namespace Purelib.Curves.Legendre.Periods.ModularMonodromy.NormalizedFibreData

open Purelib
open Purelib.Curves.Legendre
open Purelib.Curves.Hyperelliptic.Periods

/-- Read normalized Legendre fibre data from a period result with a supplied A-entry lower bound.

The bound is transported along the result's exact cached-normalization readback, preserving its original matrix and
period owners. -/
@[expose] def ofPeriodResult {parameter : Gaussian}
    {frame : Paths.Frame parameter}
    (result : PeriodTheorem.Result (Periods.Fibre.frameCurve frame))
    (aPeriodLower : OneByOneLower result.periodData.aMatrix) :
    NormalizedFibreData frame where
  normalized := result.normalized
  aPeriodLower := by
    rw [result.normalized_readback]
    exact aPeriodLower

end Purelib.Curves.Legendre.Periods.ModularMonodromy.NormalizedFibreData
