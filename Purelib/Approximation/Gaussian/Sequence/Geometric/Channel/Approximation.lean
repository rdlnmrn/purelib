module

public import Purelib.Approximation.Gaussian.Sequence.Geometric.Channel
public import Purelib.Approximation.Gaussian.Geometric

/-!
# Geometric channels and retained approximations

The two views retain the same sample function, movement scale and disk bound.
Conversion copies only those certified fields and performs no sampling or
refinement.
-/

public section

namespace Purelib.Approximation.Gaussian.Sequence.Geometric.Channel

open Purelib
open Purelib.Approximation.Gaussian.Geometric

/-- View the original retained geometric samples as a channel indexed by that exact sample function. -/
@[expose] def ofGeometric (source : GeometricApproximation) : Channel source.sample where
  errorScale := source.errorScale
  errorScale_nonneg := source.errorScale_nonneg
  later_close := source.later_close
  centerBound := source.centerBound
  centerBound_nonneg := source.centerBound_nonneg
  bounded := source.sample_bounded

/-- View an indexed geometric channel as an approximation with the same original samples and bounds. -/
@[expose] def toGeometric {sample : Nat → Data.Gaussian.Basic.Canonical} (channel : Channel sample) :
    GeometricApproximation where
  sample := sample
  errorScale := channel.errorScale
  errorScale_nonneg := channel.errorScale_nonneg
  later_close := channel.later_close
  centerBound := channel.centerBound
  centerBound_nonneg := channel.centerBound_nonneg
  sample_bounded := channel.bounded

end Purelib.Approximation.Gaussian.Sequence.Geometric.Channel
