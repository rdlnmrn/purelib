module

public import Purelib.Data.CCL.Name.Boxed.Apart
public import Purelib.Measure.Classified.Threshold
import Purelib.Approximation.Gaussian.Enclosure.Ball.Box
import Purelib.Geometry.Rational.Box.Bounds

/-! # Threshold enclosures for the squared norm of a separated boxed name -/

public section
namespace Purelib.Data.CCL.Name.Boxed.Apart

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat

/-- Bound the squared norm by the retained whole-ball floor and the original box's coordinate bound. -/
@[expose] def normSqRange {name : Boxed.Process.ProgressiveName} (apart : Apart name) (state : name.State) :
    Interval where
  lower := apart.lowerSq
  upper := (name.certificate state).box.normSqBound
  valid :=
    (apart.lower state (Purelib.Approximation.Gaussian.Enclosure.Ball.contains_ofBox
      (name.certificate state).witness_inside)).trans
        ((name.certificate state).box.normSq_le_normSqBound (name.certificate state).witness_inside)

/-- Every point of the retained box lies in its squared-norm enclosure. -/
theorem normSqRange_contains {name : Boxed.Process.ProgressiveName} (apart : Apart name) (state : name.State)
    {value : Data.Gaussian.Basic.Canonical} (inside : (name.certificate state).box.Contains value) :
    (apart.normSqRange state).Contains (normSq value) :=
  ⟨apart.lower state (Purelib.Approximation.Gaussian.Enclosure.Ball.contains_ofBox inside),
    (name.certificate state).box.normSq_le_normSqBound inside⟩

/-- The squared-norm threshold is resolved iff it lies at or below the retained floor, or strictly
above the box's squared-norm bound. -/
theorem thresholdResolved_iff {name : Boxed.Process.ProgressiveName} (apart : Apart name) (state : name.State)
    {threshold : Fraction.Rational} :
    Measure.ThresholdResolved (apart.normSqRange state) threshold ↔
      threshold ≤ apart.lowerSq ∨ (name.certificate state).box.normSqBound < threshold :=
  Iff.rfl

/-- The squared-norm threshold is resolved at every state when it is at or below the retained floor. -/
theorem thresholdResolved {name : Boxed.Process.ProgressiveName} (apart : Apart name) (state : name.State)
    {threshold : Fraction.Rational} (below : threshold ≤ apart.lowerSq) :
    Measure.ThresholdResolved (apart.normSqRange state) threshold :=
  Or.inl below

end Purelib.Data.CCL.Name.Boxed.Apart
end
