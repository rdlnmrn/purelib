module

import Purelib.RationalFunctions.Curve.Logarithm.Reversal

/-!
# Original oriented restrictions

An actual supplied original cell and its genuine reversal produce the entries
of a forward, backward, forward word on one independently compared edge.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.OrientedRestriction

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Logarithm
open Purelib.Geometry.Rational.Plane.Turn
open Path.Branch.Mixed
open Purelib.Integration.Partition renaming Interval → EndpointInterval

variable {curve : RationalCurve} {source target : BranchAt curve} {parameter : Rational}
variable (prepared : Turning.Prepared curve source.time target.time)
variable (whole : Path.Winding.Comparison prepared.edge parameter)
variable (cell : Cell prepared.differential source target) (reverse : Cell.Reversal cell)
variable (targetNonzero : curve.point target.time ≠ 0)
variable (strict : source.time < target.time)
variable (sourceInside : whole.interval.Contains source.time) (targetInside : whole.interval.Contains target.time)

/-- The original word retains the supplied cell and genuine reversal in order. -/
def word :
    Word.Oriented prepared.differential source [target, source, target] :=
  .cons (Cell.Oriented.forward cell)
    (.cons (Cell.Oriented.backward cell reverse)
      (.cons (Cell.Oriented.forward cell) (.nil target targetNonzero)))

/-- Distinct positions in the original three-occurrence word. -/
inductive Occurrence where
  | first | backward | last

/-- The actual original physical endpoints in occurrence order. -/
def intervals : Occurrence → EndpointInterval
  | .first => ⟨source.time, target.time⟩
  | .backward => ⟨target.time, source.time⟩
  | .last => ⟨source.time, target.time⟩

/-- Each entry reads its own retained original word occurrence once. -/
def entries : ∀ item, Entry (prepared.edge.restrict
    (intervals (source := source) (target := target) item).start
    (intervals (source := source) (target := target) item).finish) parameter
  | .first => Cell.Oriented.restrictionEntry prepared whole
      ((word prepared cell reverse targetNonzero).step ⟨0, by change 0 < 3; decide⟩) strict sourceInside targetInside
  | .backward => Cell.Oriented.restrictionEntry prepared whole
      ((word prepared cell reverse targetNonzero).step ⟨1, by change 1 < 3; decide⟩) strict targetInside sourceInside
  | .last => Cell.Oriented.restrictionEntry prepared whole
      ((word prepared cell reverse targetNonzero).step ⟨2, by change 2 < 3; decide⟩) strict sourceInside targetInside

/-- The three original occurrences join the prepared edge's endpoints. -/
theorem chain : EndpointInterval.Chain prepared.edge.start prepared.edge.stop
    ([Occurrence.first, .backward, .last].map (intervals (source := source) (target := target))) := by
  rw [prepared.edge_start, prepared.edge_stop]
  exact .cons (.cons (.cons (.nil _)))

/-- The mixed consumer compares every produced entry with the independent whole scan. -/
theorem crossings :
    ([Occurrence.first, .backward, .last].map (fun item =>
      (entries prepared whole cell reverse targetNonzero strict sourceInside targetInside item).crossings)).foldl
        Int.add 0 = whole.traversal.crossings :=
  restrictions_crossings whole _ (entries prepared whole cell reverse targetNonzero strict sourceInside targetInside) _
    (chain prepared)

/-- The first entry selects the clearance-backed original forward comparison. -/
theorem forward_selected :
    entries prepared whole cell reverse targetNonzero strict sourceInside targetInside .first =
      .forward (Path.Winding.Comparison.ofClearance (prepared.edge.restrict source.time target.time)
        whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)) :=
  Cell.Oriented.restrictionEntry_forward prepared whole cell strict sourceInside targetInside

/-- The middle entry selects the clearance-backed genuine descending reversal. -/
theorem backward_selected :
    entries prepared whole cell reverse targetNonzero strict sourceInside targetInside .backward =
      .descending (Path.Winding.Reversal.ofClearance (prepared.edge.restrict target.time source.time)
        whole.traversal.positive strict (whole.retained_clearance.restrict ⟨sourceInside.1, targetInside.2⟩)) :=
  Cell.Oriented.restrictionEntry_backward prepared whole cell reverse strict targetInside sourceInside

/-- Forward selection retains its supplied original map's initial endpoint. -/
theorem forward_first :
    (Cell.Oriented.map (Cell.Oriented.forward cell)).eval (Purelib.Data.Gaussian.Cast.Path.ofCoordinate 0) =
      Purelib.Data.Gaussian.Cast.Path.ofCoordinate (prepared.edge.restrict source.time target.time).start :=
  Cell.Oriented.restrictionEntry_first prepared (Cell.Oriented.forward cell)

/-- Backward selection retains the actual reversed map's final endpoint. -/
theorem backward_last :
    (Cell.Oriented.map (Cell.Oriented.backward cell reverse)).eval
      (Purelib.Data.Gaussian.Cast.Path.ofCoordinate 1) =
      Purelib.Data.Gaussian.Cast.Path.ofCoordinate (prepared.edge.restrict target.time source.time).stop :=
  Cell.Oriented.restrictionEntry_last prepared (Cell.Oriented.backward cell reverse)

end TestPurelib.Approximation.Gaussian.Logarithm.OrientedRestriction
