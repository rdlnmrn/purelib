module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayCurvature
import Purelib.Data.Rat.Interval.Bisection

/-! # Extend the actual whole-mesh overlay with a signed-curvature comparison -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay

open Purelib.Approximation.Gaussian.Observation (Request)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Interval.Bisection (midpoint)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {firstSpatial firstExtra lastSpatial lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}

/-- The curvature result following the original retained coverage attempt.

An unresolved original comparison already contains its full geometric
diagnostics. The accepted case extends its two actual verified cover
banks with the quantitative reading of that same common mesh.
-/
@[expose] public def Outcome.CurvatureResult
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (outcome : Outcome firstReading.mesh lastReading.mesh center .coverage) (request : Request) : Type _ :=
  match outcome with
  | .sewn _ _ images admitted candidate ⟨.closed _ _ incidence, ⟨left, right⟩⟩ =>
    match left, right with
    | .checked _ _ (.compared first), .checked _ _ (.compared last) =>
      CurvaturePayment (images := images) (admitted := admitted) (candidate := candidate)
        (incidence := incidence) first.covers last.covers first.covered last.covered firstReading lastReading request
    | _, _ => PUnit
  | _ => PUnit

/-- Inspect both original signed readings using the exact retained topology and the caller's error request. -/
public def Outcome.checkCurvature
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (outcome : Outcome firstReading.mesh lastReading.mesh center .coverage)
    (request : Request)
    (estimate : CurvatureEstimate := .observed) :
    outcome.CurvatureResult firstReading lastReading request := by
  cases outcome
  case sewn saved complete images admitted candidate report =>
    obtain ⟨status, reports⟩ := report
    cases status
    case closed closed gluing incidence =>
      obtain ⟨left, right⟩ := reports
      cases left
      case checked firstTarget firstReady firstReport =>
        cases firstReport
        case compared first =>
          cases right
          case checked lastTarget lastReady lastReport =>
            cases lastReport
            case compared last =>
              exact Overlay.checkCurvature (images := images) (admitted := admitted) (candidate := candidate)
                (incidence := incidence) first.covers last.covers first.covered last.covered firstReading lastReading
                request estimate
            all_goals exact PUnit.unit
          all_goals exact PUnit.unit
        all_goals exact PUnit.unit
      all_goals exact PUnit.unit
    all_goals exact PUnit.unit
  all_goals exact PUnit.unit

/-- Read a paid curvature certificate directly from an original whole-mesh result. -/
public def Outcome.paidCurvature
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (outcome : Outcome firstReading.mesh lastReading.mesh center .coverage) {request : Request}
    (result : outcome.CurvatureResult firstReading lastReading request) :
    Option { _bound : ReadingBound firstReading lastReading //
      (lastReading.value - firstReading.value) ^ 2 < request.targetSq } := by
  cases outcome
  case sewn saved complete images admitted candidate report =>
    obtain ⟨status, reports⟩ := report
    cases status
    case closed closed gluing incidence =>
      obtain ⟨left, right⟩ := reports
      cases left
      case checked firstTarget firstReady firstReport =>
        cases firstReport
        case compared first =>
          cases right
          case checked lastTarget lastReady lastReport =>
            cases lastReport
            case compared last =>
              exact CurvaturePayment.paidBound (images := images) (admitted := admitted)
                (candidate := candidate) (incidence := incidence) result
            all_goals exact none
          all_goals exact none
        all_goals exact none
      all_goals exact none
    all_goals exact none
  all_goals exact none

/-- Compute an original closed-mesh comparison and pay its original signed curvature difference.

The result keeps the full original overlay, and the curvature stage
reuses its actual accepted projected cover reports. A successful bound
compares the two original readings in the same rational full-turn
quadrature and is tested strictly against the requested squared error.
-/
public def compareCurvature
    (firstReading : CurvatureReading first firstSpatial firstExtra quarter)
    (lastReading : CurvatureReading last lastSpatial lastExtra quarter)
    (request : Request)
    (estimate : CurvatureEstimate := .observed)
    (center : Vector3 Rational := ⟨midpoint (box.axis 0), midpoint (box.axis 1), midpoint (box.axis 2)⟩) :
    (outcome : Outcome firstReading.mesh lastReading.mesh center .coverage) ×
      outcome.CurvatureResult firstReading lastReading request :=
  let outcome := compare firstReading.mesh lastReading.mesh .coverage center
  ⟨outcome,
    Outcome.checkCurvature firstReading lastReading outcome request estimate⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay
