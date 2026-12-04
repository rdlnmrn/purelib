module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison

/-!
# Projected comparison of a finite mesh return

The forward and return samples keep their actual crossing brackets.
Their comparison in the source partition uses the same saved first
evaluation and retains the original ordered pieces of the joining
segment when its residual allowance passes.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction renaming abs → ratAbs
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open SecantRanges (SegmentResidual)
open SectionVolume (ObservationComparison ObservationComparisonOutcome)

variable {box : Box} {leftInput rightInput : SectionInput box} {equation : Sparse Rational 3}
  {left : Prepared leftInput equation} {right : Prepared rightInput equation}
  {leftProposal : MeshProposal left.flat.source} {rightProposal : MeshProposal right.flat.source}
  {leftMesh : SectionMesh leftProposal} {rightMesh : SectionMesh rightProposal}
  {index : Fin left.flat.faceCount} {weights : Fin 3 → Rational} {depth returnDepth : Nat}
  {seed : FaceLift left index weights}

set_option genInjectivity false in
/-- The checked source-mesh comparison of the two retained physical samples of a finite return. -/
public inductive ReturnComparison (step : Transition leftMesh rightMesh seed depth)
    (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
    (saved : SecantRanges equation box) where
  /-- The original forward sample did not pass the source partition's clearance. -/
  | sourceUncovered (failed : ¬ ratAbs step.sample.bracket.lowerValue < left.clearance.margin)
  /-- Both observations fit the source clearance but the retained whole-segment allowance did not. -/
  | segmentUncovered (covered : ratAbs step.sample.bracket.lowerValue < left.clearance.margin)
      (origin : LocatedFace left step.sample.point)
      (origin_eq : origin =
        left.locateNearFace step.sample.point step.sample.inside (step.sample.value_eq ▸ covered))
      (attempt : SegmentResidual saved step.sample.point returned.sample.point
        ⟨step.sample.bracket.lowerValue, step.sample.value_eq⟩)
      (unresolved : ¬ attempt.bound < left.clearance.margin)
  /-- The exact source observations have the retained ordered split and paid coordinate differences. -/
  | certified (covered : ratAbs step.sample.bracket.lowerValue < left.clearance.margin)
      (origin : LocatedFace left step.sample.point)
      (origin_eq : origin =
        left.locateNearFace step.sample.point step.sample.inside (step.sample.value_eq ▸ covered))
      (comparison : ObservationComparison left.clearance saved
        ⟨step.sample.bracket.lowerValue, step.sample.value_eq⟩ origin.original returned.target.original)

/-- Compare the same finite forward and return observations in the original source partition.

The return has already recovered a source location. The forward
observation is located in that same source partition using its saved
value. The original two locations then drive the exact finite segment
comparison.
-/
public def compareReturn (step : Transition leftMesh rightMesh seed depth)
    (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
    (saved : SecantRanges equation box) : step.ReturnComparison returned saved :=
  if covered : ratAbs step.sample.bracket.lowerValue < left.clearance.margin then
    let origin := left.locateNearFace step.sample.point step.sample.inside (step.sample.value_eq ▸ covered)
    match left.sections.compareObservations left.sectionsReady left.proper left.clearance left.checkedFaces
        saved ⟨step.sample.bracket.lowerValue, step.sample.value_eq⟩ origin.original returned.target.original with
    | .uncovered attempt unresolved => .segmentUncovered covered origin rfl attempt unresolved
    | .certified comparison => .certified covered origin rfl comparison
  else
    .sourceUncovered covered

/-- Compare a finite return with the exact source face of the original admitted observation.

The forward leg uses that observation's retained face coordinates as
its seed. The comparison retains the original observation separately
from the two actual crossing samples of the round trip.
-/
public def compareLocatedReturn {point : Fin 3 → Rational} (origin : LocatedFace left point)
    (step : Transition leftMesh rightMesh origin.lift depth)
    (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
    (saved : SecantRanges equation box) (firstValue : { value : Rational // value = equation.eval point }) :
    ObservationComparisonOutcome left.clearance saved firstValue origin.original returned.target.original :=
  left.sections.compareObservations left.sectionsReady left.proper left.clearance left.checkedFaces
    saved firstValue origin.original returned.target.original

/-- A certified original-observation return bounds the difference of the actual original mesh coordinates. -/
public theorem locatedReturn_distance {point : Fin 3 → Rational} (origin : LocatedFace left point)
    (step : Transition leftMesh rightMesh origin.lift depth)
    (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
    {saved : SecantRanges equation box} {firstValue : { value : Rational // value = equation.eval point }}
    (comparison : ObservationComparison left.clearance saved firstValue origin.original returned.target.original)
    (axis : Fin 3) :
    ratAbs (spatialCoordinate (left.linearPosition origin.index origin.coordinates.val) axis -
      spatialCoordinate (left.linearPosition returned.target.index returned.target.coordinates.val) axis) ≤
        comparison.rates.get axis := by
  have read {originalPoint : Fin 3 → Rational} (face : LocatedFace left originalPoint) :
      spatialCoordinate (left.linearPosition face.index face.coordinates.val) axis =
        face.original.projectedCoordinate axis := by
    have exactPoint : face.original.projectedPosition =
        left.linearPosition face.index face.coordinates.val := face.linearPosition_eq
    rw [← exactPoint, face.original.projectedPosition_eq, spatialCoordinate_assembled]
  rw [read origin, read returned.target]
  exact comparison.distance axis

set_option genInjectivity false in
/-- Retain each completed stage of a bounded round trip based at an original admitted observation. -/
public inductive RoundTripOutcome {point : Fin 3 → Rational}
    (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (origin : LocatedFace left point) (forwardDepth returnDepth : Nat) (saved : SecantRanges equation box)
    (firstValue : { value : Rational // value = equation.eval point }) where
  /-- The actual initial sampled bracket missed the target clearance. -/
  | forwardUncovered (sample : origin.lift.CrossingSample forwardDepth)
      (failed : ¬ ratAbs sample.bracket.lowerValue < right.clearance.margin)
  /-- The actual return sampled bracket missed the source clearance. -/
  | returnUncovered (step : Transition leftMesh rightMesh origin.lift forwardDepth)
      (sample : step.target.lift.CrossingSample returnDepth)
      (failed : ¬ ratAbs sample.bracket.lowerValue < left.clearance.margin)
  /-- Both transitions succeeded but the left segment comparison did not meet its clearance. -/
  | segmentUncovered (step : Transition leftMesh rightMesh origin.lift forwardDepth)
      (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
      (attempt : SegmentResidual saved point returned.sample.point firstValue)
      (failed : ¬ attempt.bound < left.clearance.margin)
  /-- Both original transitions and the source face coordinate comparison are retained. -/
  | certified (step : Transition leftMesh rightMesh origin.lift forwardDepth)
      (returned : Transition rightMesh leftMesh step.target.lift returnDepth)
      (comparison : ObservationComparison left.clearance saved firstValue origin.original returned.target.original)

/-- Check the bounded round trip from the original located face using the two requested finite depths. -/
public def roundTrip {point : Fin 3 → Rational}
    (leftMesh : SectionMesh leftProposal) (rightMesh : SectionMesh rightProposal)
    (origin : LocatedFace left point) (forwardDepth returnDepth : Nat) (saved : SecantRanges equation box)
    (firstValue : { value : Rational // value = equation.eval point }) :
    RoundTripOutcome leftMesh rightMesh origin forwardDepth returnDepth saved firstValue :=
  match origin.lift.transition leftMesh rightMesh forwardDepth with
  | .uncovered sample failed => .forwardUncovered sample failed
  | .covered step =>
    match step.returnToSource returnDepth with
    | .uncovered sample failed => .returnUncovered step sample failed
    | .covered returned =>
      match compareLocatedReturn origin step returned saved firstValue with
      | .uncovered attempt failed => .segmentUncovered step returned attempt failed
      | .certified comparison => .certified step returned comparison

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift.Transition
