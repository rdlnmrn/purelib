module

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundarySources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeGeodesic
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.NominalBoundaryBalance

import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.BoundaryWord

import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeSourceSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.ComponentSources
import Purelib.Examples.RationalFunctions.MappedBoxSewing.SurfaceReference.NativeFrame
import Purelib.Examples.RationalFunctions.MappedBoxSewing.NativeFrame.Crossings

public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.Traces.SourcesChordsAnchorsSewing
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Cycle
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.Connectors
import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain.Jacobian.Boundary.SurfaceReference
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Core
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.NormalizedOutput
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.Relative
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCorners
import Purelib.Examples.RationalFunctions.MappedBoxSewing.PhysicalSources.RelativeCornersOutput

import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Geometry.Surfaces.Triangulation.Face.Planar
import Purelib.Topology.Surface.Triangulation.Quadrilateral
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.RationalFunctions.Curve.Turning
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.Base
import Purelib.Examples.RationalFunctions.MappedBoxSewing
public import Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange
public import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Integration.Program.Comparison
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Polynomial.Bounds.Horner
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Geometry.Plane.Metric.Connection.Scaled.Pullback
public import Purelib.Geometry.Plane.Point.RationalMap.ThirdDerivatives
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Plane.Metric.Field.Constant
public import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.Geometry.Plane.Metric.Euclidean
import Purelib.Geometry.Plane.Metric.Field.Pullback
public import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Plane.Metric.Gram
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Polynomial.Multivariate.Sparse
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement
import Purelib.Geometry.Rational.Box.Polynomial.Integral
import Purelib.Geometry.Surfaces.Triangulation.Face
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Geometry.Rational.Box.Polynomial.Rational.Source
import Purelib.Approximation.Gaussian.Name.Coherent
public import Purelib.Data.Gaussian.Basic
import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Integration.Program.Gaussian.Cached.Basic
import Purelib.Approximation.Gaussian.Equivalence

/-!
# Local positive frame density on the original radial chart
The original chart and pullback caches remain private in their parent, whose
bodies are needed for the actual finite determinant identity. The same signed
Jacobian is positive on the retained unit box and negative on another admitted
component of this same source metric. A local factor constructs the original
parameter map and frame there without asserting a positive global extension.
The retained scalar, map and frame caches are built once outside readers.
-/
open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
namespace CurvatureSource

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric
open Purelib.Geometry.Plane.Metric.Connection (Scaled)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Approximation.Gaussian.Arithmetic
open Jacobian.Boundary
open Jacobian.Boundary.SurfaceReference.NativeFrame.NominalBoundary
open Jacobian.Boundary.PhysicalSources
open Traces.Sources.Chords
open Purelib.Topology.Surface.Triangulation
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- Retain the genuine ordered third derivatives of the same original nonlinear chart once. -/
public def third := RationalMap.ThirdDerivatives.ofExpressions slopeExpressions

/-- The same original full-box map and flat target admit their actual nominal source metric. -/
public theorem source_admitted (point : Canonical) (inside : box.Contains point) :
    sourceMetric.Admitted (⟨point.re, point.im⟩ : Point Rational) :=
  physicalPullback.source_admitted (chartMapData 2 point inside) (chart_target_admitted 2 point inside)

/-- The original map fixes both retained metric chains and its genuine ordered third readings. -/
@[expose] public def Values (point : Canonical) (inside : box.Contains point) :=
  Metric.Curvature.Values flatConnection (chartMapData 2 point inside).image
      (chart_target_admitted 2 point inside) ×
    Metric.Curvature.Values sourceConnection (⟨point.re, point.im⟩ : Point Rational)
      (source_admitted point inside) × third.Values (chartMapData 2 point inside)

/-- Complete only the missing curvature and third stages from the same supplied original point banks. -/
@[expose] public def values (point : Canonical) (inside : box.Contains point) : Values point inside :=
  let target := Metric.Curvature.Values.ofData flatConnection (chartTargetData 2 point inside) rfl
  let source := Metric.Curvature.Values.ofExpressions sourceConnection ⟨point.re, point.im⟩
    (source_admitted point inside)
  let mapped := RationalMap.ThirdDerivatives.Values.ofPoint third (chartMapData 2 point inside)
  (target, source, mapped)

/-- The actual flat target curvature vanishes by its retained first and ordered second metric banks. -/
private theorem target_zero (point : Canonical) (inside : box.Contains point) :
    flatScaled.curvatureCoefficient.eval (Point.environment (chartMapData 2 point inside).image) = 0 := by
  let actual := (values point inside).1
  have first (direction : Fin 2) : actual.data.first.get direction = ⟨0, 0, 0, 0⟩ :=
    (actual.data.first_original direction).trans (Field.constant_derivative _ _ direction)
  have second (outer inner : Fin 2) : (actual.data.second.get outer).get inner = ⟨0, 0, 0, 0⟩ :=
    (actual.data.second_original outer inner).trans (Field.constant_secondDerivative _ _ outer inner)
  have zero := actual.curvature.gaussian_zero_of_first_second first second
  rewrite [flatScaled.curvature_eval actual.curvature, zero]
  ring1

/-- Genuine local density and actual third derivatives identify the same source curvature coefficient as zero. -/
public theorem coefficient_zero (point : Canonical) (inside : box.Contains point) :
    sourceScaled.curvatureCoefficient.eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) = 0 := by
  let actual := values point inside
  have positive : 0 < (1 : Rational) * (chartMapData 2 point inside).factor := by
    rewrite [(chartMapData 2 point inside).factor_original, Fraction.Field.one_mul]
    exact localFactor.density_positive _ (source_admitted point inside) inside
  have pullback : sourceScaled.curvatureCoefficient.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)) =
      1 * (chartMapData 2 point inside).factor *
        flatScaled.curvatureCoefficient.eval (Point.environment (chartMapData 2 point inside).image) :=
    Scaled.curvature_pullback_of_positive (chartMapData 2 point inside) physicalPullback
    third actual.2.2 actual.1.differential actual.2.1.differential flatScaled sourceScaled
    (flatFactor.density_defined _ (chart_target_admitted 2 point inside))
    (localFactor.density_defined _ (source_admitted point inside) inside)
    (flatFactor.density_positive _ (chart_target_admitted 2 point inside))
    (localFactor.density_positive _ (source_admitted point inside) inside)
    actual.1.curvature actual.2.1.curvature 1 (by decide) positive
  exact pullback.trans (by rewrite [target_zero point inside]; ring1)

/-- The original correction family and program integrate the same source metric's signed smooth curvature.

The source curvature coefficient is derived from both genuine curvature
chains and the actual nonlinear chart. Its whole-box zero reading transports
the already paid original reciprocal-family residuals without constructing
another family, programme, area fold or boundary observation.
-/
private theorem source_integrates : Family.Integrates (correctionFamily 2)
    (fun point => -(1 : Rational) * sourceScaled.curvatureCoefficient.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational)))
    (Family.reciprocalCurlScale correctionData) (correctionPrograms.get 2) := by
  have original := correction_integrates 2
  refine ⟨original.nonnegative, original.scale_le, original.sample, ?_⟩
  intro stage point inside
  rewrite [coefficient_zero point inside]
  exact original.residual stage point inside

/-- The same original curvature area observation retains the genuine whole-box Stokes controller. -/
private def area_stokes : NamedEquivalent
    (correctionAreas.get 2).name angularOutput.name := by
  let original := correctionLocals.get 2
  have first : correctionAreas.get 2 = original.area :=
    (Purelib.Data.Vector.Basic.vectorOfFn_apply _ 2).trans original.area_eq.symm
  have last : original.sides = angularOutput := original.sides_eq.trans (correction_sides 2).symm
  have before := Eq.ndrec (motive := fun output =>
    NamedEquivalent output.name original.area.name)
    (NamedEquivalent.refl original.area.name) first.symm
  have after := Eq.ndrec (motive := fun output =>
    NamedEquivalent original.sides.name output.name)
    (NamedEquivalent.refl original.sides.name) last
  exact before.trans (original.comparison.trans after)

/-- Each original signed occurrence has its intrinsic side or same-metric corner coefficient. -/
private def intrinsicCoefficient (corner : Bool) (side : Fin 4) : Rational → Canonical :=
  if corner then (Relative.Corners.Output.sourcePrepared side).turningCoefficient 1
  else Relative.Geodesic.coefficient side

/-- The same eight original programmes admit intrinsic geodesic sides and actual source-metric frame corners. -/
private theorem intrinsic_admitted (corner : Bool) (side : Fin 4) :
    (PhysicalSources.source corner side).program.Admits (intrinsicCoefficient corner side) := by
  cases corner with
  | false => exact Relative.Geodesic.admitted side
  | true => exact Relative.Corners.Output.program_admitted side

/-- Read the same complete already retained intrinsic-side or physical-corner observation. -/
private def intrinsicObservation : (corner : Bool) → (side : Fin 4) →
    RefinementProgram.Observation
      (PhysicalSources.source corner side).program
  | false, side => (Relative.Geodesic.comparisons.get side).1
  | true, side => Relative.Corners.Output.originalObservation side

/-- The intrinsic side view retains the entire original physical observation through its exact cache equation. -/
private theorem intrinsic_side (side : Fin 4) : intrinsicObservation false side =
    Relative.physicalObservations.get side :=
  Relative.Geodesic.comparison_observation side

/-- Every intrinsic occurrence keeps the same physical source head used by the original whole-eight fold. -/
private theorem intrinsic_head (corner : Bool) (side : Fin 4) :
    (intrinsicObservation corner side).output = PhysicalSources.Normalized.Output.physicalHead corner side := by
  cases corner with
  | false =>
    have same := congrArg (fun observation => observation.output) (intrinsic_side side)
    exact same.trans ((Relative.physicalObservations.get side).output_original.trans
      (PhysicalSources.Normalized.Output.physicalHead_original false side).symm)
  | true => exact Relative.Corners.Output.original_observation_head side

/-- The positive signed curvature head adopts the negative of that same original area observation. -/
private def positive := CoherentNamed.neg (correctionAreas.get 2)

/-- The same smooth curvature area cancels the genuine frame-form fold through their original Stokes controller. -/
private def curvature_frame : NamedEquivalent (CoherentNamed.add positive angularOutput).name
    (CoherentNamed.Coherence.exact 0).name :=
  (Congruence.coherentAdd_respects positive positive angularOutput (correctionAreas.get 2)
    (NamedEquivalent.refl positive.name) area_stokes.symm).trans
      (Neg.coherentAdd_neg_left (correctionAreas.get 2))

/-- The actual smooth-curvature and physical eight-source heads retain their common original period. -/
private def curvaturePhysical := CoherentNamed.add positive PhysicalSources.Normalized.Output.physicalOutput

/-- Smooth curvature and the same physical programmes derive the source-frame period reading.

The whole-box Stokes comparison is independently derived from actual
curvature residuals. It cancels the retained frame-form observation in the
original physical source decomposition. Both scanner inventories, the
signed source count and the original period remain unchanged.
-/
private def physical_curvature : NamedEquivalent curvaturePhysical.name relativePeriod.name :=
  (Congruence.coherentAdd_respects positive positive PhysicalSources.Normalized.Output.physicalOutput
    frameSourceHead (NamedEquivalent.refl positive.name)
      Relative.SourceSewing.source_meaning).trans
    ((Add.coherentAdd_assoc positive angularOutput relativePeriod).symm.trans
      ((Congruence.coherentAdd_respects (CoherentNamed.add positive angularOutput)
        (CoherentNamed.Coherence.exact 0) relativePeriod relativePeriod curvature_frame
          (NamedEquivalent.refl relativePeriod.name)).trans (Add.coherentAdd_zero_left relativePeriod)))

/-- The source curvature area supplies the same original frame/source head without discarding the signed period. -/
private def frame_area : NamedEquivalent frameSourceHead.name
    (CoherentNamed.add (correctionAreas.get 2) relativePeriod).name :=
  Congruence.coherentAdd_respects angularOutput (correctionAreas.get 2) relativePeriod relativePeriod
    area_stokes.symm (NamedEquivalent.refl relativePeriod.name)

/-- The full geometric residual keeps the source-frame charge, developed seam and both interior source folds. -/
private def curvatureResidual := CoherentNamed.add
  (CoherentNamed.add relativePeriod developedObserved.output)
  (CoherentNamed.add (CoherentNamed.neg eulerObserved.output) (CoherentNamed.neg canonicalFilled))

/-- Positive smooth curvature cancels only its actual frame-form contribution in the complete retained residual.

The original source-balance observation is kept intact. Its full developed
seam, independent Euler source and canonical-minus-filled interior remain
explicit beside the genuine source-frame period. No desired global balance,
zero count, frame charge or Euler/curvature relation is supplied as a premise.
-/
private def balance_curvature : NamedEquivalent (CoherentNamed.add positive balance.output).name
    curvatureResidual.name := by
  let tail := CoherentNamed.add (CoherentNamed.neg eulerObserved.output) (CoherentNamed.neg canonicalFilled)
  let charge := CoherentNamed.add relativePeriod developedObserved.output
  have core := (Congruence.coherentAdd_respects positive positive frameSourceHead
    (CoherentNamed.add (correctionAreas.get 2) relativePeriod) (NamedEquivalent.refl positive.name)
      frame_area).trans
    ((Add.coherentAdd_assoc positive (correctionAreas.get 2) relativePeriod).symm.trans
      ((Congruence.coherentAdd_respects (CoherentNamed.add positive (correctionAreas.get 2))
        (CoherentNamed.Coherence.exact 0) relativePeriod relativePeriod
        (Neg.coherentAdd_neg_left (correctionAreas.get 2)) (NamedEquivalent.refl relativePeriod.name)).trans
          (Add.coherentAdd_zero_left relativePeriod)))
  have source := Congruence.coherentAdd_respects positive positive balance.output frameResidual
    (NamedEquivalent.refl positive.name) balance_frame_residual
  have first := (Add.coherentAdd_assoc positive
    (CoherentNamed.add frameSourceHead developedObserved.output) tail).symm
  have second := (Add.coherentAdd_assoc positive frameSourceHead developedObserved.output).symm.trans
    (Congruence.coherentAdd_respects (CoherentNamed.add positive frameSourceHead) relativePeriod
      developedObserved.output developedObserved.output core (NamedEquivalent.refl developedObserved.output.name))
  exact source.trans (first.trans
    (Congruence.coherentAdd_respects (CoherentNamed.add positive
      (CoherentNamed.add frameSourceHead developedObserved.output)) charge tail tail second
        (NamedEquivalent.refl tail.name)))

/-- Transport the saved intrinsic controller only through its complete original physical-observation equation. -/
private def side_reading (side : Fin 4) : NamedEquivalent
    (Relative.Geodesic.comparisons.get side).1.output.name
    (CoherentNamed.add (Relative.observations.get side).output
      (Relative.frameObservations.get side).output).name :=
  Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name
    (CoherentNamed.add (Relative.observations.get side).output
      (Relative.frameObservations.get side).output).name)
    (Relative.Geodesic.comparisons.get side).2
    (congrArg (fun observation => observation.output)
      (Relative.Geodesic.comparison_observation side)).symm

/-- The ordered four-side addition reads the saved intrinsic, relative and frame observations and controllers. -/
private def sideAddition :=
  let retained := RefinementProgram.outputSum_add_ofObservations
    (fun side : Fin 4 => (PhysicalSources.source false side).program)
    (fun side => Relative.programs.get side) angularPrograms.get
    (fun side => (Relative.Geodesic.comparisons.get side).1.output)
    (fun side => (Relative.observations.get side).output)
    (fun side => (Relative.frameObservations.get side).output)
    (fun side => (Relative.Geodesic.comparisons.get side).1.output_original)
    (fun side => (Relative.observations.get side).output_original)
    (fun side => (Relative.frameObservations.get side).output_original)
    [0, 1, 2, 3] (fun side _ => side_reading side)
  retained.ofOutputs retained.first retained.second angularOutput
    retained.first_eq retained.second_eq angular_output_original

/-- The computed frame sum reads the same original retained whole angular observation. -/
private theorem side_frame_original : sideAddition.third = angularOutput := by
  dsimp only [sideAddition]
  exact (RefinementProgram.OutputSumAddition.ofOutputs_outputs _ _ _ _ _ _ _).2.2

/-- The saved intrinsic whole-side fold has its genuine relative-plus-original-frame meaning. -/
private def intrinsic_sides : NamedEquivalent sideAddition.first.name
    (CoherentNamed.add sideAddition.second angularOutput).name :=
  Eq.ndrec (motive := fun frame : CoherentNamed => NamedEquivalent sideAddition.first.name
    (CoherentNamed.add sideAddition.second frame).name) sideAddition.equivalent side_frame_original

/-- Smooth source curvature cancels the original frame contribution in the same intrinsic whole-side fold. -/
private def intrinsic_side_curvature : NamedEquivalent (CoherentNamed.add positive sideAddition.first).name
    sideAddition.second.name :=
  (Congruence.coherentAdd_respects positive positive sideAddition.first
    (CoherentNamed.add sideAddition.second angularOutput) (NamedEquivalent.refl positive.name) intrinsic_sides).trans
    ((coherentAdd_swap_assoc positive sideAddition.second angularOutput).trans
      ((Add.coherentAdd_assoc sideAddition.second positive angularOutput).trans
      ((Congruence.coherentAdd_respects sideAddition.second sideAddition.second
        (CoherentNamed.add positive angularOutput) (CoherentNamed.Coherence.exact 0)
        (NamedEquivalent.refl sideAddition.second.name) curvature_frame).trans
          (Add.coherentAdd_zero_right sideAddition.second))))

/-- The retained source-frame and extending-frame scanners derive the independent geometric Euler count. -/
private theorem source_euler : Relative.SourceSewing.sourceCount =
    Quadrilateral.disk.eulerCharacteristic := by
  have actual := Relative.SourceSewing.integer_balance
  rewrite [Jacobian.Cycle.signed_count_zero, Int.add_zero] at actual
  exact actual

/-- The same intrinsic eight-source and smooth-curvature observations have the independently constructed Euler reading.

Actual local metric and derivative laws admit the four retained physical
side programmes as intrinsic geodesic curvature. The original corner
programmes use those same metric frames and adjacent velocity anchors.
Their true scanner inventory and the independent surface Euler construction
identify the signed period; no integer is inferred from output equality.
-/
private def intrinsic_euler : NamedEquivalent curvaturePhysical.name
    (CoherentNamed.mul
      (CoherentNamed.Coherence.exact
        (Quadrilateral.disk.eulerCharacteristic : Canonical))
      Anchors.canonicalFolds.1).name :=
  Eq.ndrec (motive := fun count : Int => NamedEquivalent curvaturePhysical.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (count : Canonical))
      Anchors.canonicalFolds.1).name) physical_curvature source_euler

end CurvatureSource

end Purelib.Examples.RationalFunctions.MappedBoxSewing.FrameChange.Domain
