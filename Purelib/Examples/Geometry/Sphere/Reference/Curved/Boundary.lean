module

import Purelib.Geometry.Plane.Metric.Field.Pullback

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Geometry.Plane.Metric.Connection.Scaled
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.RationalFunctions.Curve.Turning.Map
import Purelib.Geometry.Plane.Metric.Connection.Geodesic
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Source
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric.Refinement
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Plane.Point.RationalMap.Composition
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Source
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Pullback
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.LinearAlgebra.Coordinates2.Matrix.RationalFunctions
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.RationalForm.Curve
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.RationalFunctions.Curve.Substitution

import Purelib.Integration.Program.Comparison
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Field
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Geometry.Plane.RationalForm
import Purelib.Geometry.Plane.Metric.Curvature.Values
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation
import Purelib.Geometry.Surfaces.Atlas

import Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Transport
public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Jets

/-!
# Reference Curved Boundary on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian
open Basic (Canonical)

/-- The same original reference input reads each actual native curved-cell vertex. -/
public theorem boundary_native_point (face : Fin 8) (position : Fin 3) :
    (Reference.inputs face).points position = Cells.cornerPoint ⟨face, position⟩ := by
  rewrite [input_points, Reference.point_original]
  rfl

/-- The retained original radial/arc/radial position curves have their actual numbered native face endpoints.

All denominator domains are those of the same original curve objects.
The normalized start and stop parameters are zero and one. No tangent,
turn, coverage or common metric statement is part of this assignment.
-/
private theorem boundary_side_endpoints (face : Fin 8) :
    (Reference.inputs face).SideEndpoints (fun side => Cells.boundaryCurve boundaries ⟨face, side⟩)
      (fun _ => 0) (fun _ => 1)
      (fun side time => (Cells.boundaryCurve boundaries ⟨face, side⟩).denominatorAt time ≠ 0) := by
  apply FaceData.SideEndpoints.ofReadbacks (fun _ _ domain => domain)
    (fun side => Cells.boundary_defined boundaries ⟨face, side⟩ 0)
    (fun side => Cells.boundary_defined boundaries ⟨face, side⟩ 1)
  · intro side
    have point := (Cells.boundary_point_endpoints boundaries ⟨face, side⟩).1.trans
      (boundary_native_point face side).symm
    exact Basic.ext (congrArg Point.x point) (congrArg Point.y point)
  · intro side
    have point := (Cells.boundary_point_endpoints boundaries ⟨face, side⟩).2.trans
      (boundary_native_point face (Corner.nextPosition side)).symm
    exact Basic.ext (congrArg Point.x point) (congrArg Point.y point)

end Purelib.Examples.Geometry.Sphere.Reference.Curved

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

open Purelib.Data.Gaussian
open Basic (Canonical)

open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Surface
open Purelib.Topology.Surface.Triangulation renaming Corner → Occurrence
open Purelib.Geometry.Triangles.Metric (Sector)

/-- The actual old curved germ selects its outgoing and negative incoming derivatives from the same original sides.

The normalized parameters zero and one belong to the retained original
side domains. Its nominal face/corner, full derivative spine, native base
and pointwise metric remain unchanged. Both endpoints are physical side
points; the germ's glyph endpoints remain base plus its actual rays.
-/
private theorem boundary_germ_assignment (quarter : Quadrant) (selected : Fin 2) :
    let occurrence : Occurrence Triangulation.Octahedron.owner := ⟨Cells.primaryFace quarter, position selected⟩
    let curves := fun side => Cells.boundaryCurve boundaries ⟨occurrence.face, side⟩
    let derivatives := fun side => Curvature.Faces.faceDifferential ⟨occurrence.face, side⟩
    let cached := Sector.ofCorner ((sourceGerms.get quarter).get selected)
    cached = Sector.ofCorner (((germs metricData).get quarter).get selected) ∧
      cached.base = (Reference.inputs occurrence.face).points occurrence.position ∧
      (metricData.get (vertexQuarter quarter selected)).form =
        metric.formAt ((Reference.inputs occurrence.face).points occurrence.position) ∧
      (curves occurrence.position).denominatorAt 0 ≠ 0 ∧
      (curves (Occurrence.previousPosition occurrence.position)).denominatorAt 1 ≠ 0 ∧
      (curves occurrence.position).point 0 = ⟨cached.1.x, cached.1.y⟩ ∧
      (curves (Occurrence.previousPosition occurrence.position)).point 1 = ⟨cached.1.x, cached.1.y⟩ ∧
      cached.corner.left = (⟨((derivatives occurrence.position).tangent 0).re,
        ((derivatives occurrence.position).tangent 0).im⟩ : Point Rational) ∧
      cached.corner.right = (⟨(-((derivatives (Occurrence.previousPosition occurrence.position)).tangent 1)).re,
        (-((derivatives (Occurrence.previousPosition occurrence.position)).tangent 1)).im⟩ : Point Rational) := by
  intro occurrence curves derivatives cached
  have assigned := Curved.boundary_side_endpoints occurrence.face
  have first := assigned.outgoing occurrence.position
  have last := assigned.incoming occurrence.position
  have native : (Reference.inputs occurrence.face).points occurrence.position =
      Quadrant.axis (vertexQuarter quarter selected) :=
    (Curved.boundary_native_point occurrence.face occurrence.position).trans (corner_points quarter selected).1
  have base : cached.base = (Reference.inputs occurrence.face).points occurrence.position := native.symm
  have form := (metricData.get (vertexQuarter quarter selected)).form_eq.trans
    (congrArg metric.formAt native.symm)
  have rays : cached.corner.left = (⟨((derivatives occurrence.position).tangent 0).re,
      ((derivatives occurrence.position).tangent 0).im⟩ : Point Rational) ∧
      cached.corner.right = (⟨(-((derivatives (Occurrence.previousPosition occurrence.position)).tangent 1)).re,
        (-((derivatives (Occurrence.previousPosition occurrence.position)).tangent 1)).im⟩ : Point Rational) := by
    rcases (by decide : ∀ index : Fin 2, index = 0 ∨ index = 1) selected with rfl | rfl
    · constructor
      · dsimp only [derivatives, occurrence, position, Curvature.Faces.faceDifferential, Cells.boundaryCurve]
        rewrite [Cells.quadrant_primary, Curvature.Faces.boundaryDifferentials_original]
        exact (source_endpoint_rays quarter).1
      · dsimp only [derivatives, occurrence, position, Curvature.Faces.faceDifferential, Cells.boundaryCurve]
        rewrite [Cells.quadrant_primary, Curvature.Faces.boundaryDifferentials_original]
        exact (source_endpoint_rays quarter).2.1
    · constructor
      · dsimp only [derivatives, occurrence, position, Curvature.Faces.faceDifferential, Cells.boundaryCurve]
        rewrite [Cells.quadrant_primary, Curvature.Faces.boundaryDifferentials_original]
        exact (source_endpoint_rays quarter).2.2.1
      · dsimp only [derivatives, occurrence, position, Curvature.Faces.faceDifferential, Cells.boundaryCurve]
        rewrite [Cells.quadrant_primary, Curvature.Faces.boundaryDifferentials_original]
        exact (source_endpoint_rays quarter).2.2.2
  have point := congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Canonical)) base.symm
  exact ⟨rfl, base, form, first.2.1, last.2.1, first.2.2.trans point, last.2.2.trans point, rays⟩

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical

namespace Intrinsic

/-- The proper cap arc uses exactly its original face and sector quotient differential. -/
private theorem arc_differential (quarter : Quadrant) :
    (SideSources.capDifferentials quarter).get 1 =
      (preparations.get (Cells.quadrant (Cells.primaryFace quarter))).differential :=
  Faces.arc_differential (Cells.primaryFace quarter)

/-- The original velocity curve is the same formal tangent curve at the actual cap occurrence. -/
private theorem arc_velocity_curve (quarter : Quadrant) :
    Ordinary.curves (Cells.quadrant (Cells.primaryFace quarter)) =
      ((SideSources.capDifferentials quarter).get 1).tangentCurve :=
  (Ordinary.curves_original _).trans (congrArg
    (fun data : ((SideSources.capCurves quarter).get 1).Differential => data.tangentCurve)
    (arc_differential quarter)).symm

/-- Adopt the whole original arc velocity preparation at its true cap tangent-curve index.

The index equation comes from the retained source differential. Its original
acceleration differential, cleared edge and all parameter data are retained;
no tangent curve, preparation, derivative bank or observation is rebuilt.
-/
private def arcTangent (quarter : Quadrant) :
    Prepared ((SideSources.capDifferentials quarter).get 1).tangentCurve 0 1 :=
  (Ordinary.velocityPreparations.get (Cells.quadrant (Cells.primaryFace quarter))).cast
    (arc_velocity_curve quarter)

/-- The arc adoption preserves the complete original velocity preparation. -/
private theorem arcTangent_original (quarter : Quadrant) :
    HEq (arcTangent quarter)
      (Ordinary.velocityPreparations.get (Cells.quadrant (Cells.primaryFace quarter))) :=
  Prepared.cast_original _ (arc_velocity_curve quarter)

/-- The same original saved acceleration is read at the actual cap arc occurrence. -/
private theorem arc_acceleration (quarter : Quadrant) (time : Rational) :
    (arcTangent quarter).differential.tangent time =
      (Ordinary.differentials.get (Cells.quadrant (Cells.primaryFace quarter))).tangent time := by
  have first : (arcTangent quarter).differential.tangent time =
      ((Ordinary.velocityPreparations.get (Cells.quadrant (Cells.primaryFace quarter))).differential.cast
        (arc_velocity_curve quarter)).tangent time := by
    dsimp only [arcTangent]
    exact congrArg
      (fun data : ((SideSources.capDifferentials quarter).get 1).tangentCurve.Differential => data.tangent time)
      (Prepared.cast_differential _ (arc_velocity_curve quarter))
  have second := (Ordinary.velocityPreparations.get
    (Cells.quadrant (Cells.primaryFace quarter))).differential.cast_tangent (arc_velocity_curve quarter) time
  have last := congrArg
    (fun data : (Ordinary.curves (Cells.quadrant (Cells.primaryFace quarter))).Differential => data.tangent time)
    (Ordinary.velocityPreparations_original (Cells.quadrant (Cells.primaryFace quarter)))
  exact first.trans (second.trans last)

/-- Adopt supplied original descending-chord velocity preparations before building only missing second jets.

The stored finite column is indexed by the same original quotient
differentials. The missing branch invokes the existing preparation factory
once per tangent curve; programmes, source preparations and observations
are neither inputs to a new producer nor reconstructed.
-/
private def chordTangents
    (saved : Option (DependentVector (fun quarter : Quadrant =>
      Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1))) :
    DependentVector (fun quarter : Quadrant =>
      Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) :=
  match saved with
  | some actual => actual
  | none => .ofFn fun quarter => Prepared.ofCurve (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1

/-- A complete supplied velocity column is returned unchanged before any missing second jet is prepared. -/
private theorem chordTangents_some (saved : DependentVector (fun quarter : Quadrant =>
    Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1)) :
    chordTangents (some saved) = saved := by rfl

/-- The actual descending quotient velocity has its original constant signed endpoint displacement. -/
private theorem chord_velocity (quarter : Quadrant) (time : Rational) :
    (SideSources.reversedDifferentials.get quarter).tangent time =
      -(Sector.base (Quadrant.next quarter) - Sector.base quarter) :=
  (SideSources.reversed_tangent quarter time).trans (congrArg Neg.neg (Curved.chord_velocity quarter (1 - time)))

/-- Both true descending chord endpoints determine a nonzero original velocity. -/
private theorem chord_nonzero (quarter : Quadrant) (time : Rational) :
    (SideSources.reversedDifferentials.get quarter).tangent time ≠ 0 := by
  have each : ∀ quarter : Quadrant,
      -(Sector.base (Quadrant.next quarter) - Sector.base quarter) ≠ (0 : Canonical) := by decide
  intro zero
  exact each quarter ((chord_velocity quarter time).symm.trans zero)

/-- The same supplied second jet reads zero on the actual constant-velocity tangent curve.

The finite proper-interval identity compares the retained velocity curve
with a proof-only constant reference. Both genuine denominator domains and
the actual supplied acceleration differential remain explicit. No derivative
is inferred by differentiating a pointwise equality or by replacing its owner.
-/
private theorem chord_acceleration (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) (time : Rational) :
    tangent.differential.tangent time = 0 := by
  let value := -(Sector.base (Quadrant.next quarter) - Sector.base quarter)
  let reference := Line.segment value value
  let original := Differential.ofCurve reference
  have referencePoint (parameter : Rational) : reference.point parameter = value := by
    rewrite [Line.segment_point]
    apply Canonical.ext <;> ring1
  have point (parameter : Rational) :
      (SideSources.reversedDifferentials.get quarter).tangentCurve.point parameter = value :=
    ((SideSources.reversedDifferentials.get quarter).tangentCurve_point parameter).trans
      (chord_velocity quarter parameter)
  have defined (parameter : Rational) :
      (SideSources.reversedDifferentials.get quarter).tangentCurve.denominatorAt parameter ≠ 0 :=
    (SideSources.reversedDifferentials.get quarter).tangentCurve_defined parameter
      (gauge_chord_defined quarter parameter)
  have actual := Differential.tangent_eq_of_interval original tangent.differential 0 1 (by decide)
    (fun parameter _ _ => ⟨Line.segment_defined value value parameter, defined parameter,
      (point parameter).trans (referencePoint parameter).symm⟩)
    time (Line.segment_defined value value time) (defined time)
  exact actual.trans ((Line.segment_tangent value value original time).trans
    (by
      apply Canonical.ext
      · change value.re - value.re = (0 : Rational)
        ring1
      · change value.im - value.im = (0 : Rational)
        ring1))

/-- The original descending tangent preparation has genuinely zero ordinary turning. -/
private theorem chord_ordinary_zero (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) (time : Rational) :
    tangent.turningCoefficient 1 time = 0 := by
  have actual := tangent.turningCoefficient_unit 1 time
  have zero : tangent.tangent 1 time = (0 : Pair Rational 1) :=
    Pair.ext (congrArg Canonical.re (chord_acceleration quarter tangent time))
      (congrArg Canonical.im (chord_acceleration quarter tangent time))
  rewrite [zero] at actual
  apply actual.trans
  apply Canonical.ext
  · change (_ * 0 - _ * 0) / _ = (0 : Rational)
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  · rfl

end Intrinsic

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane
open Purelib.Geometry.Plane.Metric.Connection
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Reference.Seams.RadialStrips.Chords.Pairs
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

namespace Intrinsic

/-- The proper original cap arc has its true intrinsic coefficient from the same source and saved acceleration. -/
private def arcCoefficient (quarter : Quadrant) : Rational → Canonical :=
  Geodesic.curveCoefficient densityFactor connectionExpressions ((SideSources.capDifferentials quarter).get 1)
    (arcTangent quarter) rfl

/-- The actual arc intrinsic quotient vanishes by its independently retained ordinary-plus-connection law. -/
private theorem arc_zero (quarter : Quadrant) (time : Rational) : arcCoefficient quarter time = 0 := by
  have velocity := congrArg
    (fun data : ((SideSources.capCurves quarter).get 1).Differential => data.tangent time)
    (arc_differential quarter)
  dsimp only [arcCoefficient, Geodesic.curveCoefficient]
  rewrite [velocity, arc_acceleration]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (Reference.Seams.CutMaps.arc_intrinsic_zero (Cells.quadrant (Cells.primaryFace quarter)) time)

/-- The same old constant programme admits genuine intrinsic arc curvature without constructing another source. -/
private theorem arc_admitted (quarter : Quadrant) : Phases.Source.program.Admits (arcCoefficient quarter) :=
  Phases.Source.zero_admitted.congr (fun time _ _ => (arc_zero quarter time).symm)

/-- The original positive kernel admits the ordinary turning of the exact retained cap arc tangent preparation. -/
private theorem arc_ordinary_admitted (quarter : Quadrant) :
    Circle.Source.program.Admits ((arcTangent quarter).turningCoefficient 1) := by
  apply Circle.Source.admitted.congr
  intro time _ _
  have same := Prepared.turningCoefficient_heq (arc_velocity_curve quarter)
    (Ordinary.velocityPreparations.get (Cells.quadrant (Cells.primaryFace quarter))) (arcTangent quarter)
    (arcTangent_original quarter).symm 1 time
  exact (Circle.kernel_eval time).trans
    ((same.symm.trans (Ordinary.coefficient (Cells.quadrant (Cells.primaryFace quarter)) time))).symm

/-- The proper original descending chord has its genuine intrinsic quotient on its supplied second-jet preparation. -/
private def chordCoefficient (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) : Rational → Canonical :=
  Geodesic.curveCoefficient densityFactor connectionExpressions (SideSources.reversedDifferentials.get quarter)
    tangent rfl

/-- The unchanged old positive chord programme admits the actual nonzero intrinsic geodesic coefficient.

The same nominal sphere metric, connection point caches and true constant
source velocity enter the existing zero-ordinary admission constructor.
Only the actual ordinary tangent coefficient vanishes; its independent
connection coefficient and original programme remain nonzero operands.
-/
private theorem chord_admitted (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) :
    SideSources.chordProgram.Admits (chordCoefficient quarter tangent) :=
  Geodesic.Source.admitted_of_ordinary_zero (factor := densityFactor)
    (expressions := connectionExpressions) (SideSources.reversedDifferentials.get quarter) tangent rfl
    { metricAdmitted := fun time _ _ => metric_admitted
        ⟨((SideSources.reversedChords quarter).point time).re,
          ((SideSources.reversedChords quarter).point time).im⟩
      data := fun time _ _ => (values
        ⟨((SideSources.reversedChords quarter).point time).re,
          ((SideSources.reversedChords quarter).point time).im⟩).data
      retained := fun time _ _ => (values
        ⟨((SideSources.reversedChords quarter).point time).re,
          ((SideSources.reversedChords quarter).point time).im⟩).retained
      connections := fun time _ _ => (values
        ⟨((SideSources.reversedChords quarter).point time).re,
          ((SideSources.reversedChords quarter).point time).im⟩).connection
      differentials := fun time _ _ => (values
        ⟨((SideSources.reversedChords quarter).point time).re,
          ((SideSources.reversedChords quarter).point time).im⟩).differential
      defined := fun time _ _ => gauge_chord_defined quarter time
      nonzero := fun time _ _ => chord_nonzero quarter time }
    scaled SideSources.chordProgram
    (SideSources.reversed_admitted quarter) (fun time _ _ => chord_ordinary_zero quarter tangent time)

/-- The proper cap arc retains its genuine nonzero source velocity from the same old sector velocity curve. -/
private theorem arc_nonzero (quarter : Quadrant) (time : Rational) :
    ((SideSources.capDifferentials quarter).get 1).tangent time ≠ 0 := by
  have velocity := congrArg
    (fun data : ((SideSources.capCurves quarter).get 1).Differential => data.tangent time)
    (arc_differential quarter)
  intro zero
  exact Ordinary.nonzero (Cells.quadrant (Cells.primaryFace quarter)) time
    ((Ordinary.point_original _ time).trans (velocity.symm.trans zero))

/-- The actual cap arc keeps both its nonzero ordinary and connection terms in the true intrinsic decomposition. -/
private theorem arc_decomposition (quarter : Quadrant) (time : Rational) :
    arcCoefficient quarter time = (arcTangent quarter).turningCoefficient 1 time +
      RationalForm.coefficient scaled.forms ((SideSources.capCurves quarter).get 1)
        ((SideSources.capDifferentials quarter).get 1) time :=
  Geodesic.curve_decomposition (source := (SideSources.capDifferentials quarter).get 1)
    (tangent := arcTangent quarter) (original := rfl) (factor := densityFactor) (time := time)
    (values ⟨(((SideSources.capCurves quarter).get 1).point time).re,
      (((SideSources.capCurves quarter).get 1).point time).im⟩).differential scaled
    (cap_source_defined quarter 1 time) (arc_nonzero quarter time)

/-- The actual descending chord retains its original source curve, second jet and nonzero connection term. -/
private theorem chord_decomposition (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) (time : Rational) :
    chordCoefficient quarter tangent time = tangent.turningCoefficient 1 time +
      RationalForm.coefficient scaled.forms (SideSources.reversedChords quarter)
        (SideSources.reversedDifferentials.get quarter) time :=
  Geodesic.curve_decomposition (source := SideSources.reversedDifferentials.get quarter)
    (tangent := tangent) (original := rfl) (factor := densityFactor) (time := time)
    (values ⟨((SideSources.reversedChords quarter).point time).re,
      ((SideSources.reversedChords quarter).point time).im⟩).differential scaled
    (gauge_chord_defined quarter time) (chord_nonzero quarter time)

/-- The original descending chord's intrinsic coefficient is its true positive rational kernel, rather than zero. -/
private theorem chord_value (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1) (time : Rational) :
    chordCoefficient quarter tangent time = (⟨1 / (1 - time + time * time), 0⟩ : Canonical) := by
  have actual := chord_decomposition quarter tangent time
  rewrite [chord_ordinary_zero, Basic.zero_add, SideSources.reversed_coefficient] at actual
  exact actual

end Intrinsic

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

section Boundary

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Reference.Seams.RadialStrips.Chords.Pairs
open Reference.Seams.CutMaps.Source

namespace Intrinsic

/-- Adopt a supplied original zero observation before completing only its missing standalone view.

The missing branch retains the same old exact programme and completed
head. Only its standalone geometric stream and head-to-geometry factor
are completed once; the original exact-zero controller is left unchanged.
-/
public def zeroObservation (saved : Option Phases.Source.program.Observation) : Phases.Source.program.Observation :=
  match saved with
  | some actual => actual
  | none =>
      let geometric := Phases.Source.program.geometric
      let compared := Comparison.output_equivalent_geometric_ofObservations Phases.Source.program
        Phases.Source.output geometric rfl rfl
      RefinementProgram.Observation.ofCaches Phases.Source.program Phases.Source.output geometric rfl rfl compared rfl

/-- A supplied complete zero observation is returned before either missing factor is built. -/
private theorem zeroObservation_some (saved : Phases.Source.program.Observation) :
    zeroObservation (some saved) = saved := by rfl

/-- Actual intrinsic arc admission compares the three same original complete source observations.

The ordinary and connection coefficients remain separate nonzero terms.
The original source differential and saved acceleration derive their
addition before the existing finite admission comparison consumes all
three completed heads, geometric streams and controllers.
-/
private def arcComparison (quarter : Quadrant) (zero : Phases.Source.program.Observation) :
    NamedEquivalent zero.output.name
      (CoherentNamed.add Descending.kernelObservation.output
        Descending.arcObservation.output).name :=
  (arc_admitted quarter).add_output_equivalent_ofObservations (arc_ordinary_admitted quarter)
    (SideSources.cap_admitted quarter 1) (fun time _ _ => arc_decomposition quarter time)
    zero Descending.kernelObservation
    Descending.arcObservation

/-- Actual intrinsic chord admission adopts the original chord observation in both of its genuine source roles.

The supplied second jet proves zero ordinary tangent turning. Its positive
connection and intrinsic coefficient remain the original nonzero chord
programme; the complete saved chord controller is passed directly in both
positions, with the independently retained zero observation between them.
-/
private def chordComparison (quarter : Quadrant)
    (tangent : Prepared (SideSources.reversedDifferentials.get quarter).tangentCurve 0 1)
    (zero : Phases.Source.program.Observation) :
    NamedEquivalent sourceObservation.output.name (CoherentNamed.add zero.output sourceObservation.output).name :=
  (chord_admitted quarter tangent).add_output_equivalent_ofObservations
    (Phases.Source.zero_admitted.congr (fun time _ _ => (chord_ordinary_zero quarter tangent time).symm))
    (SideSources.reversed_admitted quarter) (fun time _ _ => chord_decomposition quarter tangent time)
    sourceObservation zero sourceObservation

/-- Retain the one genuinely missing zero observation, shared by both proper cap source roles. -/
@[expose] public def zeroObserved := zeroObservation none

/-- Retain only the genuinely missing finite chord velocity preparations, shared by all later source readers. -/
private def tangentColumn := chordTangents none

/-- The first actual cap arc compares its same three original source heads through the saved observations. -/
private def firstArcComparison := arcComparison 0 zeroObserved

/-- The first actual descending source reads its same original positive chord programme and saved zero head. -/
private def firstChordComparison := chordComparison 0 (tangentColumn.get 0) zeroObserved

/-- The source arc comparison has its exact retained-observation factory value. -/
private theorem firstArcComparison_original : firstArcComparison = arcComparison 0 zeroObserved := by rfl

/-- The source chord comparison has its exact retained-jet and retained-observation factory value. -/
private theorem firstChordComparison_original :
    firstChordComparison = chordComparison 0 (tangentColumn.get 0) zeroObserved := by rfl

end Intrinsic

end Boundary

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed.PhysicalSources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Atlas

/-- The original meridian image has its actual nonpole chart position on the retained proper interval.

The original source disk remains unchanged. The target belongs to the
distinct same-function nonpole chart, and the original source map,
clearing, realization, quotient and Differential caches are all reused.
-/
private theorem meridian_image_chart (time : Rational)
    (lower : (1 / 2 : Rational) ≤ time) (upper : time ≤ 1) :
    InDisk (meridianPrepared.chartPoint time) ∧
      meridianImage.target.curve.denominatorAt time ≠ 0 ∧
      Opposite.position
        (⟨(meridianImage.target.curve.point time).re,
          (meridianImage.target.curve.point time).im⟩ : Point Rational) =
        Stereographic.position (meridianPrepared.chartPoint time) := by
  have originalDefined := boundaries.defined 0 0 time
  have point := meridianImage.source_position time originalDefined
  have overlap := Eq.mpr
    (congrArg (fun point => (Stereographic.position point).quadrance = 1 ∧
      (Stereographic.position point).s ≠ -1) point) (meridian_seam_region time lower)
  have actual := Transition.horizontal_image chart_transition_nonpole Opposite.chart_nonpole
    meridianImage.actual.2 meridianImage.target time
    (meridianImage.source_defined time originalDefined) True.intro overlap
  exact ⟨(meridian_seam_disk time lower upper).1, actual.1,
    actual.2.2.trans (congrArg Stereographic.position point)⟩

/-- Both endpoint positions use the same original mapped meridian and retain its proper-interval domains. -/
private theorem meridian_image_chart_endpoints :
    (meridianImage.target.curve.denominatorAt (1 / 2) ≠ 0 ∧
      Opposite.position
        (⟨(meridianImage.target.curve.point (1 / 2)).re,
          (meridianImage.target.curve.point (1 / 2)).im⟩ : Point Rational) =
        Stereographic.position (meridianPrepared.chartPoint (1 / 2))) ∧
    (meridianImage.target.curve.denominatorAt 1 ≠ 0 ∧
      Opposite.position
        (⟨(meridianImage.target.curve.point 1).re,
          (meridianImage.target.curve.point 1).im⟩ : Point Rational) =
        Stereographic.position (meridianPrepared.chartPoint 1)) :=
  ⟨(meridian_image_chart (1 / 2) (by decide) (by decide)).2,
    (meridian_image_chart 1 (by decide) (by decide)).2⟩

end

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Equator

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)

/-- All original curved face vertices have the same physical images as their original global mesh labels. -/
private theorem vertex_images :
    FaceData.VertexImages Octahedron.owner Reference.inputs Cells.position Cells.vertexPosition := by
  intro corner
  rewrite [boundary_native_point]
  exact Cells.corner_position corner

/-- The actual original outgoing and incoming curved sides meet at the same physical global vertex. -/
private theorem boundary_vertex_images (corner : Corner Octahedron.owner) :
    Cells.position corner.face (Cells.boundaryPoint boundaries corner 0) = Cells.vertexPosition corner.vertex ∧
      Cells.position corner.face (Cells.boundaryPoint boundaries corner.previous 1) =
        Cells.vertexPosition corner.vertex := by
  exact vertex_images.endpoint_images
    (fun face side => Cells.boundaryCurve boundaries ⟨face, side⟩)
    (fun _ _ => 0) (fun _ _ => 1)
    (fun face side time => (Cells.boundaryCurve boundaries ⟨face, side⟩).denominatorAt time ≠ 0)
    boundary_side_endpoints corner

end Purelib.Examples.Geometry.Sphere.Reference.Curved

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Curvature)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Plane.Metric.Connection.Scaled (FrameChange)
open Purelib.Geometry.Plane
open Purelib.Geometry.Space.Sphere
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Derivative (derivative)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed
open PhysicalSources
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

namespace Meridian

/-- The north parameter traverses the original proper radial interval from one half to one. -/
private def northParameter : DensePolynomial Canonical :=
  ⟨[⟨1 / 2, 0⟩, ⟨1 / 2, 0⟩]⟩

/-- The returning south meridian uses its original parameter at the negative supplied unit time. -/
private def southParameter : DensePolynomial Canonical := ⟨[-1, 0]⟩

/-- The actual north parameter reads its displayed affine radius at every supplied time. -/
private theorem northParameter_value (time : Rational) :
    northParameter.eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate ((1 + time) / 2) := by
  apply Canonical.ext
  all_goals
    dsimp only [northParameter, DensePolynomial.eval, DensePolynomial.evalCoeffs,
      List.foldl_cons, List.foldl_nil, Cast.Path.ofCoordinate]
    simp only [Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Basic.zero_re, Basic.zero_im,
      -eq_self, -iff_self]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- The retained north affine polynomial has its true positive half-speed derivative. -/
private theorem northParameter_tangent (time : Rational) :
    (derivative northParameter).eval (Cast.Path.ofCoordinate time) = (⟨1 / 2, 0⟩ : Canonical) := by
  have original : derivative northParameter = DensePolynomial.constant (⟨1 / 2, 0⟩ : Canonical) := by decide
  rewrite [original, DensePolynomial.eval_constant]
  rfl

/-- The returning south parameter reads the true negative original parameter at each supplied time. -/
private theorem southParameter_value (time : Rational) :
    southParameter.eval (Cast.Path.ofCoordinate time) = Cast.Path.ofCoordinate (-time) := by
  apply Canonical.ext
  all_goals
    dsimp only [southParameter, DensePolynomial.eval, DensePolynomial.evalCoeffs,
      List.foldl_cons, List.foldl_nil, Cast.Path.ofCoordinate]
    simp only [Basic.add_re, Basic.add_im, Basic.mul_re, Basic.mul_im, Basic.zero_re, Basic.zero_im,
      Basic.neg_re, Basic.neg_im, Basic.one_re, Basic.one_im, -eq_self, -iff_self]
    ring1

/-- The same supplied south affine parameter has its genuine negative unit speed. -/
private theorem southParameter_tangent (time : Rational) :
    (derivative southParameter).eval (Cast.Path.ofCoordinate time) = (-1 : Canonical) := by
  have original : derivative southParameter = DensePolynomial.constant (-1 : Canonical) := by decide
  rewrite [original, DensePolynomial.eval_constant]
  rfl

/-- A retained precomposition couples its exact original quotient factory with the same actual Differential. -/
private abbrev View (original : RationalCurve) (parameter : DensePolynomial Canonical) :=
  (curve : {actual : RationalCurve // actual = original.precompose parameter}) × curve.val.Differential

/-- Adopt a complete supplied precomposition before computing only a missing quotient and its formal Differential. -/
private def view (original : RationalCurve) (parameter : DensePolynomial Canonical)
    (saved : Option (View original parameter)) : View original parameter :=
  match saved with
  | some actual => actual
  | none =>
    let curve := original.precompose parameter
    ⟨⟨curve, rfl⟩, Differential.ofCurve curve⟩

/-- A complete supplied precomposition and its same original Differential are returned unchanged. -/
private theorem view_some (original : RationalCurve) (parameter : DensePolynomial Canonical)
    (saved : View original parameter) : view original parameter (some saved) = saved := by rfl

/-- The missing branch computes its one precomposition and Differential exactly once. -/
private theorem view_none (original : RationalCurve) (parameter : DensePolynomial Canonical) :
    view original parameter none =
      let curve := original.precompose parameter
      (⟨⟨curve, rfl⟩, Differential.ofCurve curve⟩ : View original parameter) := by rfl

/-- The missing north view retains the original outward meridian as its precomposition parent. -/
private def northView := view (boundaries.curve 0 0) northParameter none

/-- The missing south view retains the distinct original returning meridian in its extended parameter. -/
private def southView := view (boundaries.curve 3 2) southParameter none

/-- The missing common-chart view adopts the old whole transition composition before its affine restriction. -/
private def imageView := view Equator.meridianImage.target.curve northParameter none

/-- Read the actual north precomposition quotient without another factory. -/
private abbrev northCurve := northView.1.val

/-- Read that same retained north quotient's formal Differential. -/
private abbrev northDifferential := northView.2

/-- Read the distinct extended south quotient without replacing its returning-meridian parent. -/
private abbrev southCurve := southView.1.val

/-- Read the same actual retained south Differential. -/
private abbrev southDifferential := southView.2

/-- Read the common south-chart quotient from its same old meridianImage parent. -/
private abbrev imageCurve := imageView.1.val

/-- Read the same missing image Differential without rebuilding its quotient. -/
private abbrev imageDifferential := imageView.2

/-- All three retained quotient getters keep their exact original precomposition identities. -/
private theorem curves_original :
    northCurve = (boundaries.curve 0 0).precompose northParameter ∧
    southCurve = (boundaries.curve 3 2).precompose southParameter ∧
    imageCurve = Equator.meridianImage.target.curve.precompose northParameter :=
  ⟨northView.1.property, southView.1.property, imageView.1.property⟩

/-- Every missing view has its exact complete factory over its unchanged original source owner. -/
private theorem factories :
    northView = view (boundaries.curve 0 0) northParameter none ∧
    southView = view (boundaries.curve 3 2) southParameter none ∧
    imageView = view Equator.meridianImage.target.curve northParameter none := by
  exact ⟨rfl, rfl, rfl⟩

/-- The true north curve reads the original radius between one half and one on the real axis. -/
private theorem north_point (time : Rational) :
    northCurve.point time = (⟨(1 + time) / 2, 0⟩ : Canonical) := by
  have original := (boundaries.curve 0 0).point_precompose northParameter time ((1 + time) / 2)
    (northParameter_value time)
  have radial := congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical))
    (Equator.meridian_seam_points ((1 + time) / 2)).2
  exact (congrArg (fun curve : RationalCurve => curve.point time) curves_original.1).trans
    (original.trans radial)

/-- The distinct original south curve reads radius one plus the supplied time on the extended real ray. -/
private theorem south_point (time : Rational) : southCurve.point time = (⟨1 + time, 0⟩ : Canonical) := by
  have original := (boundaries.curve 3 2).point_precompose southParameter time (-time)
    (southParameter_value time)
  have radial := boundaries.radial_in_point 3 (-time)
  rewrite [show Purelib.Geometry.Plane.Quadrant.next 3 = 0 by decide] at radial
  apply (congrArg (fun curve : RationalCurve => curve.point time) curves_original.2.1).trans
  apply original.trans
  apply (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) radial).trans
  apply Canonical.ext
  · change (1 - -time) * (1 : Rational) = 1 + time
    ring1
  · change (1 - -time) * (0 : Rational) = 0
    ring1

/-- The north restriction has a genuine denominator domain inherited from its original radial curve. -/
private theorem north_defined (time : Rational) : northCurve.denominatorAt time ≠ 0 := by
  rewrite [curves_original.1]
  exact (boundaries.curve 0 0).denominatorAt_precompose_ne northParameter time ((1 + time) / 2)
    (northParameter_value time) (boundaries.defined 0 0 _)

/-- The original extended south line has its genuine denominator domain at the true negative old parameter. -/
private theorem south_defined (time : Rational) : southCurve.denominatorAt time ≠ 0 := by
  rewrite [curves_original.2.1]
  exact (boundaries.curve 3 2).denominatorAt_precompose_ne southParameter time (-time)
    (southParameter_value time) (boundaries.defined 3 2 _)

/-- The true affine north source stays away from the omitted pole on the whole supplied unit side. -/
private theorem north_overlap (time : Rational) (lower : 0 ≤ time) :
    Transition.Overlap (Equator.meridianPrepared.chartPoint ((1 + time) / 2)) := by
  have positive : 0 < (1 + time) / 2 :=
    Fraction.Order.Field.div_pos_direct (Circle.reverseQuarter_denominator time lower) (by decide)
  apply Transition.overlap_of_ne_zero
  intro zero
  have point := (Equator.meridian_seam_points ((1 + time) / 2)).2
  have coordinate := congrArg Point.x (point.symm.trans zero)
  exact positive.ne' coordinate

/-- The actual original transition result supplies the new common-chart quotient's genuine denominator domain. -/
private theorem image_defined (time : Rational) (lower : 0 ≤ time) : imageCurve.denominatorAt time ≠ 0 := by
  have sourceDefined := boundaries.defined 0 0 ((1 + time) / 2)
  have mapDefined := Transition.map_defined _ (north_overlap time lower)
  have original := Equator.meridianImage.defined ((1 + time) / 2) sourceDefined mapDefined
  rewrite [curves_original.2.2]
  exact Equator.meridianImage.target.curve.denominatorAt_precompose_ne northParameter
    time ((1 + time) / 2) (northParameter_value time) original

/-- The common image quotient reads the SAME old transition at the original proper north radius. -/
private theorem image_point (time : Rational) (lower : 0 ≤ time) :
    imageCurve.point time =
      (⟨(Transition.map.eval (⟨(1 + time) / 2, 0⟩ : Point Rational)).x,
        (Transition.map.eval (⟨(1 + time) / 2, 0⟩ : Point Rational)).y⟩ : Canonical) := by
  have sourceDefined := boundaries.defined 0 0 ((1 + time) / 2)
  have mapDefined := Transition.map_defined _ (north_overlap time lower)
  have original := Equator.meridianImage.target.point ((1 + time) / 2)
    (Equator.meridianImage.result_defined ((1 + time) / 2) sourceDefined mapDefined)
  rewrite [Equator.meridianImage.result_eval ((1 + time) / 2) sourceDefined mapDefined,
    (Equator.meridian_seam_points ((1 + time) / 2)).2] at original
  exact (congrArg (fun curve : RationalCurve => curve.point time) curves_original.2.2).trans
    ((Equator.meridianImage.target.curve.point_precompose northParameter time ((1 + time) / 2)
      (northParameter_value time)).trans original)

/-- The actual normalized reverseQuarter parameter has the reciprocal radial endpoint identity. -/
private theorem radius_product (time : Rational) (lower : 0 ≤ time) :
    (1 + Circle.reverseQuarter time) * ((1 + time) / 2) = 1 := by
  have product := Circle.reverseQuarter_product time (Circle.reverseQuarter_denominator time lower).ne'
  have doubled : (1 + Circle.reverseQuarter time) * (1 + time) = 2 := by
    calc
      _ = (1 + time) + Circle.reverseQuarter time * (1 + time) := by ring1
      _ = _ := by rewrite [product]; ring1
  have half := congrArg (fun value : Rational => value / 2) doubled
  apply Eq.trans ?_ (half.trans (by decide : (2 : Rational) / 2 = 1))
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Actual map evaluation identifies the image curve with the distinct extended south view at reverseQuarter. -/
private theorem image_normalized_point (time : Rational) (lower : 0 ≤ time) :
    imageCurve.point time = southCurve.point (Circle.reverseQuarter time) := by
  let radius := (1 + time) / 2
  have positive : 0 < radius :=
    Fraction.Order.Field.div_pos_direct (Circle.reverseQuarter_denominator time lower) (by decide)
  have overlap : Transition.Overlap (⟨radius, 0⟩ : Point Rational) :=
    Eq.mp (congrArg Transition.Overlap (Equator.meridian_seam_points radius).2) (north_overlap time lower)
  have denominator : radius * radius ≠ 0 := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have cross : radius * 1 = (1 + Circle.reverseQuarter time) * (radius * radius) := by
    have product := radius_product time lower
    change (1 + Circle.reverseQuarter time) * radius = 1 at product
    calc
      _ = radius := by ring1
      _ = ((1 + Circle.reverseQuarter time) * radius) * radius := by rewrite [product]; ring1
      _ = _ := by ring1
  have coordinate := Fraction.Field.div_eq_div_of_cross radius (radius * radius)
    (1 + Circle.reverseQuarter time) 1 denominator (by decide) cross
  have target : radius / (radius * radius) = 1 + Circle.reverseQuarter time := by
    apply coordinate.trans
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    change (1 + Circle.reverseQuarter time) * (1 : Rational) = _
    ring1
  rewrite [image_point time lower, south_point, Transition.map_eval _ overlap]
  apply Canonical.ext
  · change radius / (radius * radius + 0 * 0) = _
    rewrite [show radius * radius + (0 : Rational) * 0 = radius * radius by ring1]
    exact target
  · change -((0 : Rational) / (radius * radius + 0 * 0)) = 0
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- The north affine parameter lies in its original proper half-to-unit interval. -/
private theorem north_interval (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (1 / 2 : Rational) ≤ (1 + time) / 2 ∧ (1 + time) / 2 ≤ 1 := by
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos (by decide : (0 : Rational) < 2)).mpr
    apply (show (1 / 2 : Rational) * 2 = 1 by decide).trans_le
    exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) lower).trans_eq (by ring1)
  · apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 2)).mpr
    exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) upper).trans_eq (by ring1)

/-- The retained north view stays in its ORIGINAL closed disk chart, independently of the larger target extension. -/
private theorem north_disk (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    InDisk (⟨(northCurve.point time).re, (northCurve.point time).im⟩ : Point Rational) := by
  have interval := north_interval time lower upper
  have nonnegative : 0 ≤ (1 + time) / 2 := (by decide : (0 : Rational) ≤ 1 / 2).trans interval.1
  have original := (boundaries.radial_out_contains 0 ((1 + time) / 2) nonnegative interval.2).1
  change InDisk (Equator.meridianPrepared.chartPoint ((1 + time) / 2)) at original
  have point := (Equator.meridian_seam_points ((1 + time) / 2)).2
  rewrite [point] at original
  rewrite [north_point]
  exact original

/-- The extended south view belongs to the genuine punctured-sphere chart image at its actual unbounded parameter. -/
private theorem south_extension (time : Rational) :
    (Opposite.position (⟨(southCurve.point time).re, (southCurve.point time).im⟩ : Point Rational)).quadrance = 1 ∧
      (Opposite.position (⟨(southCurve.point time).re, (southCurve.point time).im⟩ : Point Rational)).s ≠ -1 :=
  Opposite.chart_nonpole.image_mem _ True.intro

attribute [local irreducible] Stereographic.position Opposite.position northView southView imageView
  Equator.meridianImage Equator.meridianPrepared Equator.returningPrepared

/-- The original north position equals the extended south position at its actual normalized reciprocal parameter. -/
private theorem physical_point (time : Rational) (lower : 0 ≤ time) :
    Stereographic.position (⟨(northCurve.point time).re, (northCurve.point time).im⟩ : Point Rational) =
      Opposite.position (⟨(southCurve.point (Circle.reverseQuarter time)).re,
        (southCurve.point (Circle.reverseQuarter time)).im⟩ : Point Rational) := by
  let point := Equator.meridianPrepared.chartPoint ((1 + time) / 2)
  have overlap : Transition.Overlap point := north_overlap time lower
  have source : (⟨(northCurve.point time).re, (northCurve.point time).im⟩ : Point Rational) = point := by
    rewrite [north_point]
    exact (Equator.meridian_seam_points ((1 + time) / 2)).2.symm
  have image := (image_point time lower).symm.trans (image_normalized_point time lower)
  have target : Transition.map.eval point =
      (⟨(southCurve.point (Circle.reverseQuarter time)).re,
        (southCurve.point (Circle.reverseQuarter time)).im⟩ : Point Rational) := by
    exact (congrArg Transition.map.eval (Equator.meridian_seam_points ((1 + time) / 2)).2).trans
      (congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) image)
  exact (congrArg Stereographic.position source).trans
    ((Transition.position_agreement point overlap).symm.trans (congrArg Opposite.position target))

/-- The original source meridian's formal first jet gives the actual positive north half-speed. -/
private theorem north_tangent (time : Rational) : northDifferential.tangent time = (⟨1 / 2, 0⟩ : Canonical) := by
  have original := Equator.meridianPrepared.differential.tangent_precompose northParameter
    (northDifferential.cast curves_original.1)
    time ((1 + time) / 2) (northParameter_value time) (boundaries.defined 0 0 _)
  rewrite [Differential.cast_tangent, northParameter_tangent] at original
  have radial := SideSources.segment_tangent 0 (Sector.base 0) (boundaries.radial_out_curve 0)
    Equator.meridianPrepared.differential ((1 + time) / 2)
  rewrite [radial] at original
  apply original.trans
  apply Canonical.ext
  · change ((1 : Rational) - 0) * (1 / 2) - (0 - 0) * 0 = 1 / 2
    ring1
  · change ((1 : Rational) - 0) * 0 + (0 - 0) * (1 / 2) = 0
    ring1

/-- The retained returning jet and negative parameter speed give the actual outward south unit speed. -/
private theorem south_tangent (time : Rational) : southDifferential.tangent time = (1 : Canonical) := by
  have original := Equator.returningPrepared.differential.tangent_precompose southParameter
    (southDifferential.cast curves_original.2.1)
    time (-time) (southParameter_value time) (boundaries.defined 3 2 _)
  rewrite [Differential.cast_tangent, southParameter_tangent] at original
  have radial := SideSources.segment_tangent (Sector.base (Purelib.Geometry.Plane.Quadrant.next 3)) 0
    (boundaries.radial_in_curve 3) Equator.returningPrepared.differential (-time)
  rewrite [radial] at original
  apply original.trans
  apply Canonical.ext
  · change ((0 : Rational) - 1) * (-1) - (0 - 0) * 0 = 1
    ring1
  · change ((0 : Rational) - 1) * 0 + (0 - 0) * (-1) = 0
    ring1

/-- The actual original north meridian has the same constant formal unit ray at every retained parameter. -/
private theorem original_tangent (time : Rational) :
    Equator.meridianPrepared.chartTangent time = (⟨1, 0⟩ : Point Rational) := by
  have original := SideSources.segment_tangent 0 (Sector.base 0) (boundaries.radial_out_curve 0)
    Equator.meridianPrepared.differential time
  change (⟨(Equator.meridianPrepared.differential.tangent time).re,
    (Equator.meridianPrepared.differential.tangent time).im⟩ : Point Rational) = _
  rewrite [original]
  apply Point.ext <;> decide

/-- The original transition composition retains its genuine Jacobian first-jet law at the same proper radial time. -/
private theorem original_image_tangent (time : Rational) (positive : 0 < time) :
    (⟨(Equator.meridianImage.differential.tangent time).re,
      (Equator.meridianImage.differential.tangent time).im⟩ : Point Rational) =
      Point.Vector.transform
        (Matrix.RationalFunctions.eval
          (Point.environment (Equator.meridianPrepared.chartPoint time)) Transition.expressions.jacobian)
        (⟨1, 0⟩ : Point Rational) := by
  have overlap : Transition.Overlap (Equator.meridianPrepared.chartPoint time) := by
    apply Transition.overlap_of_ne_zero
    intro zero
    have coordinate := congrArg Point.x ((Equator.meridian_seam_points time).2.symm.trans zero)
    exact positive.ne' coordinate
  have original := Equator.meridianImage.tangent Transition.expressions.first Transition.expressions.first_eq
    Equator.meridianSourceFirst.val Equator.meridianSourceFirst.property
    Equator.meridianTargetFirst.val Equator.meridianTargetFirst.property time
    (boundaries.defined 0 0 time) (Transition.map_defined _ overlap)
  rewrite [original_tangent] at original
  exact original

/-- The new common image Differential adopts the old image jet with its true positive affine half-speed. -/
private theorem image_tangent_precompose (time : Rational) (lower : 0 ≤ time) :
    imageDifferential.tangent time = Equator.meridianImage.differential.tangent ((1 + time) / 2) *
      (⟨1 / 2, 0⟩ : Canonical) := by
  have sourceDefined := boundaries.defined 0 0 ((1 + time) / 2)
  have mapDefined := Transition.map_defined _ (north_overlap time lower)
  have original := Equator.meridianImage.differential.tangent_precompose northParameter
    (imageDifferential.cast curves_original.2.2) time ((1 + time) / 2) (northParameter_value time)
    (Equator.meridianImage.defined ((1 + time) / 2) sourceDefined mapDefined)
  rewrite [Differential.cast_tangent, northParameter_tangent] at original
  exact original

/-- The retained reciprocal Jacobian and positive north half-speed give the true normalized negative derivative. -/
private theorem reciprocal_half_jet (time : Rational) (lower : 0 ≤ time) :
    let radius := (1 + time) / 2
    (-(radius * radius) / ((radius * radius) * (radius * radius))) * (1 / 2) =
      -2 / (1 + time) ^ 2 := by
  let radius := (1 + time) / 2
  have positive : 0 < radius :=
    Fraction.Order.Field.div_pos_direct (Circle.reverseQuarter_denominator time lower) (by decide)
  have square : radius * radius ≠ 0 := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  have fourth : (radius * radius) * (radius * radius) ≠ 0 := Fraction.Field.mul_ne_zero_direct square square
  have target : (1 + time) ^ 2 ≠ 0 :=
    (Arithmetic.exact_rational_sq_pos (Circle.reverseQuarter_denominator time lower).ne').ne'
  apply (Fraction.Field.div_mul_div_direct (-(radius * radius))
    ((radius * radius) * (radius * radius)) 1 2).trans
  apply Fraction.Field.div_eq_div_of_cross _ _ _ _
    (Fraction.Field.mul_ne_zero_direct fourth (by decide)) target
  have radiusValue : radius * 2 = 1 + time :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (by decide : (2 : Rational) ≠ 0)
  rewrite [← radiusValue]
  ring1

/-- The actual image Differential has reverseQuarter's genuine negative signed speed on the original real axis. -/
private theorem image_tangent (time : Rational) (lower : 0 ≤ time) :
    imageDifferential.tangent time = (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) := by
  let radius := (1 + time) / 2
  have positive : 0 < radius :=
    Fraction.Order.Field.div_pos_direct (Circle.reverseQuarter_denominator time lower) (by decide)
  have overlap : Transition.Overlap (⟨radius, 0⟩ : Point Rational) :=
    Eq.mp (congrArg Transition.Overlap (Equator.meridian_seam_points radius).2) (north_overlap time lower)
  have original := original_image_tangent radius positive
  rewrite [(Equator.meridian_seam_points radius).2, Transition.jacobian_eval _ overlap,
    show radius * radius + (0 : Rational) * 0 = radius * radius by ring1] at original
  have real := congrArg Point.x original
  have imaginary := congrArg Point.y original
  dsimp only [Point.Vector.transform] at real imaginary
  have realValue : (Equator.meridianImage.differential.tangent radius).re =
      -(radius * radius) / ((radius * radius) * (radius * radius)) := by
    apply real.trans
    calc
      _ = (0 * 0 - radius * radius) / ((radius * radius) * (radius * radius)) := by ring1
      _ = _ := congrArg (fun numerator : Rational => numerator / ((radius * radius) * (radius * radius)))
        (by ring1)
  have imaginaryValue : (Equator.meridianImage.differential.tangent radius).im = 0 := by
    apply imaginary.trans
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [image_tangent_precompose time lower]
  apply Canonical.ext
  · rewrite [Basic.mul_re, realValue, imaginaryValue]
    apply Eq.trans ?_ (reciprocal_half_jet time lower)
    ring1
  · rewrite [Basic.mul_im, realValue, imaginaryValue]
    ring1

/-- The old returning Differential and normalized image keep their true opposite signed parameter correspondence. -/
private theorem signed_jet (time : Rational) (lower : 0 ≤ time) :
    imageDifferential.tangent time = southDifferential.tangent (Circle.reverseQuarter time) *
      (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) := by
  rewrite [image_tangent time lower, south_tangent]
  apply Canonical.ext
  · change _ = 1 * _ - 0 * 0
    ring1
  · change (0 : Rational) = 1 * 0 + 0 * _
    ring1

/-- Both new endpoint velocities retain their westward image axis, independently of the eastward south
normalization.
-/
private theorem signed_endpoints :
    imageDifferential.tangent 0 = (⟨-2, 0⟩ : Canonical) ∧
    imageDifferential.tangent 1 = (⟨-1 / 2, 0⟩ : Canonical) ∧
    southDifferential.tangent 1 = 1 ∧ southDifferential.tangent 0 = 1 := by
  constructor
  · exact (image_tangent 0 (by decide)).trans (by apply Canonical.ext <;> decide)
  constructor
  · exact (image_tangent 1 (by decide)).trans (by apply Canonical.ext <;> decide)
  exact ⟨south_tangent 1, south_tangent 0⟩

/-- The original global sphere form vanishes on a genuine real radial point and real radial velocity. -/
private theorem radial_value (radius speed : Rational) :
    RationalForm.value scaled.forms (⟨radius, 0⟩ : Point Rational) ⟨speed, 0⟩ = 0 := by
  rewrite [connection_primitive, Primitive.value_readback]
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original transition image coefficient vanishes by its actual sphere form and saved Jacobian jet. -/
private theorem original_image_coefficient (time : Rational) (positive : 0 < time) :
    RationalForm.coefficient scaled.forms Equator.meridianImage.target.curve
      Equator.meridianImage.differential time = (0 : Canonical) := by
  let point := Equator.meridianPrepared.chartPoint time
  let jacobian := Matrix.RationalFunctions.eval
    (Point.environment point) Transition.expressions.jacobian
  have overlap : Transition.Overlap point := by
    apply Transition.overlap_of_ne_zero
    intro zero
    have coordinate := congrArg Point.x ((Equator.meridian_seam_points time).2.symm.trans zero)
    exact positive.ne' coordinate
  have sourceDefined := boundaries.defined 0 0 time
  have mapDefined := Transition.map_defined point overlap
  have original := Equator.meridianImage.target.point time
    (Equator.meridianImage.result_defined time sourceDefined mapDefined)
  have coordinates := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) original
  have evaluated := Equator.meridianImage.result_eval time sourceDefined mapDefined
  have imagePoint := coordinates.trans evaluated
  have sourceZero : Primitive.value point (⟨1, 0⟩ : Point Rational) = 0 := by
    dsimp only [point]
    rewrite [(Equator.meridian_seam_points time).2, Primitive.value_readback]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have pulled := Transition.primitive_pullback point (⟨1, 0⟩ : Point Rational) overlap
  rewrite [sourceZero] at pulled
  have targetZero : Primitive.value (Transition.map.eval point)
      (Point.Vector.transform jacobian (⟨1, 0⟩ : Point Rational)) = 0 := by
    apply pulled.trans
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  change (⟨RationalForm.value scaled.forms _ _, 0⟩ : Canonical) = 0
  rewrite [imagePoint, original_image_tangent time positive, connection_primitive, targetZero]
  rfl

/-- The new affine image coefficient vanishes by the old image Differential's true precomposition jet. -/
private theorem image_coefficient (time : Rational) (lower : 0 ≤ time) :
    RationalForm.coefficient scaled.forms imageCurve imageDifferential time = (0 : Canonical) := by
  have positive : 0 < (1 + time) / 2 :=
    Fraction.Order.Field.div_pos_direct (Circle.reverseQuarter_denominator time lower) (by decide)
  have point : imageCurve.point time = Equator.meridianImage.target.curve.point ((1 + time) / 2) :=
    (congrArg (fun curve : RationalCurve => curve.point time) curves_original.2.2).trans
      (Equator.meridianImage.target.curve.point_precompose northParameter time ((1 + time) / 2)
        (northParameter_value time))
  have original := RationalForm.coefficient_of_point_scaled_tangent scaled.forms
    Equator.meridianImage.differential imageDifferential ((1 + time) / 2) time (1 / 2)
    point (image_tangent_precompose time lower)
  rewrite [original_image_coefficient _ positive] at original
  apply original.trans
  apply Canonical.ext
  · change (0 : Rational) * (1 / 2) - 0 * 0 = 0
    ring1
  · change (0 : Rational) * 0 + 0 * (1 / 2) = 0
    ring1

/-- The old north source programme acquires this exact normalized curve meaning from its proved physical
coefficient.
-/
private theorem north_coefficient (time : Rational) :
    RationalForm.coefficient scaled.forms northCurve northDifferential time = (0 : Canonical) := by
  change (⟨RationalForm.value scaled.forms _ _, 0⟩ : Canonical) = 0
  rewrite [north_point, north_tangent, radial_value]
  rfl

/-- The extended south coefficient is zero from its actual original sphere form, point and formal first jet. -/
private theorem south_coefficient (time : Rational) :
    RationalForm.coefficient scaled.forms southCurve southDifferential time = (0 : Canonical) := by
  change (⟨RationalForm.value scaled.forms _ _, 0⟩ : Canonical) = 0
  rewrite [south_point, south_tangent]
  change (⟨RationalForm.value scaled.forms (⟨1 + time, 0⟩ : Point Rational) ⟨1, 0⟩, 0⟩ : Canonical) = 0
  rewrite [radial_value]
  rfl

/-- Both original radial programme slots retain their actual shared constant-source owner. -/
private theorem programmes_original : SideSources.trianglePrograms.get 0 = Phases.Source.program ∧
    SideSources.trianglePrograms.get 2 = Phases.Source.program := by
  exact ⟨rfl, rfl⟩

/-- The original zero programme admits the actual normalized north coefficient without changing its owner. -/
private theorem north_admitted : (SideSources.trianglePrograms.get 0).Admits
    (RationalForm.coefficient scaled.forms northCurve northDifferential) :=
  Phases.Source.zero_admitted.congr (fun time _ _ => (north_coefficient time).symm)

/-- The same retained zero programme admits the proved extended south coefficient on its true unit parameter. -/
private theorem south_admitted : (SideSources.trianglePrograms.get 2).Admits
    (RationalForm.coefficient scaled.forms southCurve southDifferential) :=
  Phases.Source.zero_admitted.congr (fun time _ _ => (south_coefficient time).symm)

/-- The original north radial programme admits the derived common-chart image coefficient with both curves
retained.
-/
private theorem image_admitted : (SideSources.trianglePrograms.get 0).Admits
    (RationalForm.coefficient scaled.forms imageCurve imageDifferential) :=
  Phases.Source.zero_admitted.congr (fun time lower _ => (image_coefficient time lower).symm)

/-- The original chart/gauge identity derives zero frame correction on the same actual radial point and velocity. -/
private theorem frame_value (time : Rational) (lower : 0 ≤ time) :
    RationalForm.value change.forms (Equator.meridianPrepared.chartPoint ((1 + time) / 2))
      (⟨1 / 2, 0⟩ : Point Rational) = 0 := by
  let point := Equator.meridianPrepared.chartPoint ((1 + time) / 2)
  have overlap : Transition.Overlap point := north_overlap time lower
  let mapped := Transition.differential point overlap
  let target := values mapped.image
  let nominal := values point
  let bank := Nominal.prepare Transition.pullback.source Nominal.factor
  let original := Curvature.Values.ofExpressions bank.connection point
    (Transition.pullback.source_admitted mapped (metric_admitted mapped.image))
  have sourcePositive : 0 < Transition.sourceDensity.eval (Point.environment point) := by
    rewrite [Transition.sourceDensity_value mapped overlap]
    exact density_positive _
  have oriented : 0 < (1 : Rational) * mapped.factor :=
    (Transition.factor_positive mapped overlap).trans_eq (Fraction.Field.one_mul _).symm
  have chart := FrameChange.forms_pullback_value_of_source_identities
    (mapData := mapped) (pullback := Transition.pullback)
    (targetDifferential := target.differential)
    (sourceDifferential := original.differential)
    (nominalDifferential := nominal.differential)
    (densityFactor.parameterMap target.data) rfl (densityFactor.frame target.data)
    scaled bank.scaled scaled change
    Transition.source_xx_identity.symm Transition.source_xy_identity.symm Transition.source_yy_identity.symm
    (density_defined mapped.image) (Transition.sourceDensity_defined point overlap) (density_defined point)
    (density_positive mapped.image) sourcePositive (density_positive point)
    1 (by decide) oriented (⟨1 / 2, 0⟩ : Point Rational)
  have pointValue : point = (⟨(1 + time) / 2, 0⟩ : Point Rational) :=
    (Equator.meridian_seam_points ((1 + time) / 2)).2
  have nativeZero : RationalForm.value scaled.forms point (⟨1 / 2, 0⟩ : Point Rational) = 0 := by
    rewrite [pointValue]
    exact radial_value _ _
  have sourceZero : Primitive.value point (⟨1 / 2, 0⟩ : Point Rational) = 0 := by
    rewrite [pointValue, Primitive.value_readback]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have pulled := Transition.primitive_pullback point (⟨1 / 2, 0⟩ : Point Rational) overlap
  rewrite [sourceZero] at pulled
  have targetPrimitive : Primitive.value (Transition.map.eval point)
      (Point.Vector.transform
        (Matrix.RationalFunctions.eval
          (Point.environment point) Transition.expressions.jacobian) ⟨1 / 2, 0⟩) = 0 := by
    apply pulled.trans
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have targetZero : RationalForm.value scaled.forms mapped.image
      (Point.Vector.transform mapped.jacobian ⟨1 / 2, 0⟩) = 0 := by
    rewrite [mapped.image_eq, mapped.jacobian_eq, connection_primitive, targetPrimitive]
    ring1
  rewrite [nativeZero, targetZero] at chart
  exact (chart.trans (by ring1)).symm

/-- The old zero source admits this actual retained frame form only after the genuine chart/gauge contraction is
proved zero.
-/
private theorem frame_coefficient (time : Rational) (lower : 0 ≤ time) :
    RationalForm.coefficient change.forms northCurve northDifferential time = (0 : Canonical) := by
  have actual := frame_value time lower
  rewrite [(Equator.meridian_seam_points ((1 + time) / 2)).2] at actual
  change (⟨RationalForm.value change.forms _ _, 0⟩ : Canonical) = 0
  rewrite [north_point, north_tangent, actual]
  rfl

/-- The original phase programme admits the derived radial frame correction without a new source or observer. -/
private theorem frame_admitted : Phases.Source.program.Admits
    (RationalForm.coefficient change.forms northCurve northDifferential) :=
  Phases.Source.zero_admitted.congr (fun time lower _ => (frame_coefficient time lower).symm)

/-- The two original programmes cancel through the normalized reciprocal seam and their saved observations.

The descending image speed is the old retained rational parameter first
bank. Actual curve points and formal jets derive the coefficient chain;
all nonpole, quotient and form domains are supplied by their true owners.
-/
private def nonlinear_pair (south : (SideSources.trianglePrograms.get 2).Observation)
    (north : (SideSources.trianglePrograms.get 0).Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add south.output north.output).name
      (CoherentNamed.Coherence.exact 0).name :=
  FrameChange.Source.reparameterized_output_zero
    (forms := scaled.forms) (firstDifferential := southDifferential)
    (lastDifferential := imageDifferential)
    (source := SideSources.trianglePrograms.get 2) (target := SideSources.trianglePrograms.get 0)
    (sourceAdmitted := south_admitted) (targetAdmitted := image_admitted)
    (map := Circle.reverseQuarter)
    (tangent := fun time => ((parameterPartials.get 0).get 0).eval
      (Point.environment (⟨time, 0⟩ : Point Rational)))
    (initial := Circle.reverseQuarter_endpoints.1) (terminal := Circle.reverseQuarter_endpoints.2)
    (inside := fun time lower upper => Circle.reverseQuarter_bounds time lower upper)
    (_firstDefined := fun time _ _ => south_defined (Circle.reverseQuarter time))
    (_lastDefined := fun time lower _ => image_defined time lower)
    (_formsDefined := fun time _ _ component => scaled.forms_defined _ (metric_admitted _)
      (densityFactor.density_defined _ (metric_admitted _)) component)
    (point := fun time lower _ => image_normalized_point time lower)
    (velocity := fun time lower _ => by rewrite [parameter_jet]; exact signed_jet time lower)
    (tangentBound := 4) (displacementBound := 4) (remainderBound := 4)
    (tangentNonnegative := by decide) (remainderNonnegative := by decide)
    (tangent_le := fun time lower upper => by
      rewrite [parameter_jet]; exact Circle.reverseQuarter_tangent_bound time lower upper)
    (displacement := Circle.reverseQuarter_displacement_bound)
    (remainder := fun first last firstLower firstUpper lastLower lastUpper => by
      rewrite [parameter_jet]
      exact Circle.reverseQuarter_remainder_bound first last firstLower firstUpper lastLower lastUpper)
    (sourceObservation := south) (targetObservation := north)

/-- The actual chart/frame addition consumes the three same supplied whole observations and genuine coefficient
meanings.
-/
private def frame_addition (north common : (SideSources.trianglePrograms.get 0).Observation)
    (angular : Phases.Source.program.Observation) :
    Equivalence.NamedEquivalent north.output.name (CoherentNamed.add common.output angular.output).name :=
  north_admitted.add_output_equivalent_ofObservations image_admitted frame_admitted
    (fun time lower _ => by
      rewrite [north_coefficient, image_coefficient time lower, frame_coefficient time lower]
      ring1)
    north common angular

/-- The same original physical source pair sews to its retained angular source without replacing any
output/controller.
-/
private def sewn (south : (SideSources.trianglePrograms.get 2).Observation)
    (north : (SideSources.trianglePrograms.get 0).Observation)
    (angular : Phases.Source.program.Observation) :
    Equivalence.NamedEquivalent (CoherentNamed.add south.output north.output).name angular.output.name := by
  have source := Congruence.coherentAdd_respects
    south.output south.output north.output (CoherentNamed.add north.output angular.output)
    (Equivalence.NamedEquivalent.refl _) (frame_addition north north angular)
  have ordered := (Arithmetic.Add.coherentAdd_assoc south.output north.output angular.output).symm
  have paid := Congruence.coherentAdd_respects
    (CoherentNamed.add south.output north.output) (CoherentNamed.Coherence.exact 0)
    angular.output angular.output (nonlinear_pair south north) (Equivalence.NamedEquivalent.refl _)
  exact source.trans (ordered.trans (paid.trans (Arithmetic.Add.coherentAdd_zero_left angular.output)))

/-- The north role adopts the same original completed zero observation, including its retained comparison pointer. -/
private abbrev northObserved : (SideSources.trianglePrograms.get 0).Observation :=
  Intrinsic.zeroObserved

/-- The distinct extended south curve role adopts that original shared zero observation without a new factory. -/
private abbrev southObserved : (SideSources.trianglePrograms.get 2).Observation :=
  Intrinsic.zeroObserved

/-- The derived angular source adopts the original shared zero observation while retaining its own geometric
meaning.
-/
private abbrev angularObserved : Phases.Source.program.Observation := Intrinsic.zeroObserved

/-- Complete observation adoption preserves all original fields and controller pointers at each actual source role. -/
private theorem observations_original :
    northObserved = Intrinsic.zeroObserved ∧
    southObserved = Intrinsic.zeroObserved ∧
    angularObserved = Intrinsic.zeroObserved ∧
    northObserved.comparison = Intrinsic.zeroObserved.comparison ∧
    southObserved.comparison = Intrinsic.zeroObserved.comparison ∧
    angularObserved.comparison = Intrinsic.zeroObserved.comparison := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The retained physical pair comparison is constructed once from its genuine signed seam and old observations. -/
private def paired := nonlinear_pair southObserved northObserved

/-- The retained frame-aware seam comparison uses the same old source and angular observation operands. -/
private def compared := sewn southObserved northObserved angularObserved

/-- Both new paid comparisons retain their exact mathematical construction and original complete input
observations.
-/
private theorem comparisons_original : paired = nonlinear_pair southObserved northObserved ∧
    compared = sewn southObserved northObserved angularObserved := by
  exact ⟨rfl, rfl⟩

end Meridian

end

end Purelib.Examples.Geometry.Sphere.Reference.Seams.CutMaps.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Faces

open Purelib.Geometry.Space.Sphere.Stereographic

/-- Read the same original outgoing-radial Differential from its existing boundary spine. -/
private theorem radial_out_differential (face : Fin 8) : faceDifferential ⟨face, 0⟩ =
    (Corners.radials.get (Cells.quadrant face)).1 := by
  dsimp only [faceDifferential]
  rewrite [boundaryDifferentials_original]
  rfl

/-- Read the same original returning-radial Differential from its existing boundary spine. -/
private theorem radial_in_differential (face : Fin 8) : faceDifferential ⟨face, 2⟩ =
    (Corners.radials.get (Cells.quadrant face)).2 := by
  dsimp only [faceDifferential]
  rewrite [boundaryDifferentials_original]
  rfl

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Faces

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Exterior

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- Read the chronological incoming endpoint from the same saved negative-incoming interior operand. -/
public abbrev incoming (quarter : Quadrant) (position : Fin 3) : Canonical :=
  -((Corners.rights quarter) position)

/-- Read the same saved outgoing endpoint without constructing another tangent vector bank. -/
public abbrev outgoing (quarter : Quadrant) (position : Fin 3) : Canonical :=
  (Corners.lefts quarter) position

/-- The saved outgoing operand is the same original current side's initial formal jet at this mesh occurrence. -/
private theorem outgoing_jet (corner : Corner Octahedron.owner) :
    outgoing (Cells.quadrant corner.face) corner.position = (Faces.faceDifferential corner).tangent 0 := by
  rcases corner with ⟨face, position⟩
  have cases : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
  rcases cases with rfl | rfl | rfl
  · rewrite [Faces.radial_out_differential]
    dsimp only [outgoing, Corners.lefts]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, Corners.velocities, vectorOfFn_apply]
    rfl
  · rewrite [Faces.arc_differential]
    dsimp only [outgoing, Corners.lefts]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, Corners.velocities, vectorOfFn_apply]
    rfl
  · rewrite [Faces.radial_in_differential]
    dsimp only [outgoing, Corners.lefts]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, Corners.velocities, vectorOfFn_apply]
    rfl

/-- The saved incoming operand is the same original preceding side's terminal formal jet at this mesh occurrence. -/
private theorem incoming_jet (corner : Corner Octahedron.owner) :
    incoming (Cells.quadrant corner.face) corner.position = (Faces.faceDifferential corner.previous).tangent 1 := by
  have twice (value : Canonical) : -(-value) = value := by
    apply Canonical.ext <;> change -(-_) = _ <;> ring1
  rcases corner with ⟨face, position⟩
  have cases : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
  rcases cases with rfl | rfl | rfl
  · change incoming (Cells.quadrant face) 0 = (Faces.faceDifferential ⟨face, 2⟩).tangent 1
    rewrite [Faces.radial_in_differential]
    dsimp only [incoming, Corners.rights]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, Corners.velocities, vectorOfFn_apply]
    apply (twice _).trans
    exact (boundaries.radial_in_tangent _ _ 0).trans (boundaries.radial_in_tangent _ _ 1).symm
  · change incoming (Cells.quadrant face) 1 = (Faces.faceDifferential ⟨face, 0⟩).tangent 1
    rewrite [Faces.radial_out_differential]
    dsimp only [incoming, Corners.rights]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, Corners.velocities, vectorOfFn_apply]
    apply (twice _).trans
    exact (boundaries.radial_out_tangent _ _ 0).trans (boundaries.radial_out_tangent _ _ 1).symm
  · change incoming (Cells.quadrant face) 2 = (Faces.faceDifferential ⟨face, 1⟩).tangent 1
    rewrite [Faces.arc_differential]
    dsimp only [incoming, Corners.rights]
    rewrite [vectorOfFn_apply, vectorOfFn_apply, Corners.velocities, vectorOfFn_apply]
    exact twice _

/-- One actual exterior curve and its complete preparation retain their original quarter/corner endpoints. -/
public abbrev View (quarter : Quadrant) (position : Fin 3) : Type :=
  (curve : { actual : RationalCurve //
    actual = Line.segment (incoming quarter position) (outgoing quarter position) }) ×
    Prepared curve.val 0 1

/-- Adopt a supplied whole exterior view before computing only its genuinely missing curve and preparation. -/
public def prepare (quarter : Quadrant) (position : Fin 3) (cached : Option (View quarter position)) :
    View quarter position :=
  match cached with
  | some retained => retained
  | none =>
    let curve := Line.segment (incoming quarter position) (outgoing quarter position)
    ⟨⟨curve, rfl⟩, Prepared.ofCurve curve 0 1⟩

/-- Supplying an existing exterior view returns that same complete curve/preparation value. -/
private theorem prepare_saved (quarter : Quadrant) (position : Fin 3) (retained : View quarter position) :
    prepare quarter position (some retained) = retained := by rfl

/-- The absent branch computes the actual exterior line once and adopts its one new preparation. -/
private theorem prepare_original (quarter : Quadrant) (position : Fin 3) :
    prepare quarter position none =
      let curve := Line.segment (incoming quarter position) (outgoing quarter position)
      (⟨⟨curve, rfl⟩, Prepared.ofCurve curve 0 1⟩ : View quarter position) := by rfl

/-- Read the complete saved preparation under the actual exterior line equation, retaining its cached edge. -/
@[expose] public def view {quarter : Quadrant} {position : Fin 3} (actual : View quarter position) :
    Prepared (Line.segment (incoming quarter position) (outgoing quarter position)) 0 1 :=
  actual.2.cast actual.1.property

/-- The exterior curve transport retains the same supplied complete cleared edge. -/
private theorem view_edge {quarter : Quadrant} {position : Fin 3} (actual : View quarter position) :
    (view actual).edge = actual.2.edge :=
  Prepared.cast_edge actual.2 actual.1.property

/-- The actual exterior curve meets the preceding/current original formal side jets at this same mesh corner. -/
public theorem endpoint_jets (corner : Corner Octahedron.owner)
    (actual : View (Cells.quadrant corner.face) corner.position) :
    actual.1.val.point 0 = (Faces.faceDifferential corner.previous).tangent 1 ∧
      actual.1.val.point 1 = (Faces.faceDifferential corner).tangent 0 := by
  constructor
  · apply Eq.trans ?_ (incoming_jet corner)
    rewrite [actual.1.property, Line.segment_point]
    apply Canonical.ext <;> ring1
  · apply Eq.trans ?_ (outgoing_jet corner)
    rewrite [actual.1.property, Line.segment_point]
    apply Canonical.ext <;> ring1

/-- The genuine original interior determinant gives the chronological exterior determinant without a turn premise. -/
public theorem determinant (quarter : Quadrant) (position : Fin 3) :
    0 < (incoming quarter position).re * (outgoing quarter position).im -
      (incoming quarter position).im * (outgoing quarter position).re := by
  have original := Corners.Scans.determinant quarter position
  exact original.trans_eq (by
    dsimp only [incoming, outgoing]
    simp only [-eq_self, -iff_self, Basic.neg_re, Basic.neg_im]
    ring1)

/-- A genuine independent exterior scan retains the same supplied full curve/preparation view. -/
public abbrev Scan {quarter : Quadrant} {position : Fin 3} (actual : View quarter position) : Type :=
  Comparison (view actual).edge 1

/-- Adopt a supplied exterior comparison before using the existing exact affine scan constructor. -/
public def prepareScan {quarter : Quadrant} {position : Fin 3} (actual : View quarter position)
    (cached : Option (Scan actual)) : Scan actual :=
  match cached with
  | some retained => retained
  | none => Comparison.ofAffine (view actual).edge (by decide)
      (incoming quarter position) (outgoing quarter position)
      (Line.segment_edge_real _ _ (view actual))
      (Line.segment_edge_imaginary _ _ (view actual))
      (Line.segment_edge_start _ _ (view actual))
      (Line.segment_edge_stop _ _ (view actual)) (determinant quarter position).ne'

/-- Supplying the original full comparison retains its resolution, traversal, endpoint caches and computed count. -/
private theorem prepareScan_saved {quarter : Quadrant} {position : Fin 3} (actual : View quarter position)
    (retained : Scan actual) : prepareScan actual (some retained) = retained := by rfl

/-- The absent branch is exactly the original affine constructor on the same saved endpoint operands. -/
private theorem prepareScan_original {quarter : Quadrant} {position : Fin 3} (actual : View quarter position) :
    prepareScan actual none = Comparison.ofAffine (view actual).edge (by decide)
      (incoming quarter position) (outgoing quarter position)
      (Line.segment_edge_real _ _ (view actual))
      (Line.segment_edge_imaginary _ _ (view actual))
      (Line.segment_edge_start _ _ (view actual))
      (Line.segment_edge_stop _ _ (view actual)) (determinant quarter position).ne' := by rfl

/-- One whole exterior cache retains its original curve/preparation and independently computed comparison together. -/
public abbrev Cache (quarter : Quadrant) (position : Fin 3) : Type :=
  (actual : View quarter position) × Scan actual

/-- Adopt the whole existing cache before any curve, preparation, or scanner producer. -/
@[expose] public def complete (quarter : Quadrant) (position : Fin 3) (cached : Option (Cache quarter position)) :
    Cache quarter position :=
  match cached with
  | some retained => retained
  | none =>
    let actual := prepare quarter position none
    ⟨actual, prepareScan actual none⟩

/-- The full supplied exterior cache, including its original comparison, is returned unchanged. -/
private theorem complete_saved (quarter : Quadrant) (position : Fin 3) (retained : Cache quarter position) :
    complete quarter position (some retained) = retained := by rfl

/-- The absent whole-cache branch retains the one prepared view before its one genuine independent affine scan. -/
private theorem complete_original (quarter : Quadrant) (position : Fin 3) :
    complete quarter position none =
      let actual := prepare quarter position none
      (⟨actual, prepareScan actual none⟩ : Cache quarter position) := by rfl

/-
Further attachment obligations for this draft are explicit:
* Corner.exterior_scan_turn consumes the actual pointwise Gram/Frame and
  whole affine value law; the old interior Comparison remains independent;
* native ray=J(vertex)^-1*target ray uses the retained actual vertex J and
  inverse/action linearity, with the stationary base point kept separate.
No six-entry bank, metric record, source programme or desired count appears.
-/

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Exterior

namespace Purelib.Examples.Geometry.Sphere.Ordinary.Radial

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Examples.Geometry.Sphere.Reference.Curved
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Curvature.Signed

/-- The retained axis view keeps its actual original constant-curve equation. -/
public theorem curve_original (quarter : Quadrant) :
    SideSources.axes quarter = Line.segment (Sector.base quarter) (Sector.base quarter) := by
  dsimp only [SideSources.axes]
  exact vectorOfFn_apply _ _

/-- The same retained constant axis reads its complete original velocity value at every parameter. -/
private theorem point (quarter : Quadrant) (time : Rational) :
    (SideSources.axes quarter).point time = Sector.base quarter := by
  rewrite [curve_original, Line.segment_point]
  apply Canonical.ext
  all_goals ring1

/-- The same axis curve genuinely realizes the original outgoing radial velocity at every parameter. -/
private theorem outgoing (quarter : Quadrant) (time : Rational) :
    (SideSources.axes quarter).point time = (Corners.radials.get quarter).1.tangent time :=
  (point quarter time).trans (boundaries.radial_out_tangent quarter (Corners.radials.get quarter).1 time).symm

/-- Read the original three-quarter shift which gives the returning radial direction. -/
public abbrev returningQuarter (quarter : Quadrant) : Quadrant :=
  Quadrant.next (Quadrant.next (Quadrant.next quarter))

/-- The shifted original axis has exactly the original returning radial sign. -/
public theorem returning_base : ∀ quarter : Quadrant,
    Sector.base (returningQuarter quarter) = -Sector.base (Quadrant.next quarter) := by decide

/-- The same shifted axis realizes the original returning radial velocity without changing either curve owner. -/
private theorem returning (quarter : Quadrant) (time : Rational) :
    (SideSources.axes (returningQuarter quarter)).point time = (Corners.radials.get quarter).2.tangent time :=
  (point (returningQuarter quarter) time).trans ((returning_base quarter).trans
    (boundaries.radial_in_tangent quarter (Corners.radials.get quarter).2 time).symm)

/-- The retained old axis Differential supplies the actual zero acceleration of this additional velocity view. -/
private theorem acceleration (quarter : Quadrant) (time : Rational) :
    (SideSources.axisDifferentials.get quarter).tangent time = 0 := by
  have original := Line.segment_tangent (Sector.base quarter) (Sector.base quarter)
    ((SideSources.axisDifferentials.get quarter).cast (curve_original quarter)) time
  rewrite [Differential.cast_tangent] at original
  exact original.trans (by apply Canonical.ext <;>
    simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im, Basic.zero_re, Basic.zero_im] <;> ring1)

/-- One original constant-axis velocity view retains its exact old curve and Differential. -/
public abbrev Preparation (quarter : Quadrant) : Type :=
  { actual : Prepared (SideSources.axes quarter) 0 1 //
    actual.differential = SideSources.axisDifferentials.get quarter }

/-- Adopt an existing whole radial velocity preparation before constructing only its missing cleared edge. -/
public def prepare (quarter : Quadrant) (cached : Option (Preparation quarter)) : Preparation quarter :=
  match cached with
  | some retained => retained
  | none =>
    ⟨Prepared.ofDifferential (SideSources.axisDifferentials.get quarter) 0 1,
      Prepared.ofDifferential_differential _ _ _⟩

/-- A supplied radial velocity view is returned with every original cached field unchanged. -/
private theorem prepare_saved (quarter : Quadrant) (retained : Preparation quarter) :
    prepare quarter (some retained) = retained := by rfl

/-- The absent branch adopts the old axis Differential and creates just its one new preparation. -/
private theorem prepare_original (quarter : Quadrant) :
    prepare quarter none =
      (⟨Prepared.ofDifferential (SideSources.axisDifferentials.get quarter) 0 1,
        Prepared.ofDifferential_differential _ _ _⟩ : Preparation quarter) := by rfl

/-- Read the same preparation at its exact original constant-line index, retaining all its caches. -/
@[expose] public def view {quarter : Quadrant} (actual : Preparation quarter) :
    Prepared (Line.segment (Sector.base quarter) (Sector.base quarter)) 0 1 :=
  actual.val.cast (curve_original quarter)

/-- Curve-index transport keeps the complete same original cleared edge. -/
private theorem view_edge {quarter : Quadrant} (actual : Preparation quarter) :
    (view actual).edge = actual.val.edge := Prepared.cast_edge _ _

/-- The original axis has unit coordinate norm, independently of any scan or angular reading. -/
public theorem norm : ∀ quarter : Quadrant,
    (Sector.base quarter).re ^ 2 + (Sector.base quarter).im ^ 2 = 1 := by decide

/-- The actual constant-coordinate table has its true unit quadrance floor on the original prepared interval. -/
private def clearance {quarter : Quadrant} (actual : Preparation quarter) :
    Certificate (view actual).edge.realPart (view actual).edge.imagPart
      ⟨(view actual).edge.start, (view actual).edge.stop, by
        rewrite [Line.segment_edge_start, Line.segment_edge_stop]
        decide⟩ :=
  ⟨1, by decide, by
    intro time _inside
    rewrite [Line.segment_edge_real, Line.segment_edge_imaginary]
    have reading :
        ((Sector.base quarter).re + time * ((Sector.base quarter).re - (Sector.base quarter).re)) ^ 2 +
          ((Sector.base quarter).im + time * ((Sector.base quarter).im - (Sector.base quarter).im)) ^ 2 = 1 :=
      (by ring1 : _ = (Sector.base quarter).re ^ 2 + (Sector.base quarter).im ^ 2).trans (norm quarter)
    rewrite [reading]
    exact Purelib.Data.Rat.Fraction.Order.Basic.le_refl 1⟩

/-- An independent radial-velocity comparison retains this same original axis preparation and its actual count. -/
public abbrev Scan {quarter : Quadrant} (actual : Preparation quarter) : Type := Comparison (view actual).edge 1

/-- Adopt a supplied independent comparison before running the existing exact scanner on a genuine unit floor. -/
public def prepareScan {quarter : Quadrant} (actual : Preparation quarter) (cached : Option (Scan actual)) :
    Scan actual :=
  match cached with
  | some retained => retained
  | none => Comparison.scan (view actual).edge (by decide)
      (by rewrite [Line.segment_edge_start, Line.segment_edge_stop]; decide) (clearance actual)

/-- The supplied radial comparison is retained as the same full resolution/traversal/endpoint tuple. -/
private theorem prepareScan_saved {quarter : Quadrant} (actual : Preparation quarter) (retained : Scan actual) :
    prepareScan actual (some retained) = retained := by rfl

/-- The absent branch is exactly the original exact scanner and its genuinely proved constant quadrance floor. -/
private theorem prepareScan_original {quarter : Quadrant} (actual : Preparation quarter) :
    prepareScan actual none = Comparison.scan (view actual).edge (by decide)
      (by rewrite [Line.segment_edge_start, Line.segment_edge_stop]; decide) (clearance actual) := by rfl

/-- One complete radial velocity cache retains its original preparation and independent scan. -/
public abbrev Cache (quarter : Quadrant) : Type := (actual : Preparation quarter) × Scan actual

/-- Adopt the whole radial velocity cache before any preparation or scanner computation. -/
@[expose] public def complete (quarter : Quadrant) (cached : Option (Cache quarter)) : Cache quarter :=
  match cached with
  | some retained => retained
  | none =>
    let actual := prepare quarter none
    ⟨actual, prepareScan actual none⟩

/-- A supplied complete radial cache retains the same preparation, Differential and comparison pointers. -/
private theorem complete_saved (quarter : Quadrant) (retained : Cache quarter) :
    complete quarter (some retained) = retained := by rfl

/-- The absent whole-cache branch prepares only the missing edge and then its independent exact scan. -/
private theorem complete_original (quarter : Quadrant) :
    complete quarter none =
      let actual := prepare quarter none
      (⟨actual, prepareScan actual none⟩ : Cache quarter) := by rfl

/-
The physical assignment is an explicit additional relation, not a new name
for an old programme or equality of different nominal curve factories:
* (SideSources.axes q).point(t) = (Corners.radials.get q).1.tangent(t);
* axes(next(next(next q))).point(t) = (Corners.radials.get q).2.tangent(t);
* the retained axis Differential reads zero acceleration via Line.segment_tangent;
* both original source radial curves keep their own endpoints/domains and
  independently retained physical chart occurrence.
Comparison.scan is the existing exact scanner after a true whole constant
norm certificate, with any supplied complete comparison adopted first.
No new axis curve, Differential, source programme or Observation is built.
-/

end Purelib.Examples.Geometry.Sphere.Ordinary.Radial

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved

open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation (FaceData)
open Purelib.Topology.Surface.Triangulation

/-- Each supplied original reference-map row fixes the same retained native mesh corner.

The map equation is consumed at its original quadrant index. The original
reference input keeps its existing coordinate vector; the three vertex
equations use no boundary or coordinate-bank preparation.
-/
public theorem reference_map_vertex (forward : VectorData RationalMap 4)
    (forwardOriginal : ∀ index, forward.get index = Sector.Triangle.toSector index)
    (corner : Corner Octahedron.owner) :
    (forward.get (Cells.quadrant corner.face)).eval
      ((Reference.inputs corner.face).points corner.position) =
        (Reference.inputs corner.face).points corner.position := by
  rewrite [forwardOriginal, boundary_native_point]
  have fixed := Sector.Triangle.toSector_vertices (Cells.quadrant corner.face)
  have positions : corner.position = 0 ∨ corner.position = 1 ∨ corner.position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) corner.position
  dsimp only [Cells.cornerPoint]
  rcases positions with first | second | third
  · rewrite [first]
    exact fixed.1
  · rewrite [second]
    exact fixed.2.1
  · rewrite [third]
    exact fixed.2.2

/-- The same original reference inputs and global labels retain their physical vertices under the saved reference maps.

Only the physical position function is composed with the supplied map
row. The existing mesh, input coordinate cache, vertex labels and original
native position functions remain the parents of this certificate.
-/
public theorem reference_vertex_images (forward : VectorData RationalMap 4)
    (forwardOriginal : ∀ index, forward.get index = Sector.Triangle.toSector index) :
    FaceData.VertexImages Octahedron.owner Reference.inputs
      (fun face point => Cells.position face ((forward.get (Cells.quadrant face)).eval point))
      Cells.vertexPosition := by
  intro corner
  exact (congrArg (Cells.position corner.face) (reference_map_vertex forward forwardOriginal corner)).trans
    (vertex_images corner)

end Purelib.Examples.Geometry.Sphere.Reference.Curved
