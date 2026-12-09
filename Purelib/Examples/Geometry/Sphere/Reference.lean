module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Circle.Basic
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Topology.Surface.Triangulation.Link.Path
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map
import Purelib.Data.Gaussian.Cast
import Purelib.Integration.Program.Gaussian.Scale
import Purelib.Polynomial.Dense.Gaussian.Derivative
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Integration.Program.Comparison
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame.Source
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.List.Map
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Tactic.Ring
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Source.Occurrences
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Bounds
import Purelib.Integration.Program.Gaussian.Admission.Reparameterization.Chain
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Refinement.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.RationalFunctions.Curve.Turning.Program
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Path
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression.Source.Path
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Cap.Map.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Differential
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.RationalFunctions.Ascending.Rational.Derivative
import Purelib.Polynomial.Ascending.Rational.Evaluation
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Angular
import Purelib.Data.Gaussian.Field
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Canonical.Circle.Logarithm.Admission
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond
import Purelib.RationalFunctions.Curve.Scale
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
public import Purelib.RationalFunctions.Curve.Canonical.Circle.Source
import Purelib.RationalFunctions.Curve.Canonical.Circle.Parameter.Diamond.Program
public import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Filling.Source
import Purelib.Topology.Surface.Triangulation.Boundary.Components
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Interval
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.RationalFunctions.Curve.Canonical.Line.Weights
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Contraction

import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Differential
import Purelib.RationalFunctions.Curve.Canonical.Circle.Turning
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.FrameSources

/-!
# Reference on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation
open Purelib.Geometry.Surfaces.Triangulation.Turning (CommonParameter Expression)
open Purelib.Geometry.Rational.Plane.Turn (Direction)
open Purelib.Topology.Surface.Triangulation (Corner CornerEnumeration)
open Purelib.Topology.Surface.Triangulation

/-- Retain the constant unit reference form separately from the original varying smooth sphere metric. -/
@[expose] public def form : Gram Rational := Gram.ofCoefficients 1 0 1

/-- The three local reference vertices read the same original curved chart corner coordinates in cyclic order. -/
@[expose] public def points (face : Fin 8) : VectorData (Point Rational) 3 :=
  vectorOfFn fun position => Cells.cornerPoint ⟨face, position⟩

/-- Each local reference vertex is the original coordinate at that same bounded face-corner occurrence. -/
public theorem point_original (face : Fin 8) (position : Fin 3) :
    points face position = Cells.cornerPoint ⟨face, position⟩ := vectorOfFn_apply _ _

/-- Each original face receives its own unchanged local corner bank and the same retained reference form. -/
@[expose] public def inputs : VectorData FaceData 8 := vectorOfFn fun face => ⟨form, points face⟩

/-- The actual finite face checker accepts the positive reference form and all eight original oriented corner banks. -/
public theorem admitted : ∀ face : Fin 8, (Face.prepare Octahedron.owner face (inputs face)).Accepted := by
  decide

/-- Materialize every genuinely missing checked reference face once at its original bounded face index. -/
@[expose] public def bank : FaceBank Octahedron.owner inputs := FaceBank.ofConditions Octahedron.owner inputs admitted

/-- Each coordinate reference edge has its actual radial or equatorial chord quadrance. -/
private theorem outgoing_value : ∀ (face : Fin 8) (position : Fin 3),
    (inputs face).form.quadrance (Purelib.Geometry.Plane.Point.Vector.displacement
      ((inputs face).points position) ((inputs face).points (Corner.nextPosition position))) =
        if position.val = 1 then 2 else 1 := by decide

/-- The original incidence pairs equatorial occurrences with equatorial occurrences and radial ones with radial ones. -/
private theorem paired_kind : ∀ cell : Fin Octahedron.owner.internalEdges.length,
    (Octahedron.surface.incidence.corner (.interior cell false)).position.val = 1 ↔
      (Octahedron.surface.incidence.corner (.interior cell true)).position.val = 1 := by decide

/-- The original twelve incidence cells pair equal outgoing reference quadrances in their retained face caches. -/
public theorem matched (cell : Fin Octahedron.owner.internalEdges.length) :
    Realization.MatchedEdge Octahedron.surface bank cell := by
  dsimp only [Realization.MatchedEdge, Realization.edgeQuadrance]
  rewrite [(bank.get _).quadrance_readback, (bank.get _).quadrance_readback]
  rewrite [outgoing_value, outgoing_value]
  by_cases equatorial : (Octahedron.surface.incidence.corner (.interior cell false)).position.val = 1
  · rewrite [ite_eq_left equatorial, ite_eq_left ((paired_kind cell).mp equatorial)]
    rfl
  · have radial : (Octahedron.surface.incidence.corner (.interior cell true)).position.val ≠ 1 :=
      fun impossible => equatorial ((paired_kind cell).mpr impossible)
    rewrite [ite_eq_right equatorial, ite_eq_right radial]
    rfl

/-- Adopt the actual eight reference faces and twelve independently matched original incidence cells. -/
@[expose] public def realization : Realization Octahedron.surface inputs := Realization.ofBank bank matched

/-- Every retained reference form has the same original determinant one. -/
public theorem parameters : ∀ face : Fin 8, (inputs face).form.determinant = 1 := by decide

/-- The common parameter bank retains the original eight unit-factor reference maps once. -/
@[expose] public def common : CommonParameter realization.bank 1 := CommonParameter.ofConstant (by decide) parameters

/-- Retain both actual original twenty-four-corner orders and their geometric finite permutation. -/
@[expose] public def enumeration := CornerEnumeration.ofManifold Octahedron.surface

/-- Build the missing signed reference expression and its own independently scanned original path once. -/
@[expose] public def actual := Expression.Source.reference common

/-- The independently checked original corner enumeration closes the same retained reference path. -/
public theorem closed : actual.path.terminal = Direction.one := actual.terminal enumeration

/-- The original reference scanner reads the Euler integer of the same retained octahedral incidence. -/
private theorem count_euler : actual.path.original.crossings = Octahedron.owner.eulerCharacteristic :=
  actual.crossings enumeration

/-- The retained original physical frame scan carries the opposite orientation to that independent reference. -/
public theorem frame_euler : -winding = Octahedron.owner.eulerCharacteristic := by
  have original : winding = comparisons.wholeTurn.winding := by
    change comparisons.wholeCrossings = comparisons.wholeTurn.winding
    rewrite [comparisons.wholeCrossings_eq, comparisons.wholeTurn_eq]
    rfl
  exact (congrArg (fun count : Int => -count) original).trans comparisons.winding_euler

/-- Both original independent scanner integers retain their genuine opposite orientation on the same surface. -/
private theorem opposite_counts : -winding = actual.path.original.crossings := frame_euler.trans count_euler.symm

end Purelib.Examples.Geometry.Sphere.Reference

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Topology.Surface.Triangulation (Corner)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- The actual completed reference input retains its same original local coordinate bank. -/
public theorem input_points (face : Fin 8) : (Reference.inputs face).points = Reference.points face := by
  dsimp only [Reference.inputs]
  rewrite [vectorOfFn_apply]
  rfl

/-- Read one original completed reference coordinate entry without replaying its point-vector constructor. -/
public abbrev referencePoint (face : Fin 8) (position : Fin 3) := (Reference.inputs face).points position

/-- Construct one missing chord from the same retained primary-face entry and its two cached endpoints. -/
public def chordAt (quarter : Quadrant) : RationalCurve :=
  let retained := Reference.inputs (Cells.primaryFace quarter)
  let first := retained.points 1
  let last := retained.points 2
  Line.segment (⟨first.x, first.y⟩ : Canonical) ⟨last.x, last.y⟩

/-- The four missing straight reference chords retain the original two coordinate-axis endpoint caches. -/
@[expose] public def chords := vectorOfFn chordAt

/-- Each cached chord reads the same original axis-endpoint affine curve without rebuilding it. -/
public theorem chord_original (quarter : Quadrant) : chords quarter =
    Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter)) := by
  dsimp only [chords]
  rewrite [vectorOfFn_apply]
  dsimp only [chordAt]
  rewrite [input_points, Reference.point_original, Reference.point_original]
  change Line.segment (Sector.base (Cells.quadrant (Cells.primaryFace quarter)))
    (Sector.base (Quadrant.next (Cells.quadrant (Cells.primaryFace quarter)))) = _
  rewrite [Cells.quadrant_primary]
  rfl

/-- Each chord retains the same two coordinate entries of the original eight-face reference input bank. -/
private theorem chord_reference (face : Fin 8) : chords (Cells.quadrant face) =
    Line.segment (⟨(referencePoint face 1).x, (referencePoint face 1).y⟩ : Canonical)
      (⟨(referencePoint face 2).x, (referencePoint face 2).y⟩ : Canonical) := by
  dsimp only [referencePoint]
  rewrite [chord_original, input_points, Reference.point_original, Reference.point_original]
  rfl

/-- Both original radial boundary owners are exactly their same-reference endpoint curves, before any scanning. -/
public theorem radial_reference (face : Fin 8) (position : Fin 3) (radial : position.val ≠ 1) :
    Cells.boundaryCurve boundaries ⟨face, position⟩ =
      Line.segment (⟨(referencePoint face position).x, (referencePoint face position).y⟩ : Canonical)
        (⟨(referencePoint face (Corner.nextPosition position)).x,
          (referencePoint face (Corner.nextPosition position)).y⟩ : Canonical) := by
  dsimp only [referencePoint]
  have positions : ∀ selected : Fin 3, selected = 0 ∨ selected = 1 ∨ selected = 2 := by decide
  rcases positions position with zero | one | two
  · cases zero
    change boundaries.curve (Cells.quadrant face) 0 = _
    rewrite [boundaries.radial_out_curve, input_points, Reference.point_original, Reference.point_original]
    rfl
  · exact False.elim (radial (congrArg Fin.val one))
  · cases two
    change boundaries.curve (Cells.quadrant face) 2 = _
    rewrite [boundaries.radial_in_curve, input_points, Reference.point_original, Reference.point_original]
    rfl

/-- Retain the four missing chord differentials once, keeping the old curved differential bank. -/
@[expose] public def chordDifferentials := DependentVector.ofFn fun quarter : Quadrant =>
  Differential.ofCurve (chords quarter)

/-- The original next axis is the same actual first axis multiplied by the unit quarter rotation. -/
public theorem next_base : ∀ quarter : Quadrant,
    Sector.base (Quadrant.next quarter) = Sector.base quarter * (⟨0, 1⟩ : Canonical) := by decide

/-- The supplied original chord differential reads the exact displacement of its same two retained endpoints. -/
public theorem chord_velocity (quarter : Quadrant) (time : Rational) :
    (chordDifferentials.get quarter).tangent time = Sector.base (Quadrant.next quarter) - Sector.base quarter := by
  have fromEquation (curve : RationalCurve)
      (same : curve = Line.segment (Sector.base quarter) (Sector.base (Quadrant.next quarter)))
      (original : Differential curve) : original.tangent time =
        Sector.base (Quadrant.next quarter) - Sector.base quarter := by
    cases same
    exact Line.segment_tangent _ _ original time
  exact fromEquation _ (chord_original quarter) (chordDifferentials.get quarter)

/-- That same chord velocity reads the actual retained quadrant factor times the reference diagonal. -/
public theorem chord_tangent (quarter : Quadrant) (time : Rational) :
    (chordDifferentials.get quarter).tangent time = Sector.base quarter * (⟨-1, 1⟩ : Canonical) := by
  rewrite [chord_velocity, next_base]
  apply Canonical.ext <;> simp only [-eq_self, -iff_self,
    Basic.mul_re, Basic.mul_im, Basic.sub_re, Basic.sub_im] <;> ring1

/-- The original curved arc differential has its genuine denominator-cleared vector coefficient. -/
private theorem arc_tangent (quarter : Quadrant) (time : Rational) :
    (preparations.get quarter).differential.tangent time *
        (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) =
      Sector.base quarter * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical) := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (Sector.base quarter))
      (original : Differential curve) : original.tangent time *
          (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) =
        Sector.base quarter * (⟨-(4 * time), 2 * (1 - time ^ 2)⟩ : Canonical) := by
    cases same
    exact Circle.tangent_denominator_square _ original time
  exact fromEquation _ (boundaries.arc_curve quarter) (preparations.get quarter).differential

/-- The explicit moving phase is retained separately from both original curve and derivative owners. -/
@[expose] public def phase (time : Rational) : Canonical := ⟨1 + 2 * time - time ^ 2, time ^ 2 + 2 * time - 1⟩

/-- The same actual curved tangent is the original chord tangent times its true nonconstant phase and clearing factor.

This is a whole-parameter formal differential identity. Both supplied
original quotient-rule banks remain operands; no derivative is inferred
from endpoint or pointwise curve equality.
-/
public theorem tangent_product (quarter : Quadrant) (time : Rational) :
    (preparations.get quarter).differential.tangent time *
        (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) =
      (chordDifferentials.get quarter).tangent time * phase time := by
  rewrite [arc_tangent, chord_tangent, Basic.mul_assoc]
  apply congrArg (fun value : Canonical => Sector.base quarter * value)
  apply Canonical.ext <;> dsimp only [phase] <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The same moving phase begins at the actual negative quarter-diagonal rather than the identity. -/
private theorem phase_initial : phase 0 = (⟨1, -1⟩ : Canonical) := by decide

/-- The actual moving factor has a true positive coordinate throughout the original closed interval. -/
private theorem phase_positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : 0 < (phase time).re := by
  have product := Arithmetic.mul_nonneg_direct lower
    (Arithmetic.sub_nonneg_direct upper)
  have total := Arithmetic.add_le_add_direct lower product
  have zero : (0 : Rational) + 0 = 0 := by decide
  rewrite [zero] at total
  have one : (1 : Rational) + 0 = 1 := by decide
  have displayed : 1 + (time + time * (1 - time)) = (phase time).re := by
    dsimp only [phase]
    ring1
  have floor : (1 : Rational) ≤ (phase time).re := by
    have actual := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 : Rational)) total
    rewrite [one] at actual
    exact actual.trans_eq displayed
  exact (by decide : (0 : Rational) < 1).trans_le floor

/-- Its actual terminal phase is a positive multiple of the opposite diagonal. -/
private theorem phase_terminal : phase 1 = (⟨2, 2⟩ : Canonical) := by decide

/-- The original actual cap map adopts the same four already retained arc preparations once. -/
@[expose] public def capMaps := Sector.Cap.Map.ofPreparations preparations

/-- Every stored cap map reads its actual same-preparation constructor at that original bounded quarter. -/
public theorem cap_original (quarter : Quadrant) : capMaps quarter =
    Sector.Cap.Map.ofPrepared (preparations.get quarter) := Sector.Cap.Map.ofPreparations_get _ _

/-- Retain the genuine formal first/second/Jacobian cache for each missing cap map once. -/
@[expose] public def capPartials := DependentVector.ofFn fun quarter : Quadrant =>
  RationalMap.Expressions.ofMap (capMaps quarter)

/-- The actual whole curved edge of the same cap map is the original retained sphere boundary at identical time. -/
private theorem arc_point (quarter : Quadrant) (time : Rational) :
    (capMaps quarter).eval ⟨1, time⟩ = boundaries.point quarter 1 time := by
  rewrite [cap_original, Sector.Cap.Map.eval, Sector.Cap.parameterize_one]
  rfl

/-- Each original chart interprets the same full curved cap edge through its actual retained sphere position map. -/
private theorem surface_arc (face : Fin 8) (time : Rational) :
    Cells.position face ((capMaps (Cells.quadrant face)).eval ⟨1, time⟩) =
      Cells.boundaryPosition boundaries ⟨face, 1⟩ time := by
  rewrite [arc_point]
  rfl

/-- The actual straight cap edge is the same retained coordinate triangle edge at every affine parameter. -/
public theorem chord_point (quarter : Quadrant) (time : Rational) :
    (⟨((chords quarter).point time).re, ((chords quarter).point time).im⟩ : Point Rational) =
      Sector.Triangle.parameterize quarter (1 - time) time := by
  rewrite [chord_original, Line.segment_point, Sector.Triangle.parameterize, Quadrant.next_axis]
  apply Point.ext <;> dsimp only [Sector.base, Point.Affine.affineCombinationThree]
  all_goals
    rewrite [Quadrant.next_axis]
    ring1

/-- The same cap's terminal-time edge reads the actual independent reference chord over its entire original interval. -/
public theorem cap_chord (quarter : Quadrant) (time : Rational) :
    (capMaps quarter).eval ⟨time, 1⟩ =
      (⟨((chords quarter).point time).re, ((chords quarter).point time).im⟩ : Point Rational) := by
  rewrite [cap_original, Sector.Cap.Map.eval, Sector.Cap.parameterize_terminal]
  exact (chord_point quarter time).symm

/-- The supplied cap partial bank reads the same curved edge's genuine retained formal tangent. -/
public theorem arc_partial (quarter : Quadrant) (time : Rational) :
    (⟨(((capPartials.get quarter).first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
      (((capPartials.get quarter).first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩ : Point Rational) =
      ⟨((preparations.get quarter).differential.tangent time).re,
        ((preparations.get quarter).differential.tangent time).im⟩ := by
  have fromEquation (map : RationalMap) (same : map = Sector.Cap.Map.ofPrepared (preparations.get quarter))
      (original : RationalMap.Expressions map) :
      (⟨((original.first.get 1).get 0).eval (Point.environment ⟨1, time⟩),
        ((original.first.get 1).get 1).eval (Point.environment ⟨1, time⟩)⟩ : Point Rational) =
      Sector.Cap.Differential.timePartial (preparations.get quarter) 1 time := by
    cases same
    rewrite [original.first_eq, original.first_eq, Point.environment_zero, Point.environment_one]
    exact Sector.Cap.Map.time_partial _ _
  apply (fromEquation _ (cap_original quarter) (capPartials.get quarter)).trans
  apply Point.ext <;> dsimp only [Sector.Cap.Differential.timePartial, Sector.Radial.arcTangent,
    Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.tangent, Point.Vector.scale] <;> ring1

/-- The same supplied cap partial bank reads the independent original chord's genuine formal tangent. -/
public theorem chord_partial (quarter : Quadrant) (time : Rational) :
    (⟨(((capPartials.get quarter).first.get 0).get 0).eval (Point.environment ⟨time, 1⟩),
      (((capPartials.get quarter).first.get 0).get 1).eval (Point.environment ⟨time, 1⟩)⟩ : Point Rational) =
      ⟨((chordDifferentials.get quarter).tangent time).re,
        ((chordDifferentials.get quarter).tangent time).im⟩ := by
  have fromEquation (map : RationalMap) (same : map = Sector.Cap.Map.ofPrepared (preparations.get quarter))
      (original : RationalMap.Expressions map) :
      (⟨((original.first.get 0).get 0).eval (Point.environment ⟨time, 1⟩),
        ((original.first.get 0).get 1).eval (Point.environment ⟨time, 1⟩)⟩ : Point Rational) =
      Sector.Cap.Differential.scalePartial (preparations.get quarter) 1 := by
    cases same
    rewrite [original.first_eq, original.first_eq, Point.environment_zero, Point.environment_one]
    exact Sector.Cap.Map.scale_partial _ _
  apply (fromEquation _ (cap_original quarter) (capPartials.get quarter)).trans
  dsimp only [Sector.Cap.Differential.scalePartial, Sector.Radial.arcPoint]
  change Point.Vector.displacement (Quadrant.axis quarter) (boundaries.point quarter 1 1) = _
  rewrite [(boundaries.arc_endpoints quarter).2, chord_velocity]
  apply Point.ext <;> dsimp only [Point.Vector.displacement, Sector.base]
  all_goals
    simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im]
    rfl

end Purelib.Examples.Geometry.Sphere.Reference.Curved

namespace Purelib.Examples.Geometry.Sphere.Reference.Reversal

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Polynomial.Ascending.Rational

/-- The actual missing coefficient owner reads the original nonlinear quarter reversal on its whole real domain. -/
@[expose] public def parameter : RationalPolynomial := ⟨⟨[1, -1]⟩, ⟨[1, 1]⟩⟩

/-- Its genuine quotient-rule derivative tables are materialized once from those same retained coefficients. -/
@[expose] public def parameterDerivative := parameter.derivative

/-- The same original numerator reads one minus the supplied parameter. -/
public theorem numerator (time : Rational) : Evaluation.scalarEval time parameter.numerator = 1 - time := by
  change 1 + time * (-1 + time * 0) = 1 - time
  ring1

/-- The same retained denominator reads the true positive quarter-reversal denominator. -/
public theorem denominator (time : Rational) : Evaluation.scalarEval time parameter.denominator = 1 + time := by
  change 1 + time * (1 + time * 0) = 1 + time
  ring1

/-- The nonlinear parameter expression is defined at every original nonnegative source time. -/
private theorem defined (time : Rational) (lower : 0 ≤ time) : parameter.Defined ⟨time, 0⟩ :=
  parameter.defined_scalar time ((denominator time).trans_ne (Circle.reverseQuarter_denominator time lower).ne')

/-- Its actual retained quotient reads the original nonlinear parameter map rather than an affine reversal. -/
public theorem value (time : Rational) (lower : 0 ≤ time) :
    parameter.eval ⟨time, 0⟩ = (⟨Circle.reverseQuarter time, 0⟩ : Canonical) := by
  have original := parameter.eval_scalar time
    ((denominator time).trans_ne (Circle.reverseQuarter_denominator time lower).ne')
  rewrite [numerator, denominator] at original
  exact original

/-- The two actual formal derivative tables read the genuine negative numerator and squared positive denominator. -/
private theorem partial_tables (time : Rational) : Evaluation.scalarEval time parameterDerivative.numerator = -2 ∧
    Evaluation.scalarEval time parameterDerivative.denominator = (1 + time) ^ 2 := by
  dsimp only [parameterDerivative, RationalPolynomial.derivative, parameter, Basic.mul, Basic.mulCoefficients,
    Basic.add, Basic.addCoefficients, Basic.scale, Derivative.derivative, Derivative.derivativeFrom,
    Evaluation.scalarEval, Evaluation.scalarEvalCoefficients, List.map]
  constructor <;> ring1

/-- The positive original reversal denominator has its genuine positive square. -/
public theorem square_positive (time : Rational) (lower : 0 ≤ time) : 0 < (1 + time) ^ 2 := by
  have positive := Circle.reverseQuarter_denominator time lower
  exact (Arithmetic.mul_pos_direct positive positive).trans_eq (by ring1)

/-- Reading the once-retained derivative expression gives the actual signed nonlinear parameter Jacobian. -/
public theorem tangent (time : Rational) (lower : 0 ≤ time) :
    parameterDerivative.eval ⟨time, 0⟩ = (⟨-2 / (1 + time) ^ 2, 0⟩ : Canonical) := by
  have original := parameterDerivative.eval_scalar time
    ((partial_tables time).2.trans_ne (square_positive time lower).ne')
  rewrite [(partial_tables time).1, (partial_tables time).2] at original
  exact original

/-- The actual original quarter map reverses orientation everywhere on the full retained interval. -/
public theorem tangent_negative (time : Rational) (lower : 0 ≤ time) :
    (parameterDerivative.eval ⟨time, 0⟩).re < 0 := by
  rewrite [tangent time lower]
  change (-2 : Rational) / (1 + time) ^ 2 < 0
  rewrite [Fraction.Field.div_eq_mul_inv_direct]
  exact Arithmetic.mul_neg_of_neg_of_pos_direct (by decide)
    (Fraction.Order.Field.inv_pos_direct (square_positive time lower))

/-- Every original circle parameter has a genuinely positive scalar denominator. -/
private theorem circle_positive (time : Rational) : 0 < 1 + time ^ 2 := by
  have floor := Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl (1 : Rational))
    (Arithmetic.sq_nonneg_direct time)
  change (1 : Rational) ≤ 1 + time ^ 2 at floor
  exact (by decide : (0 : Rational) < 1).trans_le floor

/-- The original nonlinear reversal relates the two genuine circle denominators by its actual clearing square. -/
private theorem circle_denominators (time : Rational) (lower : 0 ≤ time) :
    (1 + (Circle.reverseQuarter time) ^ 2) * (1 + time) ^ 2 = 2 * (1 + time ^ 2) := by
  have actual := Circle.reverseQuarter_product time (Circle.reverseQuarter_denominator time lower).ne'
  calc
    _ = (1 + time) ^ 2 + (Circle.reverseQuarter time * (1 + time)) ^ 2 := by ring1
    _ = (1 + time) ^ 2 + (1 - time) ^ 2 :=
      congrArg (fun value : Rational => (1 + time) ^ 2 + value ^ 2) actual
    _ = _ := by ring1

/-- The actual reversed parameter Jacobian transforms the target circle generator to its signed source generator. -/
public theorem generator (time : Rational) (lower : 0 ≤ time) :
    (2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2) =
      -2 / (1 + time ^ 2) := by
  have first := circle_positive (Circle.reverseQuarter time)
  have second := square_positive time lower
  have third := circle_positive time
  apply Fraction.Field.mul_right_cancel_of_ne
    (Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) third).ne'
  calc
    _ = ((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2)) *
        ((1 + (Circle.reverseQuarter time) ^ 2) * (1 + time) ^ 2) :=
      congrArg (fun value : Rational =>
        ((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2)) * value)
        (circle_denominators time lower).symm
    _ = ((2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (1 + (Circle.reverseQuarter time) ^ 2)) *
        ((-2 / (1 + time) ^ 2) * (1 + time) ^ 2) := by ring1
    _ = -4 := by
      rewrite [Fraction.Field.div_mul_cancel_of_ne _ _ first.ne',
        Fraction.Field.div_mul_cancel_of_ne _ _ second.ne']
      decide
    _ = (-2 / (1 + time ^ 2)) * (2 * (1 + time ^ 2)) := by
      have actual := Fraction.Field.div_mul_cancel_of_ne (-2) (1 + time ^ 2) third.ne'
      calc
        _ = ((-2 / (1 + time ^ 2)) * (1 + time ^ 2)) * 2 := by rewrite [actual]; decide
        _ = _ := by ring1

end Purelib.Examples.Geometry.Sphere.Reference.Reversal

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam)
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical

/-- Read the same retained quarter point in its actual original Gaussian curve carrier. -/
public abbrev point (quarter : Quadrant) (time : Rational) := (boundaries.curve quarter 1).point time

/-- Read the same retained original formal tangent without constructing a new differential. -/
public abbrev velocity (quarter : Quadrant) (time : Rational) :=
  (preparations.get quarter).differential.tangent time

/-- The actual original unit-radius certificate excludes zero for the same source point. -/
public theorem nonzero (quarter : Quadrant) (time : Rational) : point quarter time ≠ 0 := by
  intro zero
  have actual := boundaries.arc_radius quarter time
  rewrite [radiusSquared_eval] at actual
  change (point quarter time).re * (point quarter time).re +
    (point quarter time).im * (point quarter time).im = 1 at actual
  rewrite [zero] at actual
  change (0 : Rational) = 1 at actual
  exact (by decide : (0 : Rational) ≠ 1) actual

/-- The original supplied quotient-rule tangent reads its actual imaginary generator at the same original point. -/
public theorem generator (quarter : Quadrant) (time : Rational) :
    velocity quarter time = (⟨0, 2 / (1 + time ^ 2)⟩ : Canonical) * point quarter time := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (Sector.base quarter))
      (original : Differential curve) : original.tangent time / curve.point time =
        (⟨0, 2 / (1 + time ^ 2)⟩ : Canonical) := by
    cases same
    exact Circle.logarithmic_derivative _ (Sector.Boundaries.base_nonzero quarter) original time
  have actual := fromEquation _ (boundaries.arc_curve quarter) (preparations.get quarter).differential
  apply (Purelib.Algebra.Field.ExplicitField.div_mul_cancel
    (velocity quarter time) (nonzero quarter time)).symm.trans
  exact congrArg (fun value : Canonical => value * point quarter time) actual

/-- The same two actual quarter positions meet under the genuine nonlinear parameter reversal. -/
private theorem reflected_point (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    point (Quadrant.reflected quarter) (Circle.reverseQuarter time) = (point quarter time).conj := by
  have actual := boundaries.arc_reflected quarter time lower
  apply Canonical.ext
  · exact congrArg Point.x actual
  · exact congrArg Point.y actual

/-- The actual signed nonlinear Jacobian transports the target formal tangent to the conjugate source tangent. -/
public theorem reversed_tangent (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    velocity (Quadrant.reflected quarter) (Circle.reverseQuarter time) *
        Reversal.parameterDerivative.eval ⟨time, 0⟩ = (velocity quarter time).conj := by
  rewrite [generator, Reversal.tangent time lower, reflected_point quarter time lower]
  have regroup (position : Canonical) (rate factor : Rational) :
      ((⟨0, rate⟩ : Canonical) * position.conj) * ⟨factor, 0⟩ =
        (⟨0, rate * factor⟩ : Canonical) * position.conj := by
    apply Canonical.ext <;> dsimp only [Canonical.conj]
    all_goals simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]; ring1
  rewrite [regroup, Reversal.generator time lower]
  have negative : (-2 : Rational) / (1 + time ^ 2) = -(2 / (1 + time ^ 2)) := by
    rewrite [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  rewrite [negative, generator]
  apply Canonical.ext <;> dsimp only [Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]; ring1

/-- The same original source point and formal tangent have zero radial pairing. -/
private theorem orthogonal (quarter : Quadrant) (time : Rational) :
    (point quarter time).re * (velocity quarter time).re +
      (point quarter time).im * (velocity quarter time).im = 0 := by
  have fromEquation (curve : RationalCurve) (same : curve = Circle.circle (Sector.base quarter))
      (original : Differential curve) :
      (curve.point time).re * (original.tangent time).re +
        (curve.point time).im * (original.tangent time).im = 0 := by
    cases same
    exact Circle.tangent_orthogonal _ original time
  exact fromEquation _ (boundaries.arc_curve quarter) (preparations.get quarter).differential

/-- The same retained original overlap Jacobian transports the actual tangent to the conjugate source tangent. -/
public theorem jacobian_tangent (quarter : Quadrant) (time : Rational) :
    transform (QuotientTrace.data quarter time).jacobian
      (⟨(velocity quarter time).re, (velocity quarter time).im⟩ : Point Rational) =
      ⟨(velocity quarter time).re, -(velocity quarter time).im⟩ := by
  have actual := Transition.jacobian_cached (QuotientTrace.data quarter time) (boundaries.arc_overlap quarter time)
  have unit := boundaries.arc_radius quarter time
  rewrite [radiusSquared_eval] at unit
  rewrite [unit] at actual
  dsimp only at actual
  have quotients (value : Rational) : value / (1 * 1) = value := by
    change value / 1 = value
    rewrite [Fraction.Field.div_eq_mul_inv_direct, (by decide : (1 : Rational)⁻¹ = 1)]
    exact Fraction.Field.mul_one_direct value
  rewrite [quotients, quotients, quotients] at actual
  rewrite [actual]
  change (point quarter time).re * (point quarter time).re +
    (point quarter time).im * (point quarter time).im = 1 at unit
  have radial := orthogonal quarter time
  apply Point.ext
  · change ((point quarter time).im * (point quarter time).im -
        (point quarter time).re * (point quarter time).re) * (velocity quarter time).re +
        (-2 * (point quarter time).re * (point quarter time).im) * (velocity quarter time).im = _
    calc
      _ = ((point quarter time).re * (point quarter time).re +
          (point quarter time).im * (point quarter time).im) * (velocity quarter time).re -
        2 * (point quarter time).re * ((point quarter time).re * (velocity quarter time).re +
          (point quarter time).im * (velocity quarter time).im) := by ring1
      _ = _ := by rewrite [unit, radial]; ring1
  · change (2 * (point quarter time).re * (point quarter time).im) * (velocity quarter time).re +
      ((point quarter time).im * (point quarter time).im -
        (point quarter time).re * (point quarter time).re) * (velocity quarter time).im = _
    calc
      _ = -((point quarter time).re * (point quarter time).re +
          (point quarter time).im * (point quarter time).im) * (velocity quarter time).im +
        2 * (point quarter time).im * ((point quarter time).re * (velocity quarter time).re +
          (point quarter time).im * (velocity quarter time).im) := by ring1
      _ = _ := by rewrite [unit, radial]; ring1

/-- The original moving chart Jacobian and signed nonlinear reversal give the same whole-interval formal tangent. -/
public theorem tangent_map (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    transform (QuotientTrace.data quarter time).jacobian
      (⟨(velocity quarter time).re, (velocity quarter time).im⟩ : Point Rational) =
      let target := velocity (Quadrant.reflected quarter) (Circle.reverseQuarter time) *
        Reversal.parameterDerivative.eval ⟨time, 0⟩
      (⟨target.re, target.im⟩ : Point Rational) := by
  have actual := boundaries.arc_transition_tangent preparations quarter time (QuotientTrace.data quarter time) lower
  rewrite [← Reversal.tangent time lower] at actual
  exact actual

/-- The original equatorial quarter owns its actual checked internal-edge occurrence. -/
@[expose] public def equatorialCell (quarter : Quadrant) : Fin Octahedron.owner.internalEdges.length :=
  Cells.edgeIndex ⟨1 + 2 * quarter.val, by have bound := quarter.isLt; omega0⟩

/-- The actual original edge slot reads its retained primary face and original middle boundary occurrence. -/
public theorem source_corner : ∀ quarter : Quadrant,
    Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false =
      ⟨Cells.primaryFace quarter, 1⟩ := by decide

/-- The paired original slot reads its true reflected opposite face with the same bounded middle occurrence. -/
public theorem target_corner : ∀ quarter : Quadrant,
    Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false =
      ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩ := by decide

/-- Construct the genuinely missing original seam and inverse banks once on the same retained reference realization. -/
@[expose] public def bank := Seam.Bank.ofCommon Reference.common

/-- The same reference face's outgoing equatorial vector is its retained new chord's genuine formal velocity. -/
public theorem chord_vector (face : Fin 8) (time : Rational) :
    (Reference.realization.face face).triangle.edgeVectorAt 1 =
      (⟨((Curved.chordDifferentials.get (Cells.quadrant face)).tangent time).re,
        ((Curved.chordDifferentials.get (Cells.quadrant face)).tangent time).im⟩ : Point Rational) := by
  rewrite [(Reference.realization.face face).edgeVector_readback, Curved.chord_velocity,
    Curved.input_points, Reference.point_original, Reference.point_original]
  rfl

/-- The same constant reference seam maps the primary chord velocity to the opposite reflected target velocity. -/
private theorem bank_chord (quarter : Quadrant) (time : Rational) :
    transform (bank.map (equatorialCell quarter) false).matrix
      (⟨((Curved.chordDifferentials.get quarter).tangent time).re,
        ((Curved.chordDifferentials.get quarter).tangent time).im⟩ : Point Rational) =
      opposite (⟨((Curved.chordDifferentials.get (Quadrant.reflected quarter)).tangent time).re,
        ((Curved.chordDifferentials.get (Quadrant.reflected quarter)).tangent time).im⟩ : Point Rational) := by
  have actual := bank.edge_readback (equatorialCell quarter) false
  rewrite [source_corner, target_corner, chord_vector, chord_vector,
    Cells.quadrant_primary, Cells.quadrant_opposite] at actual
  exact actual

end Purelib.Examples.Geometry.Sphere.Reference.Seams

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical

/-- Read the actual coordinates of a supplied original point in the original Gaussian carrier. -/
public abbrev coordinate (value : Point Rational) : Canonical := ⟨value.x, value.y⟩

/-- The actual original overlap Jacobian acts by its same retained first complex column on every supplied vector. -/
public theorem matrix_action (quarter : Quadrant) (time : Rational) (vector : Canonical) :
    coordinate (transform (QuotientTrace.data quarter time).jacobian
      (⟨vector.re, vector.im⟩ : Point Rational)) =
      (⟨(QuotientTrace.data quarter time).jacobian.a,
        (QuotientTrace.data quarter time).jacobian.c⟩ : Canonical) * vector := by
  have actual := Transition.jacobian_cached (QuotientTrace.data quarter time) (boundaries.arc_overlap quarter time)
  rewrite [actual]
  apply Canonical.ext <;> dsimp only [coordinate, transform]
  all_goals
    simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im, Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- The actual old frame-coordinate bank reads the same retained numeric chart Jacobian column on the whole equator. -/
private theorem frame_column (quarter : Quadrant) (time : Rational) :
    coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) =
      (⟨(QuotientTrace.data quarter time).jacobian.a,
        (QuotientTrace.data quarter time).jacobian.c⟩ : Canonical) := by
  have original := Transition.frame_coordinates_unit (QuotientTrace.data quarter time)
    (QuotientTrace.frames quarter time) change (boundaries.arc_radius quarter time)
  have actual := Transition.jacobian_cached (QuotientTrace.data quarter time) (boundaries.arc_overlap quarter time)
  have unit := boundaries.arc_radius quarter time
  rewrite [radiusSquared_eval] at unit
  rewrite [unit] at actual
  dsimp only at actual
  have quotient (value : Rational) : value / (1 * 1) = value := by
    change value / 1 = value
    rewrite [Fraction.Field.div_eq_mul_inv_direct, (by decide : (1 : Rational)⁻¹ = 1)]
    exact Fraction.Field.mul_one_direct value
  rewrite [quotient, quotient, quotient] at actual
  rewrite [original, actual]
  rfl

/-- The SAME old physical frame coordinates act on every actual vector through the original retained chart Jacobian. -/
private theorem frame_action (quarter : Quadrant) (time : Rational) (vector : Canonical) :
    coordinate (transform (QuotientTrace.data quarter time).jacobian
      (⟨vector.re, vector.im⟩ : Point Rational)) =
      coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) * vector := by
  rewrite [matrix_action, frame_column]
  rfl

/-- The true moving chart tangent and the same constant reference seam retain their full target-phase correction. -/
private theorem moving_cleared (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    coordinate (transform (QuotientTrace.data quarter time).jacobian
        (⟨(Seams.velocity quarter time).re, (Seams.velocity quarter time).im⟩ : Point Rational)) *
      (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical) =
      (coordinate (transform (Seams.bank.map (Seams.equatorialCell quarter) false).matrix
          (⟨((Curved.chordDifferentials.get quarter).tangent time).re,
            ((Curved.chordDifferentials.get quarter).tangent time).im⟩ : Point Rational)) *
        Curved.phase (Circle.reverseQuarter time)) * (-Reversal.parameterDerivative.eval ⟨time, 0⟩) := by
  rewrite [Seams.tangent_map quarter time lower, Seams.bank_chord quarter time]
  change (Seams.velocity (Quadrant.reflected quarter) (Circle.reverseQuarter time) *
      Reversal.parameterDerivative.eval ⟨time, 0⟩) * _ =
    ((-((Curved.chordDifferentials.get (Quadrant.reflected quarter)).tangent time)) *
      Curved.phase (Circle.reverseQuarter time)) * (-Reversal.parameterDerivative.eval ⟨time, 0⟩)
  calc
    _ = (Seams.velocity (Quadrant.reflected quarter) (Circle.reverseQuarter time) *
        (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical)) *
      Reversal.parameterDerivative.eval ⟨time, 0⟩ := by ring1
    _ = (((Curved.chordDifferentials.get (Quadrant.reflected quarter)).tangent (Circle.reverseQuarter time)) *
        Curved.phase (Circle.reverseQuarter time)) * Reversal.parameterDerivative.eval ⟨time, 0⟩ :=
      congrArg (fun value : Canonical => value * Reversal.parameterDerivative.eval ⟨time, 0⟩)
        (Curved.tangent_product (Quadrant.reflected quarter) (Circle.reverseQuarter time))
    _ = _ := by
      rewrite [Curved.chord_velocity, Curved.chord_velocity]
      ring1

/-- The original smooth frame and finite reference seam have their actual two-sided nonconstant phase cocycle.

Both source and target corrections and both positive denominator squares
remain explicit. The negative nonlinear parameter Jacobian is retained,
with the reference seam's genuine reversal sign derived from its cached
original edge action. No winding or source-balance equation is an input.
-/
private theorem cocycle (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    ((coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) *
          (Curved.chordDifferentials.get quarter).tangent time) * Curved.phase time) *
        (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical) =
      ((coordinate (transform (Seams.bank.map (Seams.equatorialCell quarter) false).matrix
            (⟨((Curved.chordDifferentials.get quarter).tangent time).re,
              ((Curved.chordDifferentials.get quarter).tangent time).im⟩ : Point Rational)) *
          Curved.phase (Circle.reverseQuarter time)) * (-Reversal.parameterDerivative.eval ⟨time, 0⟩)) *
        (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) := by
  have original := moving_cleared quarter time lower
  rewrite [frame_action] at original
  calc
    _ = (coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) *
          ((Curved.chordDifferentials.get quarter).tangent time * Curved.phase time)) *
        (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical) := by ring1
    _ = (coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) *
          (Seams.velocity quarter time * (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical))) *
        (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical) :=
      congrArg (fun value : Canonical =>
        (coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) * value) *
          (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical))
        (Curved.tangent_product quarter time).symm
    _ = ((coordinate (change.coordinates.eval (boundaries.point quarter 1 time)) * Seams.velocity quarter time) *
        (⟨((Circle.reverseQuarter time) ^ 2 + 1) * ((Circle.reverseQuarter time) ^ 2 + 1), 0⟩ : Canonical)) *
      (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical) := by ring1
    _ = _ := congrArg (fun value : Canonical => value *
      (⟨(time ^ 2 + 1) * (time ^ 2 + 1), 0⟩ : Canonical)) original

/-- Both genuine nonconstant phase corrections stay in their true positive half-plane under the original reversal. -/
private theorem phase_signs (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < (Curved.phase time).re ∧ 0 < (Curved.phase (Circle.reverseQuarter time)).re ∧
      (Reversal.parameterDerivative.eval ⟨time, 0⟩).re < 0 := by
  have bounds := Circle.reverseQuarter_bounds time lower upper
  exact ⟨Curved.phase_positive time lower upper,
    Curved.phase_positive (Circle.reverseQuarter time) bounds.1 bounds.2, Reversal.tangent_negative time lower⟩

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Source

open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Program
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- The fixed original scalar converts the same circle numerator into the actual tangent correction phase. -/
private def factor : Canonical := ⟨1, -1⟩

/-- The actual polynomial phase curve scales the SAME old primary circle numerator and retains denominator one. -/
private def curve : RationalCurve :=
  ⟨DensePolynomial.scale factor (boundaries.curve 0 1).numerator, DensePolynomial.constant 1⟩

/-- Only the genuinely missing phase numerator and constant-denominator derivatives are materialized once. -/
private def differential := RationalCurve.Differential.ofCurve curve

/-- The phase preparation adopts that exact derivative pair and constructs its missing polynomial path once. -/
private def prepared := RationalCurve.Turning.Prepared.ofDifferential differential 0 1

/-- The new phase denominator is the constant unit on every original parameter. -/
private theorem denominator (time : Rational) : curve.denominatorAt time = 1 :=
  DensePolynomial.eval_constant _ _

/-- The actual phase numerator is the fixed scalar times the SAME original primary numerator reading. -/
private theorem numerator (time : Rational) :
    curve.numeratorAt time = factor * (boundaries.curve 0 1).numeratorAt time :=
  DensePolynomial.eval_scale _ _ _

/-- The retained polynomial phase curve reads exactly the original nonconstant tangent correction. -/
private theorem point (time : Rational) : curve.point time = Curved.phase time := by
  dsimp only [RationalCurve.point]
  rewrite [denominator, numerator]
  change (factor * (Circle.circle 1).numeratorAt time) * (1 : Canonical)⁻¹ = _
  rewrite [Circle.circle_numeratorAt, Basic.one_mul, (by decide : (1 : Canonical)⁻¹ = 1), Basic.mul_one]
  apply Canonical.ext <;> dsimp only [factor, Curved.phase]
  all_goals simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]; ring1

/-- The retained numerator derivative follows from actual coefficient scaling and the original circle jet. -/
private theorem numerator_derivative (time : Rational) :
    differential.numeratorDerivative.eval (Cast.Path.ofCoordinate time) = factor * ⟨-(2 * time), 2⟩ := by
  rewrite [differential.numeratorDerivative_eq]
  change (Derivative.derivative (DensePolynomial.scale factor (Circle.circle 1).numerator)).eval _ = _
  rewrite [Derivative.eval_derivative_scale]
  have original := Circle.numeratorDerivative_readback 1 (canonicalDifferentials 0) time
  rewrite [(canonicalDifferentials 0).numeratorDerivative_eq, Basic.one_mul] at original
  exact congrArg (fun value : Canonical => factor * value) original

/-- The retained constant denominator has zero actual formal derivative. -/
private theorem denominator_derivative (time : Rational) :
    differential.denominatorDerivative.eval (Cast.Path.ofCoordinate time) = 0 := by
  rewrite [differential.denominatorDerivative_eq]
  change (Derivative.derivative (DensePolynomial.constant (1 : Canonical))).eval _ = 0
  rewrite [Derivative.eval_derivative]
  dsimp only [DensePolynomial.constant, Derivative.evalDerivativeCoeffs, List.foldl, Derivative.evalDerivativeStep]
  simp only [-eq_self, -iff_self, Basic.zero_mul, Basic.add_zero]
  rfl

/-- Both genuine phase derivative caches give the full polynomial tangent at every original time. -/
private theorem tangent (time : Rational) : differential.tangent time = ⟨2 - 2 * time, 2 + 2 * time⟩ := by
  dsimp only [RationalCurve.Differential.tangent]
  rewrite [numerator_derivative, denominator_derivative, denominator]
  simp only [-eq_self, -iff_self, Basic.mul_one, Basic.mul_zero, Basic.sub_zero,
    Purelib.Algebra.Field.ExplicitField.div_one]
  apply Canonical.ext <;> dsimp only [factor]
  all_goals simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]; ring1

/-- The actual phase norm is the fixed nonzero norm times the square of the original circle denominator. -/
private theorem norm (time : Rational) :
    (⟨(curve.point time).re, (curve.point time).im⟩ : Pair Rational 1).norm =
      2 * (1 + time ^ 2) * (1 + time ^ 2) := by
  rewrite [point]
  dsimp only [Curved.phase, Pair.norm]
  ring1

/-- The retained phase differential pulls the angular form back to the SAME original circle kernel. -/
private theorem angular (time : Rational) :
    Differential.eta (⟨(curve.point time).re, (curve.point time).im⟩ : Pair Rational 1)
      ⟨(differential.tangent time).re, (differential.tangent time).im⟩ = 2 / (1 + time ^ 2) := by
  have nonzero := Circle.kernel_scalar_denominator_nonzero time
  have normNonzero : (2 : Rational) * (1 + time ^ 2) * (1 + time ^ 2) ≠ 0 :=
    Fraction.Field.mul_ne_zero_direct (Fraction.Field.mul_ne_zero_direct (by decide) nonzero) nonzero
  dsimp only [Differential.eta]
  rewrite [norm, point, tangent]
  apply Fraction.Field.div_eq_div_of_cross_mul normNonzero nonzero
  dsimp only [Curved.phase]
  ring1

/-- The exact phase preparation reads that same admitted angular coefficient without reducing its factory. -/
private theorem coefficient (time : Rational) :
    prepared.turningCoefficient 1 time = Circle.kernel.eval (Cast.Path.ofCoordinate time) := by
  rewrite [prepared.turningCoefficient_unit, Circle.kernel_eval]
  exact congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical)) (angular time)

/-- The retained real-circle word keeps the original twelve programme indices. -/
public theorem length : circlePrograms.length = 12 := by
  change (programs.map (fun program => program.scale (⟨0, -1⟩ : Canonical))).length = 12
  rewrite [List.Map.length_map]
  exact Windows.original_length

/-- Read the SAME saved real-circle programme at its original quarter and nonlinear window. -/
@[expose] public def program (quarter : Quadrant) (slot : Fin 3) : RefinementProgram :=
  Source.Occurrences.programAt circlePrograms length (Windows.index quarter slot)

/-- The retained real-circle occurrence is exactly its old scalar action, without scaling a programme again. -/
private theorem program_original (quarter : Quadrant) (slot : Fin 3) :
    program quarter slot = (Windows.original quarter slot).scale (⟨0, -1⟩ : Canonical) := by
  have bound : (Windows.index quarter slot).val < programs.length := by
    rewrite [Windows.original_length]
    exact (Windows.index quarter slot).isLt
  dsimp only [program, Windows.original, Source.Occurrences.programAt, circlePrograms]
  exact List.Map.getElem_map _ _ _ bound (by rewrite [List.Map.length_map]; exact bound)

/-- The exact original nonlinear window pulls the actual phase coefficient back to its retained relative kernel. -/
private theorem window_coefficient (slot : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨(Windows.windows slot).2 * (Circle.kernel.eval
      (Cast.Path.ofCoordinate (time * (Windows.windows slot).2))).re, 0⟩ : Canonical) =
      prepared.turningCoefficient 1 (Windows.map slot time) * (⟨Windows.tangent slot time, 0⟩ : Canonical) := by
  rewrite [coefficient]
  exact Circle.Parameter.window_kernel (Windows.window_bounds slot).1 (Windows.window_bounds slot).2.1
    (Windows.window_bounds slot).2.2.1 (Windows.window_bounds slot).2.2.2.1 lower upper

/-- All twelve retained programmes admit the actual phase curve through their SAME complete nonlinear source windows. -/
private theorem admitted (quarter : Quadrant) (slot : Fin 3) :
    (program quarter slot).Admits (fun time => prepared.turningCoefficient 1 (Windows.map slot time) *
      (⟨Windows.tangent slot time, 0⟩ : Canonical)) := by
  rewrite [program_original]
  exact ((Windows.original_admitted quarter slot).real_kernel_admits
    (Sector.Boundaries.base_nonzero quarter) (Windows.singleton quarter slot)).congr (window_coefficient slot)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Source

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Reversed

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- The original target phase reads its same retained curve at the actual nonlinear reversed source parameter. -/
private def position (time : Rational) : Canonical := Source.curve.point (Circle.reverseQuarter time)

/-- Both actual formal derivative operands give the full target phase tangent under the true reversal. -/
private def tangent (time : Rational) : Canonical :=
  Source.differential.tangent (Circle.reverseQuarter time) * Reversal.parameterDerivative.eval ⟨time, 0⟩

/-- The target angular coefficient retains its original phase position and both genuine formal tangent banks. -/
private def coefficient (time : Rational) : Canonical :=
  ⟨Differential.eta (⟨(position time).re, (position time).im⟩ : Pair Rational 1)
    ⟨(tangent time).re, (tangent time).im⟩, 0⟩

/-- The true reversed phase has minus the original circle kernel, with its negative nonlinear derivative retained. -/
private theorem coefficient_value (time : Rational) (lower : 0 ≤ time) :
    coefficient time = -(Circle.kernel.eval (Cast.Path.ofCoordinate time)) := by
  have tangentOriginal : (⟨(tangent time).re, (tangent time).im⟩ : Pair Rational 1) =
      Pair.scale (-2 / (1 + time) ^ 2)
        ⟨(Source.differential.tangent (Circle.reverseQuarter time)).re,
          (Source.differential.tangent (Circle.reverseQuarter time)).im⟩ := by
    dsimp only [tangent]
    rewrite [Reversal.tangent time lower]
    apply Pair.ext <;> dsimp only [Pair.scale]
    all_goals simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im]; ring1
  dsimp only [coefficient]
  rewrite [tangentOriginal, Differential.tangent_scale]
  change (⟨(-2 / (1 + time) ^ 2) * Differential.eta
    (⟨(Source.curve.point (Circle.reverseQuarter time)).re,
      (Source.curve.point (Circle.reverseQuarter time)).im⟩ : Pair Rational 1)
    ⟨(Source.differential.tangent (Circle.reverseQuarter time)).re,
      (Source.differential.tangent (Circle.reverseQuarter time)).im⟩, 0⟩ : Canonical) = _
  rewrite [Source.angular, Circle.kernel_eval]
  apply Canonical.ext
  · change (-2 / (1 + time) ^ 2) * (2 / (1 + (Circle.reverseQuarter time) ^ 2)) =
      -(2 / (1 + time ^ 2))
    have original := Reversal.generator time lower
    have sign : (-2 : Rational) / (1 + time ^ 2) = -(2 / (1 + time ^ 2)) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    exact (show _ = (2 / (1 + (Circle.reverseQuarter time) ^ 2)) * (-2 / (1 + time) ^ 2) by ring1).trans
      (original.trans sign)
  · change (0 : Rational) = -0
    decide

/-- The target whole coefficient is the opposite of the SAME retained source phase coefficient. -/
private theorem source_opposite (time : Rational) (lower : 0 ≤ time) :
    coefficient time = -Source.prepared.turningCoefficient 1 time := by
  rewrite [Source.coefficient]
  exact coefficient_value time lower

/-- The original frame trace reads its own true angular coefficient as minus twice the original circle kernel. -/
public theorem frame_coefficient (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Windows.coefficient quarter time =
      (⟨-2 * (2 / (1 + time ^ 2)), 0⟩ : Canonical) := by
  have prepared := (traces.get quarter).output.outputPrepared.turningCoefficient_unit 1 time
  have turning := (traces.get quarter).output.outputPrepared.edge_turning (traces.get quarter).output.edgePartials
    (traces.get quarter).output.edgePartials_eq time (Sources.defined quarter time)
    (Windows.position_nonzero quarter time lower upper)
  have target := (traces.get quarter).turning time (boundaries.defined quarter 1 time)
    (data quarter time) (frames quarter time)
  have source := FramePath.frame_turning edges partials quarter time (data quarter time)
    (frames quarter time) (connections quarter time) change
  change change.alongCurve (preparations.get quarter) time = _ at source
  have kernel := (target.symm.trans source).trans (FramePath.turning_kernel edges partials quarter time)
  exact prepared.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Canonical))
    (turning.symm.trans kernel))

/-- The two actual phases give the SAME original frame coefficient as their genuine target-minus-source residual.

The original frame trace, source phase and reversed target phase retain
three distinct owners. Their true formal derivative and actual nonlinear
parameter factors establish this equality throughout the retained interval;
no integer, source balance or output equivalence is assumed.
-/
private theorem frame_difference (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    Windows.coefficient quarter time = coefficient time - Source.prepared.turningCoefficient 1 time := by
  rewrite [frame_coefficient quarter time lower upper, coefficient_value time lower,
    Source.coefficient, Circle.kernel_eval]
  dsimp only [RationalEmbedding.PolynomialEmbedding.coordinate]
  apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im, Basic.neg_re, Basic.neg_im]
  all_goals ring1

/-- Every original frame programme admits the actual two-phase residual on its SAME nonlinear source window. -/
private theorem frame_admitted (quarter : Quadrant) (slot : Fin 3) :
    (Windows.target quarter slot).Admits (fun time =>
      (coefficient (Windows.map slot time) - Source.prepared.turningCoefficient 1 (Windows.map slot time)) *
        (⟨Windows.tangent slot time, 0⟩ : Canonical)) := by
  apply (Windows.admitted quarter slot).congr
  intro time lower upper
  rewrite [frame_difference quarter (Windows.map slot time)
    (Windows.inside slot time lower upper).1 (Windows.inside slot time lower upper).2]
  rfl

/-- The true source and reversed-target phase curves retain both actual endpoint pairs in opposite order. -/
private theorem endpoints :
    Source.curve.point 0 = ⟨1, -1⟩ ∧ Source.curve.point 1 = ⟨2, 2⟩ ∧
      position 0 = ⟨2, 2⟩ ∧ position 1 = ⟨1, -1⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rewrite [Source.point]
    decide
  · rewrite [Source.point]
    decide
  · change Source.curve.point (Circle.reverseQuarter 0) = _
    rewrite [Source.point]
    decide
  · change Source.curve.point (Circle.reverseQuarter 1) = _
    rewrite [Source.point]
    decide

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Reversed

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Canonical

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Circle.Parameter
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Read the SAME completed original canonical source bank, including all original curves, programmes and tables. -/
private abbrev original := Realized.Canonical.canonical

/-- The missing phase chord scales the SAME original first canonical side by the original fixed phase factor. -/
private def chord := (original.curves 0).scale Source.factor

/-- The phase chord differentiates its missing scaled numerator once and retains the original denominator jet. -/
private def differential :=
  (original.preparations.get 0).differential.scale Source.factor chord rfl

/-- The retained phase chord is the actual fixed-scale view of the SAME first canonical side. -/
private theorem point (time : Rational) : chord.point time = ⟨1, 2 * time - 1⟩ := by
  change ((original.curves 0).scale Source.factor).point time = _
  rewrite [RationalCurve.scale_point, original.curves_eq]
  change Source.factor * (Line.segment 1 ⟨0, 1⟩).point time = _
  rewrite [Line.segment_point]
  apply Canonical.ext <;> dsimp only [Source.factor]
  all_goals
    simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im, Basic.one_re, Basic.one_im]
    ring1

/-- Both original and new supplied derivative banks give the true fixed chord tangent. -/
private theorem tangent (time : Rational) : differential.tangent time = ⟨0, 2⟩ := by
  have old := Line.segment_tangent 1 (⟨0, 1⟩ : Canonical)
    ((original.preparations.get 0).differential.cast (original.curves_eq 0)) time
  rewrite (config := {transparency := .default}) [Differential.cast_tangent] at old
  have actual := (original.preparations.get 0).differential.tangent_scale Source.factor differential time
  rewrite [old] at actual
  exact actual.trans (by decide)

/-- The actual phase curve has the full nonlinear positive-scaled point map to the SAME original canonical side. -/
private theorem position_map (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Source.curve.point time = (⟨Diamond.denominator time, 0⟩ : Canonical) *
      chord.point (Diamond.value time) := by
  have positive := (by decide : (0 : Rational) < 1).trans_le
    (Diamond.denominator_bounds lower upper).1
  have actual := Fraction.Field.div_mul_cancel_of_ne (2 * time)
    (Diamond.denominator time) positive.ne'
  change Diamond.value time * Diamond.denominator time = 2 * time at actual
  rewrite [Source.point, point]
  apply Canonical.ext
  · change _ = Diamond.denominator time * 1 - 0 * _
    dsimp only [Curved.phase, Diamond.denominator]
    ring1
  · change _ = Diamond.denominator time * (2 * Diamond.value time - 1) + 0 * 1
    calc
      _ = 2 * (2 * time) - Diamond.denominator time := by
        dsimp only [Curved.phase, Diamond.denominator]
        ring1
      _ = 2 * (Diamond.value time * Diamond.denominator time) -
          Diamond.denominator time := congrArg
        (fun value : Rational => 2 * value - Diamond.denominator time) actual.symm
      _ = _ := by ring1

/-- The original parameter domain retains a genuine unit floor, so neither the scalar nor its square vanishes. -/
private theorem positive (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < Diamond.denominator time :=
  (by decide : (0 : Rational) < 1).trans_le (Diamond.denominator_bounds lower upper).1

/-- The true phase and chord derivatives retain both the nonlinear parameter velocity and radial-scale derivative.

The formal derivative operands belong to their two actual saved curves.
The scale derivative is 2-2t, and the nonlinear map's formal quotient
velocity is the original retained Diamond parameter tangent.
-/
private theorem tangent_map (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Source.differential.tangent time =
      (⟨Diamond.denominator time, 0⟩ : Canonical) *
        (differential.tangent (Diamond.value time) *
          (⟨Diamond.tangent time, 0⟩ : Canonical)) +
      (⟨2 - 2 * time, 0⟩ : Canonical) * chord.point (Diamond.value time) := by
  let scale := Diamond.denominator time
  let mapped := Diamond.value time
  let velocity := Diamond.tangent time
  have nonzero : scale ≠ 0 := (positive time lower upper).ne'
  have valueRead : mapped * scale = 2 * time := Fraction.Field.div_mul_cancel_of_ne _ _ nonzero
  have squareNonzero : scale ^ 2 ≠ 0 := by
    rewrite [pow_two]
    exact Fraction.Field.mul_ne_zero_direct nonzero nonzero
  have velocityRead : velocity * (scale * scale) = 2 * (1 + time ^ 2) := by
    change (2 * (1 + time ^ 2) / scale ^ 2) * (scale * scale) = _
    rewrite [← pow_two]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ squareNonzero
  rewrite [Source.tangent, tangent, point]
  apply Canonical.ext
  · change 2 - 2 * time = scale * (0 * velocity - 2 * 0) - 0 * _ + ((2 - 2 * time) * 1 - 0 * _)
    ring1
  · change 2 + 2 * time = scale * (0 * 0 + 2 * velocity) + 0 * _ +
      ((2 - 2 * time) * (2 * mapped - 1) + 0 * 1)
    apply Fraction.Field.mul_right_cancel_of_ne (Fraction.Field.mul_ne_zero_direct nonzero nonzero)
    calc
      _ = 2 * scale * (velocity * (scale * scale)) +
          (2 - 2 * time) * (2 * scale * (mapped * scale) - scale * scale) := by
        rewrite [velocityRead, valueRead]
        dsimp only [scale, Diamond.denominator]
        ring1
      _ = _ := by ring1

/-- The actual phase source coefficient is the original canonical first-side coefficient under its genuine map.

The same original canonical Source and supplied preparation remain indexed.
Its retained unit coefficient and the true Diamond map derivative read the
same coefficient as the actual phase formal differential.
-/
private theorem coefficient (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Source.prepared.turningCoefficient 1 time =
      (original.preparations.get 0).turningCoefficient 1 (Diamond.value time) *
        (⟨Diamond.tangent time, 0⟩ : Canonical) := by
  have inside := Diamond.inside lower upper
  rewrite [Source.coefficient, original.unit_coefficient 0 _ inside.1 inside.2, Circle.kernel_eval]
  apply Canonical.ext
  · change 2 / (1 + time ^ 2) =
      (1 / ((1 - Diamond.value time) ^ 2 + Diamond.value time ^ 2)) *
        Diamond.tangent time - 0 * 0
    exact (Diamond.kernel time (positive time lower upper).ne').symm.trans (by ring1)
  · change (0 : Rational) = _ * 0 + 0 * _
    ring1

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Canonical

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Readings

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.Canonical
open Circle.Parameter
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Integration.Program
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Geometry.Space.Sphere.Stereographic.Transition

/-- Read the exact original circle programme pointer at its same retained bounded occurrence. -/
public def program (entry : Source.Occurrences.Occurrence) : RefinementProgram :=
  Source.Occurrences.programAt circlePrograms Phase.Source.length entry

/-- Complete only the genuinely missing twelve original real-circle heads, outside every comparison callback. -/
private def heads : VectorData CoherentNamed 12 := vectorOfFn fun entry => (program entry).output

/-- The saved head belongs to its SAME original programme occurrence. -/
private theorem heads_original (entry : Source.Occurrences.Occurrence) : heads entry = (program entry).output :=
  vectorOfFn_apply _ entry

/-- Retain each original three-programme phase row without constructing a programme again. -/
@[expose] public def words : VectorData (List RefinementProgram) 4 := vectorOfFn fun quarter =>
  List.ofFn (Phase.Source.program quarter)

/-- The row word follows the SAME original chronological three-window bank. -/
private theorem words_original (quarter : Quadrant) :
    words quarter = Windows.slots.map (Phase.Source.program quarter) :=
  (vectorOfFn_apply _ quarter).trans OfFn.Basic.map_ofFn.symm

/-- The source row uses the exact saved twelve-entry occurrence decomposition. -/
private theorem words_rows (quarter : Quadrant) :
    words quarter = (Windows.Observations.rows.get quarter).map program := by
  rewrite [Windows.Observations.rows_original, OfFn.Basic.map_ofFn]
  exact vectorOfFn_apply _ quarter

/-- Fold the SAME saved phase programme heads into four genuinely missing row outputs once. -/
public def outputs : VectorData CoherentNamed 4 := vectorOfFn fun quarter =>
  Sum.sumList (List.ofFn fun slot => heads (Windows.index quarter slot))

/-- Each actual saved row output is the whole fold of its SAME original programme word. -/
public theorem outputs_original (quarter : Quadrant) :
    outputs quarter = RefinementProgram.outputSum (words quarter) :=
  (vectorOfFn_apply _ quarter).trans
    ((RefinementProgram.outputSum_ofFn_heads (Phase.Source.program quarter)
      (fun slot => heads (Windows.index quarter slot))
      (fun slot => heads_original (Windows.index quarter slot))).trans
        (congrArg RefinementProgram.outputSum
          (vectorOfFn_apply (fun quarter : Quadrant => List.ofFn (Phase.Source.program quarter)) quarter).symm))

/-- Retain each missing complete programme-row geometry before constructing any controller. -/
private def geometries : VectorData GeometricApproximation 4 := vectorOfFn fun quarter =>
  RefinementProgram.geometricSum (words quarter)

/-- Adopt the original single whole-unit circle-kernel programme, distinct from the logarithm window word. -/
public abbrev kernelProgram := Circle.Source.program

/-- Complete the one missing retained whole-kernel output head once. -/
@[expose] public def kernelHead := kernelProgram.output

/-- Complete the one missing whole-kernel geometric stream once, shared by all four row comparisons. -/
@[expose] public def kernelGeometry := kernelProgram.geometric

/-- The original kernel programme genuinely admits the actual retained phase preparation. -/
private theorem kernel_admitted : kernelProgram.Admits (Phase.Source.prepared.turningCoefficient 1) :=
  Circle.Source.admitted.congr (fun time _ _ => (Phase.Source.coefficient time).symm)

/-- The SAME whole phase and original three-window word determine the actual comparison type. -/
private def Meaning (quarter : Quadrant) : Type :=
  Equivalence.NamedEquivalent kernelHead.name (outputs quarter).name

/-- True source maps, actual admissions and retained complete observations derive each saved row comparison. -/
private def prepare (quarter : Quadrant) : Meaning quarter :=
  RefinementProgram.Admits.chain_reparameterization_output_equivalent_ofObservations
    (source := kernelProgram) (coefficient := Phase.Source.prepared.turningCoefficient 1) kernel_admitted
    (Phase.Source.program quarter) Windows.slots Windows.map Windows.tangent Windows.chain
    (fun _ => 64) (fun _ => 64) (fun _ => 256) (Phase.Source.admitted quarter) Windows.inside
    (fun _ => Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 64) (by decide))
    (fun _ => Fraction.Cast.Order.natCast_le_direct (m := 0) (n := 256) (by decide))
    Windows.tangent_bound Windows.displacement Windows.remainder
    (words quarter) (words_original quarter) (fun slot => heads (Windows.index quarter slot))
    (fun slot => heads_original (Windows.index quarter slot))
    kernelHead (outputs quarter) rfl (outputs_original quarter)
    kernelGeometry (geometries quarter) rfl (vectorOfFn_apply _ quarter)

/-- Retain all four actual nonlinear row controllers before any whole-source comparison reads them. -/
private def meanings : DependentVector Meaning := .ofFn prepare

/-- The SAME old canonical head and whole-kernel head determine each actual geometric parameter comparison. -/
@[expose] public def CanonicalMeaning (quarter : Quadrant) : Type :=
  Equivalence.NamedEquivalent (Realized.Canonical.canonicalHeads quarter).name kernelHead.name

/-- The original Diamond parameter controller consumes the SAME saved canonical source and both supplied heads. -/
private def compareCanonical (quarter : Quadrant) : CanonicalMeaning quarter :=
  Diamond.source_output_equivalent Phase.Canonical.original quarter kernelProgram
    Circle.Source.admitted (Realized.Canonical.canonicalHeads quarter) kernelHead (vectorOfFn_apply _ quarter) rfl

/-- Retain all four canonical parameter controllers outside the final row callbacks. -/
public def canonicalMeanings : DependentVector CanonicalMeaning := .ofFn compareCanonical

/-- The original canonical row and actual old phase word keep both genuine completed parameter comparisons. -/
private def RowMeaning (quarter : Quadrant) : Type :=
  Equivalence.NamedEquivalent (Realized.Canonical.canonicalHeads quarter).name (outputs quarter).name

/-- Compose the genuine canonical and nonlinear-window controllers while retaining all original programme owners. -/
private def rowMeanings : DependentVector RowMeaning := .ofFn fun quarter =>
  (canonicalMeanings.get quarter).trans (meanings.get quarter)

/-- The original twelve-programme word retains its exact chronological bounded-occurrence expansion. -/
private theorem target_word :
    (Windows.Observations.quarters.flatMap Windows.Observations.rows.get).map program = circlePrograms :=
  (congrArg (List.map program) Windows.Observations.rows_flatten).trans
    (Source.Occurrences.programs_readback circlePrograms Phase.Source.length)

/-- The SAME unchanged original circle output is the whole fold of those actual phase-admitted occurrences. -/
private theorem circle_original : circle = RefinementProgram.outputSum
    ((Windows.Observations.quarters.flatMap Windows.Observations.rows.get).map program) :=
  congrArg RefinementProgram.outputSum target_word.symm

/-- The original canonical whole fold preserves its SAME four programmes in their actual retained order. -/
private theorem canonical_original : Realized.Canonical.canonicalFolds.1 = RefinementProgram.outputSum
    (Windows.Observations.quarters.map Phase.Canonical.original.programs) := by
  have word (read : Quadrant → RefinementProgram) :
      [read 0, read 1, read 2, read 3] = Windows.Observations.quarters.map read := rfl
  exact Realized.Canonical.canonicalOutput_original.trans
    (congrArg RefinementProgram.outputSum (word Phase.Canonical.original.programs))

/-- The actual original whole folds adopt all retained source rows and their genuine saved nonlinear controllers. -/
private def compared := RefinementProgram.outputSum_flatMap_compare_ofObservations
  Phase.Canonical.original.programs Windows.Observations.rows.get program
  Realized.Canonical.canonicalHeads heads
  (vectorOfFn_apply _) heads_original outputs
  (fun quarter => (outputs_original quarter).trans
    (congrArg RefinementProgram.outputSum (words_rows quarter)))
  rowMeanings.get Windows.Observations.quarters Realized.Canonical.canonicalFolds.1 circle
  canonical_original circle_original

/-- Both actual whole-fold operands remain the complete original canonical and sphere circle objects. -/
private theorem compared_original :
    compared.first = Realized.Canonical.canonicalFolds.1 ∧ compared.last = circle :=
  RefinementProgram.outputSum_flatMap_compare_ofObservations_original
    Phase.Canonical.original.programs Windows.Observations.rows.get program
    Realized.Canonical.canonicalHeads heads (vectorOfFn_apply _) heads_original outputs
    (fun quarter => (outputs_original quarter).trans
      (congrArg RefinementProgram.outputSum (words_rows quarter)))
    rowMeanings.get Windows.Observations.quarters Realized.Canonical.canonicalFolds.1 circle
    canonical_original circle_original

/-- Actual phase geometry and the twelve genuine programme admissions compare the two independently saved whole folds.

All original canonical and Sphere period owners remain explicit. The
comparison is derived from retained whole-cell source observations and
actual nonlinear maps, with no winding, Euler or source-balance premise.
-/
private def source_meaning : Equivalence.NamedEquivalent Realized.Canonical.canonicalFolds.1.name circle.name :=
  compared.onOutputs Realized.Canonical.canonicalFolds.1 circle compared_original.1 compared_original.2

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Phase.Readings

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Topology.Surface.Triangulation (BoundaryComponents)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Transition
open Purelib.Geometry.Surfaces.Triangulation.Turning
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same retained twelve-seam bank supplies its missing original phase and independently scanned arc caches once. -/
@[expose] public def arcs := Seam.Bank.Arcs.ofBank Seams.bank

/-- Construct each genuinely missing original six-vertex star/link cache once from the SAME mesh and seam bank. -/
@[expose] public def cached := Seam.Filling.prepareLinks Seams.bank arcs

/-- The actual octahedron has six closed original links, before any source or Euler reading. -/
public theorem closed (vertex : Fin 6) : (Octahedron.orders vertex).closed = true :=
  (by decide : ∀ vertex : Fin 6, (Octahedron.orders vertex).closed = true) vertex

/-- The same true manifold supplies its original boundary-component decomposition, distinct from the frame word. -/
public def boundary := BoundaryComponents.ofManifold Octahedron.surface

/-- The same six actual checked links have the independently enumerated geometric Euler turn. -/
private theorem geometric_euler : Seam.Filling.linksTurn cached boundary =
    Lifted.multiple (Lifted.fullTurn common.positive) Octahedron.owner.eulerCharacteristic :=
  Seam.Filling.linksTurn_euler cached boundary enumeration

/-- The actual saved quotient scanner at quarter one has the included unit initial ray. -/
public theorem anchor_phase : (quotientComparisons.get 1).traversal.initial.direction = Direction.one :=
  (FramePath.quotient_initial_direction (preparations.get 1) (traces.get 1)
    (quotientComparisons.get 1)).trans (by decide)

/-- Adopt the SAME complete old endpoint observation by its genuine scanner-derived phase equality. -/
@[expose] public def anchor := (Realized.Canonical.initials.get 1).cast anchor_phase

/-- Endpoint transport preserves the actual full old output/geometric fold tuple. -/
public theorem anchor_fold : anchor.fold = (Realized.Canonical.initials.get 1).fold :=
  Diamond.Source.Endpoint.Observation.cast_fold anchor_phase (Realized.Canonical.initials.get 1)

/-- Complete the missing Euler reference source tree/observation on its SAME actual path and supplied old anchor. -/
public def eulerObserved := actual.observeOfAnchor enumeration Realized.Canonical.canonical
  Realized.Canonical.canonicalFolds Realized.Canonical.canonicalOutput_original rfl
  Realized.Canonical.canonicalHeads (vectorOfFn_apply _) anchor

/-- The true original Euler source retains the exact SAME supplied complete anchor. -/
private theorem euler_anchor : eulerObserved.anchor = anchor :=
  actual.observeOfAnchor_anchor enumeration Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    Realized.Canonical.canonicalOutput_original rfl Realized.Canonical.canonicalHeads (vectorOfFn_apply _) anchor

/-- Materialize the missing source observations on the same six already completed original link caches once. -/
@[expose] public def observed := Seam.Filling.linkSourceObservations cached arcs Realized.Canonical.canonical
  Realized.Canonical.canonicalFolds Realized.Canonical.canonicalOutput_original rfl
  Realized.Canonical.canonicalHeads (vectorOfFn_apply _)

/-- A real interior source keeps the SAME original closed link, canonical scan and filled path owners. -/
public abbrev Interior (vertex : Fin 6) :=
  Seam.Filling.ClosedLinkCache.SourceObservation ((cached.get vertex).interior (closed vertex))
    arcs Realized.Canonical.canonical Realized.Canonical.canonicalFolds

/-- Project the completed interior observation without producing another source, scan or anchor. -/
@[expose] public def interior (vertex : Fin 6) : Interior vertex :=
  Seam.Filling.LinkCache.interiorSourceObservation (cached.get vertex) (closed vertex) (observed.get vertex)

/-- Both genuine independently scanned coordinate words retain their actual canonical-minus-filled correction. -/
private def interior_reading (vertex : Fin 6) : NamedEquivalent (interior vertex).2.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact ((interior vertex).1.val.2.2 : Canonical))
      Realized.Canonical.canonicalFolds.1).name :=
  Seam.Filling.ClosedLinkCache.reading ((cached.get vertex).interior (closed vertex)) (interior vertex)

/-- The actual closed mesh boundary has no original component entries; its nonempty frame source stays separate. -/
public theorem boundary_count : boundary.decomposition.components.length = 0 := by decide

/-- Retain only the genuinely empty mesh-component bank, with no claim identifying it with the twelve frame sources. -/
public def components : Seam.Filling.BoundaryCache.Components common.positive
    (Seam.Filling.BoundaryCache.boundaryRay common) boundary :=
  DependentVector.ofFn (fun index => Fin.elim0 (Fin.cast boundary_count index))

/-- The true empty mesh component family has no source or endpoint factory call. -/
public def componentObserved : Seam.Filling.BoundaryCache.ComponentSources common.positive
    components Realized.Canonical.canonical Realized.Canonical.canonicalFolds :=
  DependentVector.ofFn (fun index => Fin.elim0 (Fin.cast boundary_count index))

/-- The original source balance retains all six actual corrections and the SAME independently produced Euler source. -/
@[expose] public def balance :=
  Seam.Filling.sourceBalance cached observed components componentObserved actual enumeration eulerObserved

/-- The actual source residual retains its complete computed signed coefficient and original period owner. -/
public def reading : NamedEquivalent balance.output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Seam.Filling.physicalSourceResidual cached observed components componentObserved : Canonical))
      Realized.Canonical.canonicalFolds.1).name := balance.reading

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Frame

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Surfaces.Triangulation.Turning.Seam
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Examples.Geometry.Sphere.QuotientTrace
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Project the complete original Euler source output without producing another source or fold. -/
public def eulerOutput : CoherentNamed := Links.eulerObserved.output

/-- Read the SAME retained canonical whole period without replacing its original owner. -/
@[expose] public def period : CoherentNamed := Realized.Canonical.canonicalFolds.1

/-- The true independent Euler source reads its actual octahedron characteristic in the SAME retained period. -/
public def euler_reading : NamedEquivalent eulerOutput.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact (2 : Canonical)) period).name :=
  Links.eulerObserved.reading

/-- Retain the exact original Euler coefficient head before the product transports. -/
private def factor := CoherentNamed.Coherence.exact (2 : Canonical)

/-- Retain the operational negative of that SAME coefficient head. -/
private def negativeFactor := CoherentNamed.neg factor

/-- Retain the exact opposite scalar head for the actual signed Euler reading. -/
private def oppositeFactor := CoherentNamed.Coherence.exact (-2 : Canonical)

/-- The exact scalar negative controller reads those two retained coefficient heads. -/
private def factor_reading : NamedEquivalent negativeFactor.name oppositeFactor.name := Neg.exactNeg 2

/-- Read the positive Euler product on the SAME saved whole period. -/
private def product := CoherentNamed.mul factor period

/-- Retain the product with the original operational negative coefficient. -/
private def flippedProduct := CoherentNamed.mul negativeFactor period

/-- Retain the exact signed coefficient product on the same original period. -/
private def oppositeProduct := CoherentNamed.mul oppositeFactor period

/-- The original product congruence consumes the saved exact-negative scalar controller. -/
private def flipped_reading : NamedEquivalent flippedProduct.name oppositeProduct.name :=
  Product.Congruence.coherentMul_respects negativeFactor oppositeFactor period period
    factor_reading (NamedEquivalent.refl _)

/-- The original signed-multiple controller retains the SAME period and exact opposite coefficient head. -/
private def multiple_reading : NamedEquivalent (intMultiple (-2) period).name oppositeProduct.name :=
  intMultiple_mul period (-2)

/-- Negating the genuine Euler source gives minus two of its SAME saved canonical period. -/
private def negative_euler : NamedEquivalent (CoherentNamed.neg eulerOutput).name
    (intMultiple (-2) period).name :=
  (coherentNeg_respects eulerOutput product euler_reading).trans
    ((Mul.coherentNeg_mul factor period).symm.trans (flipped_reading.trans multiple_reading.symm))

/-- The nonempty original twelve-programme frame output reads its SAME independent source in canonical period units. -/
public def frame_period : NamedEquivalent quotientOutput.name (intMultiple (-2) period).name :=
  quotient_period.trans
    (intMultiple_respects circle period Phase.Readings.source_meaning.symm (-2))

/-- The actual nonempty original frame source and independent Euler source agree with their genuine opposite sign.

The original programme admission, twelve-window parameter/source comparisons
and independent geometric corner enumeration supply both readings. Neither
a desired global source relation nor an integer balance is an input.
The two source/scan owners and both retained whole folds remain distinct.
-/
public def frame_euler : NamedEquivalent quotientOutput.name (CoherentNamed.neg eulerOutput).name :=
  frame_period.trans negative_euler.symm

/-- Retain the actual frame and full six-link interior correction in the SAME original three-term source residual.

The first term remains the genuinely empty mesh outer-component fold.
The middle term is the nonempty old frame source, rather than identifying
that source with the empty mesh boundary. The complete canonical-minus-filled
interior source is retained with its original sign and owner.
-/
@[expose] public def output := Sum.sumList
  [Links.balance.folds.1, quotientOutput, CoherentNamed.neg Links.balance.folds.2.1]

/-- The original source balance has its actual frame/interior interpretation, with every correction preserved. -/
public def balance_reading : NamedEquivalent Links.balance.output.name output.name := by
  let tail := Sum.sumList [CoherentNamed.neg Links.balance.folds.2.1]
  have middle := Sum.Congruence.coherentAdd_respects
    (CoherentNamed.neg eulerOutput) quotientOutput tail tail frame_euler.symm (NamedEquivalent.refl _)
  have actual := Sum.Congruence.coherentAdd_respects
    Links.balance.folds.1 Links.balance.folds.1
    (CoherentNamed.add (CoherentNamed.neg eulerOutput) tail) (CoherentNamed.add quotientOutput tail)
    (NamedEquivalent.refl _) middle
  have same := Links.balance.output_eq
  exact Eq.ndrec (motive := fun head : CoherentNamed => NamedEquivalent head.name output.name)
    actual same.symm

/-- The full frame/interior source residual keeps the original independently computed canonical-minus-filled count. -/
private def period_reading : NamedEquivalent output.name
    (CoherentNamed.mul (CoherentNamed.Coherence.exact
      (Filling.physicalSourceResidual
        Links.cached Links.observed Links.components Links.componentObserved : Canonical)) period).name :=
  balance_reading.symm.trans Links.reading

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Frame

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical

/-- The same original quarter retains its two genuinely missing radial formal derivative banks. -/
public abbrev Radials (quarter : Quadrant) :=
  Differential (boundaries.curve quarter 0) × Differential (boundaries.curve quarter 2)

/-- Build each missing radial derivative once while retaining the complete old supplied curved-arc differential bank. -/
@[expose] public def radials : DependentVector Radials := .ofFn fun quarter =>
  ⟨Differential.ofCurve (boundaries.curve quarter 0), Differential.ofCurve (boundaries.curve quarter 2)⟩

/-- Cache the actual outgoing radial, first arc, last arc and returning radial endpoint velocities once. -/
@[expose] public def velocities : VectorData (Canonical × Canonical × Canonical × Canonical) 4 :=
  vectorOfFn fun quarter =>
  ⟨(radials.get quarter).1.tangent 0, (preparations.get quarter).differential.tangent 0,
    (preparations.get quarter).differential.tangent 1, (radials.get quarter).2.tangent 0⟩

/-- Both original radial and curved derivative operands read their true complete endpoint speeds. -/
private theorem velocities_value (quarter : Quadrant) : velocities quarter =
    ⟨Sector.base quarter, Sector.base quarter * (⟨0, 2⟩ : Canonical),
      Sector.base quarter * (⟨-1, 0⟩ : Canonical), -Sector.base (Quadrant.next quarter)⟩ := by
  rewrite [velocities, vectorOfFn_apply, boundaries.radial_out_tangent,
    boundaries.arc_tangent_initial, boundaries.arc_tangent_terminal, boundaries.radial_in_tangent]
  rfl

/-- The actual interior corner begins at its same saved outgoing formal tangent. -/
@[expose] public def lefts : VectorData (VectorData Canonical 3) 4 := vectorOfFn fun quarter =>
  let row := velocities quarter
  vectorOfFn fun side => if side.val = 0 then row.1 else if side.val = 1 then row.2.1 else row.2.2.2

/-- The actual interior corner ends at the negative of its same saved incoming formal tangent. -/
@[expose] public def rights : VectorData (VectorData Canonical 3) 4 := vectorOfFn fun quarter =>
  let row := velocities quarter
  vectorOfFn fun side => if side.val = 0 then -row.2.2.2 else if side.val = 1 then -row.1 else -row.2.2.1

/-- The original nonidentity interior pair remains distinct from the exterior boundary-turn convention. -/
public theorem actual_pair (quarter : Quadrant) (side : Fin 3) :
    (lefts quarter) side = Sector.base quarter *
        (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩) ∧
      (rights quarter) side = Sector.base quarter *
        (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩) := by
  have choices : ∀ value : Fin 3, value = 0 ∨ value = 1 ∨ value = 2 := by decide
  rcases choices side with rfl | rfl | rfl
  all_goals
    rewrite [lefts, rights, vectorOfFn_apply, vectorOfFn_apply, velocities_value]
    have choices : ∀ selected : Quadrant, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
    rcases choices quarter with rfl | rfl | rfl | rfl
    all_goals decide

/-- Read the actual old reference face's outgoing vector at the same original corner occurrence. -/
@[expose] public def referenceLeft (corner : Corner Octahedron.owner) : Canonical :=
  let actual := (Reference.realization.face corner.face).triangle.edgeVectorAt corner.position
  ⟨actual.x, actual.y⟩

/-- Read the actual old reference face's right vector, retaining its original positive interior convention. -/
@[expose] public def referenceRight (corner : Corner Octahedron.owner) : Canonical :=
  let actual := (Reference.realization.face corner.face).triangle.rightVectorAt corner.position
  ⟨actual.x, actual.y⟩

/-- Both actual reference vectors retain their original same-face coefficient and cyclic-corner indices. -/
public theorem reference_pair : ∀ corner : Corner Octahedron.owner,
    referenceLeft corner = Sector.base (Cells.quadrant corner.face) *
      (if corner.position.val = 0 then (⟨1, 0⟩ : Canonical)
        else if corner.position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩) ∧
    referenceRight corner = Sector.base (Cells.quadrant corner.face) *
      (if corner.position.val = 0 then (⟨0, 1⟩ : Canonical)
        else if corner.position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩) := by
  intro corner
  cases corner with
  | mk face position =>
      revert face position
      decide

/-- Retain the genuine initial conjugate or terminal positive-cleared phase at the same original interior corner. -/
@[expose] public def phaseFactor (side : Fin 3) : Canonical :=
  if side.val = 0 then 1 else if side.val = 1 then Basic.conj (Curved.phase 0)
  else Curved.phase 1 * (⟨1 / 4, 0⟩ : Canonical)

/-- The full actual interior pair has the derived endpoint phase against its same original reference corner.

The initial arc speed two and terminal speed one remain genuine formal
readbacks. The terminal factor one quarter is the original denominator
clearing, and neither vector is replaced by a normalized endpoint ray.
-/
public theorem pair_phase (corner : Corner Octahedron.owner) :
    Basic.conj ((lefts (Cells.quadrant corner.face)) corner.position) *
        ((rights (Cells.quadrant corner.face)) corner.position) =
      (Basic.conj (referenceLeft corner) * referenceRight corner) * phaseFactor corner.position := by
  have actual := actual_pair (Cells.quadrant corner.face) corner.position
  have original := reference_pair corner
  rewrite [actual.1, actual.2, original.1, original.2]
  have computation : ∀ (quarter : Quadrant) (side : Fin 3),
      Basic.conj (Sector.base quarter *
        (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)) *
          (Sector.base quarter *
            (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)) =
        (Basic.conj (Sector.base quarter *
          (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩)) *
            (Sector.base quarter *
              (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩))) *
          phaseFactor side := by decide
  exact computation (Cells.quadrant corner.face) corner.position

/-- Both nonradial interior phase factors have strictly positive real and imaginary parts before normalization. -/
private theorem phase_signs :
    0 < (phaseFactor 1).re ∧ 0 < (phaseFactor 1).im ∧
      0 < (phaseFactor 2).re ∧ 0 < (phaseFactor 2).im := by decide

/-- The same two original endpoint factors multiply to the genuine terminal-over-initial moving-phase pair. -/
private theorem phase_product : phaseFactor 1 * phaseFactor 2 =
    Basic.conj (Curved.phase 0) * Curved.phase 1 * (⟨1 / 4, 0⟩ : Canonical) := by decide

/-- Build each genuinely missing actual curved interior-corner ray segment once from its saved formal endpoint pair. -/
@[expose] public def curves := vectorOfFn fun quarter : Quadrant => vectorOfFn fun side : Fin 3 =>
  Line.segment ((lefts quarter) side) ((rights quarter) side)

/-- The same retained actual corner curve reads its complete original formal endpoint interpolation at every
parameter. -/
public theorem point (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    ((curves quarter) side).point time =
      (1 - (⟨time, 0⟩ : Canonical)) * ((lefts quarter) side) +
        (⟨time, 0⟩ : Canonical) * ((rights quarter) side) := by
  rewrite [curves, vectorOfFn_apply, vectorOfFn_apply, Line.segment_point]
  apply Basic.ext <;>
    simp only [-eq_self, -iff_self, Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
      Basic.mul_re, Basic.mul_im, Basic.one_re, Basic.one_im] <;> ring1

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical

/-- Retain each missing true corner curve's formal derivative at its actual original quarter and corner index. -/
private abbrev Differentials (quarter : Quadrant) :=
  DependentVector (fun side : Fin 3 => Differential ((Corners.curves quarter) side))

/-- Construct the twelve genuinely missing corner derivative banks once from those SAME saved curves. -/
private def differentials : DependentVector Differentials := .ofFn fun quarter =>
  .ofFn fun side => Differential.ofCurve ((Corners.curves quarter) side)

/-- The original corner preparation keeps its exact saved curve and true oriented unit parameter. -/
public abbrev Preparations (quarter : Quadrant) :=
  DependentVector (fun side : Fin 3 => Prepared ((Corners.curves quarter) side) 0 1)

/-- Complete only the missing cleared edges, adopting the complete true corner differential operands. -/
public def preparations : DependentVector Preparations := .ofFn fun quarter =>
  .ofFn fun side => Prepared.ofDifferential ((differentials.get quarter).get side) 0 1

/-- The actual saved corner curve retains its defining full affine interpolation of the same formal tangent pair. -/
public theorem curve_original (quarter : Quadrant) (side : Fin 3) :
    (Corners.curves quarter) side = Line.segment ((Corners.lefts quarter) side) ((Corners.rights quarter) side) := by
  rewrite [Corners.curves, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Adopt the SAME complete actual preparation by its genuine original curve equation. -/
@[expose] public def view (quarter : Quadrant) (side : Fin 3) :=
  ((preparations.get quarter).get side).cast (curve_original quarter side)

/-- Curve-index transport keeps the SAME actual supplied cleared corner edge. -/
private theorem view_edge (quarter : Quadrant) (side : Fin 3) :
    (view quarter side).edge = ((preparations.get quarter).get side).edge :=
  Prepared.cast_edge _ (curve_original quarter side)

/-- The actual original positive interior pair has strictly positive signed determinant, including its endpoint
speeds. -/
public theorem determinant (quarter : Quadrant) (side : Fin 3) :
    0 < ((Corners.lefts quarter) side).re * ((Corners.rights quarter) side).im -
      ((Corners.lefts quarter) side).im * ((Corners.rights quarter) side).re := by
  have pair := Corners.actual_pair quarter side
  rewrite [pair.1, pair.2]
  have actual : ∀ (quarter : Quadrant) (side : Fin 3),
      0 < (Sector.base quarter *
        (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).re *
          (Sector.base quarter *
            (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).im -
        (Sector.base quarter *
          (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).im *
            (Sector.base quarter *
              (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).re := by decide
  exact actual quarter side

/-- Each new independent original corner comparison remains indexed by its SAME complete cleared-edge preparation. -/
public abbrev Comparisons (quarter : Quadrant) :=
  DependentVector (fun side : Fin 3 => Winding.Comparison (view quarter side).edge 1)

/-- Scan each genuinely missing original affine corner once from its true formal endpoint pair and positive
determinant. -/
@[expose] public def comparisons : DependentVector Comparisons := .ofFn fun quarter => .ofFn fun side =>
  Winding.Comparison.ofAffine (view quarter side).edge (by decide)
    ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    (Line.segment_edge_real _ _ (view quarter side))
    (Line.segment_edge_imaginary _ _ (view quarter side))
    (Line.segment_edge_start _ _ (view quarter side))
    (Line.segment_edge_stop _ _ (view quarter side)) (determinant quarter side).ne'

/-- The same original affine endpoint is read at this actual scanner's retained first parameter. -/
private theorem initial_value (quarter : Quadrant) (side : Fin 3) :
    Path.value (view quarter side).edge 1
        ((comparisons.get quarter).get side).interval.lower =
      (⟨((Corners.lefts quarter) side).re, ((Corners.lefts quarter) side).im⟩ : Pair Rational 1) := by
  have time := ((comparisons.get quarter).get side).start_eq.trans
    (Line.segment_edge_start _ _ (view quarter side))
  apply Pair.ext
  · change (view quarter side).edge.realPart.eval _ = _
    rewrite [time, Line.segment_edge_real]
    ring1
  · change (view quarter side).edge.imagPart.eval _ = _
    rewrite [time, Line.segment_edge_imaginary]
    ring1

/-- The same original affine endpoint is read at this actual scanner's retained final parameter. -/
private theorem terminal_value (quarter : Quadrant) (side : Fin 3) :
    Path.value (view quarter side).edge 1
        ((comparisons.get quarter).get side).interval.upper =
      (⟨((Corners.rights quarter) side).re, ((Corners.rights quarter) side).im⟩ : Pair Rational 1) := by
  have time := ((comparisons.get quarter).get side).stop_eq.trans
    (Line.segment_edge_stop _ _ (view quarter side))
  apply Pair.ext
  · change (view quarter side).edge.realPart.eval _ = _
    rewrite [time, Line.segment_edge_real]
    ring1
  · change (view quarter side).edge.imagPart.eval _ = _
    rewrite [time, Line.segment_edge_imaginary]
    ring1

/-- Retain the actual original interior endpoint product with its genuine positive quadratic parameter. -/
@[expose] public def endpointProduct (quarter : Quadrant) (side : Fin 3) : Pair Rational 1 :=
  (⟨((Corners.lefts quarter) side).re, ((Corners.lefts quarter) side).im⟩ : Pair Rational 1).conjugate *
    ⟨((Corners.rights quarter) side).re, ((Corners.rights quarter) side).im⟩

/-- Both formal tangent speeds survive in the actual original interior endpoint product. -/
public theorem endpointProduct_value (quarter : Quadrant) (side : Fin 3) :
    endpointProduct quarter side = ⟨0, if side.val = 1 then 2 else 1⟩ := by
  have pair := Corners.actual_pair quarter side
  dsimp only [endpointProduct]
  rewrite [pair.1, pair.2]
  have actual : ∀ (quarter : Quadrant) (side : Fin 3),
      (⟨(Sector.base quarter *
        (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).re,
          (Sector.base quarter *
            (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).im⟩ :
        Pair Rational 1).conjugate *
          ⟨(Sector.base quarter *
            (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).re,
              (Sector.base quarter *
                (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).im⟩ =
        ⟨0, if side.val = 1 then 2 else 1⟩ := by decide
  exact actual quarter side

/-- The actual original interior product is nonzero from its retained positive imaginary speed. -/
private theorem endpointProduct_nonzero (quarter : Quadrant) (side : Fin 3) : endpointProduct quarter side ≠ 0 := by
  rewrite [endpointProduct_value]
  exact (by decide : ∀ selected : Fin 3, (⟨0, if selected.val = 1 then 2 else 1⟩ : Pair Rational 1) ≠ 0) side

/-- The same original endpoint product normalizes to the genuine positive transverse ray. -/
private theorem endpointProduct_direction (quarter : Quadrant) (side : Fin 3) :
    Direction.ofPair (endpointProduct quarter side) (endpointProduct_nonzero quarter side) = Direction.imaginary := by
  apply Direction.ext
  change Direction.normalizedPair (endpointProduct quarter side) = _
  rewrite [endpointProduct_value]
  exact (by decide : ∀ selected : Fin 3,
    Direction.normalizedPair (⟨0, if selected.val = 1 then 2 else 1⟩ : Pair Rational 1) =
      (Direction.imaginary : Direction 1).value) side

/-- The comparison's relative direction reads its original nonzero endpoint product. -/
private theorem direction_of_endpoint_product {edge : Purelib.Polynomial.Dense.Rational.Pair.Path.Basic.PolynomialEdge}
    (actual : Winding.Comparison edge 1) (product : Pair Rational 1)
    (read : (Path.value edge 1 actual.interval.lower).conjugate * Path.value edge 1 actual.interval.upper = product)
    (nonzero : product ≠ 0) :
    Direction.multiply (by decide : (0 : Rational) < 1) actual.traversal.initial.direction.conjugate
      actual.traversal.terminal.direction = Direction.ofPair product nonzero := by
  have retained := actual.traversal.initial.relative_direction actual.traversal.terminal (by decide)
    (fun zero => nonzero (read.symm.trans zero))
  exact retained.trans (Direction.ext (congrArg Direction.normalizedPair read))

/-- The actual independent scanner samples retain the same original endpoint product, not a copied comparison. -/
public theorem relative_direction (quarter : Quadrant) (side : Fin 3) :
    Direction.multiply (by decide : (0 : Rational) < 1)
      ((comparisons.get quarter).get side).traversal.initial.direction.conjugate
      ((comparisons.get quarter).get side).traversal.terminal.direction = Direction.imaginary := by
  let actual := (comparisons.get quarter).get side
  have product : (Path.value (view quarter side).edge 1 actual.interval.lower).conjugate *
        Path.value (view quarter side).edge 1 actual.interval.upper = endpointProduct quarter side :=
    congrArg₂ (fun first last : Pair Rational 1 => first.conjugate * last)
      (initial_value quarter side) (terminal_value quarter side)
  exact (direction_of_endpoint_product actual (endpointProduct quarter side) product
    (endpointProduct_nonzero quarter side)).trans (endpointProduct_direction quarter side)

/-- The same actual independent corner scanner has its genuine positive quarter displacement, with all cuts retained. -/
public theorem turn_value (quarter : Quadrant) (side : Fin 3) :
    ((comparisons.get quarter).get side).traversal.turn =
      Lifted.positiveTurn (by decide : (0 : Rational) < 1) (Direction.imaginary : Direction 1) := by
  have retained := Winding.Comparison.turn_of_affine (view quarter side).edge
    ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    (Line.segment_edge_real _ _ (view quarter side))
    (Line.segment_edge_imaginary _ _ (view quarter side))
    (Line.segment_edge_start _ _ (view quarter side))
    (Line.segment_edge_stop _ _ (view quarter side)) ((comparisons.get quarter).get side) (determinant quarter side)
  exact retained.trans (congrArg (Lifted.positiveTurn (by decide : (0 : Rational) < 1))
    (relative_direction quarter side))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Integers

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon.Turning.Realization (Arc)
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam Expression CommonParameter)
open Purelib.Topology.Surface.Triangulation
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same original cell source slot selects its scalar reference phase. -/
private def phase (cell : Fin Octahedron.owner.internalEdges.length) : Direction 1 :=
  if (Seam.sourceCorner (surface := Octahedron.surface) cell false).position.val = 0 then Direction.imaginary
  else if (Seam.sourceCorner (surface := Octahedron.surface) cell false).position.val = 1 then Direction.one.opposite
  else Direction.imaginary.conjugate

/-- Read only the twelve original reference matrix phases, before any arc or source programme. -/
private theorem phase_values : ∀ cell : Fin Octahedron.owner.internalEdges.length,
    (Seams.bank.phase cell false).value = (phase cell).value := by decide

/-- Each retained original forward arc has its same true phase and full signed lift. -/
private theorem forward_turn (cell : Fin Octahedron.owner.internalEdges.length) :
    (arcs.forward.get cell).displacement = Lifted.positiveTurn common.positive (phase cell) := by
  have original : arcs.forward.get cell = Arc.ofDirection common.positive (arcs.phases.get cell) := by
    dsimp only [arcs, Seam.Bank.Arcs.ofBank]
    exact DependentVector.ofFn_get _ _
  exact (congrArg Arc.displacement original).trans ((Arc.ofDirection_displacement _ _).trans
    (congrArg (Lifted.positiveTurn common.positive)
      ((arcs.phases_eq cell).trans (Direction.ext (phase_values cell)))))

/-- Read the same forward or actual inverse arc, retaining the sign and its included-cut carry. -/
private def signedPhase (occurrence : Fin Octahedron.owner.internalEdges.length × Bool) : Lifted 1 :=
  if occurrence.2 then (Lifted.positiveTurn common.positive (phase occurrence.1)).inverse
  else Lifted.positiveTurn common.positive (phase occurrence.1)

/-- The supplied original arc bank agrees with that scalar phase reading at either actual orientation. -/
private theorem signed_turn (occurrence : Fin Octahedron.owner.internalEdges.length × Bool) :
    arcs.displacement occurrence.1 occurrence.2 = signedPhase occurrence := by
  rcases occurrence with ⟨cell, reversed⟩
  cases reversed with
  | false => exact forward_turn cell
  | true => exact congrArg Lifted.inverse (forward_turn cell)

/-- The actual closed-link word keeps its ordered original cell occurrences. -/
private def wordTurn (vertex : Fin 6) : Lifted 1 :=
  (Lifted.sum common.positive signedPhase
    ((Octahedron.surface.links vertex).closedPath (closed vertex)).crossings).inverse

/-- The same independently scanned canonical word reads the original signed occurrence fold, without rescanning. -/
private theorem canonical_turn (vertex : Fin 6) :
    ((Seam.Word.ofPath (common := common)
      ((Octahedron.surface.links vertex).closedPath (closed vertex))).reverse).displacement arcs = wordTurn vertex := by
  rewrite [Seam.Word.displacement_reverse, Seam.Word.displacement_crossings, Seam.Word.ofPath_crossings]
  exact congrArg Lifted.inverse (Lifted.sum_congr common.positive _ _ _ (fun entry _member => signed_turn entry))

/-- The actual six ordered word lifts retain both poles and the unequal equatorial branch readings. -/
private theorem word_windings : ∀ vertex : Fin 6,
    (wordTurn vertex).winding = if vertex.val < 2 then 2 else if vertex.val = 2 then 0 else -2 := by decide

/-- The two actual reference corner sectors retain their original normalized coordinate directions. -/
@[expose] public def cornerPhase (position : Fin 3) : Direction 1 :=
  if position.val = 0 then Direction.imaginary
  else Direction.ofPair (⟨1, 1⟩ : Pair Rational 1) (by decide)

/-- The actual retained face-direction cache and same unit parameter map supply these scalar pair values. -/
private theorem corner_values : ∀ (face : Fin 8) (position : Fin 3),
    (common.maps.get face).apply ((realization.face face).directions position).value =
      (cornerPhase position).value := by decide

/-- The actual original corner lift keeps its genuine same-face direction and zero local winding. -/
public theorem corner_turn (corner : Corner Octahedron.owner) :
    common.corner corner = Lifted.positiveTurn common.positive (cornerPhase corner.position) :=
  common.corner_eq_of_pair corner _ (corner_values corner.face corner.position) rfl

/-- Retain the actual original positive star expression's scalar lifted defect. -/
private def defectTurn (vertex : Fin 6) : Lifted 1 :=
  Lifted.compose (Lifted.fullTurn common.positive)
    (Lifted.sum common.positive
      (fun corner : Corner Octahedron.owner => Lifted.positiveTurn common.positive (cornerPhase corner.position))
      (Octahedron.orders vertex).corners).inverse

/-- The original ordered reference-corner expression reads that same scalar full lifted defect. -/
private theorem defect_turn (vertex : Fin 6) :
    (Expression.interiorDefect (orders := Octahedron.orders)
      (realization := realization.bank) vertex).evaluate common = defectTurn vertex := by
  rewrite [Expression.evaluate_interiorDefect]
  exact congrArg (fun value : Lifted 1 => Lifted.compose (Lifted.fullTurn common.positive) value.inverse)
    (Lifted.sum_congr common.positive _ _ _ (fun corner _member => corner_turn corner))

/-- All six actual positive star defects have the retained zero winding, with different projected directions. -/
private theorem defect_windings : ∀ vertex : Fin 6, (defectTurn vertex).winding = 0 := by decide

/-- A bounded original closed-link projection retains the complete saved cache without a new builder. -/
private abbrev retained (vertex : Fin 6) := (cached.get vertex).interior (closed vertex)

/-- The same retained original filling reads its actual star expression, including every original corner occurrence. -/
private theorem filling_turn (vertex : Fin 6) :
    (retained vertex).star.filling.turn =
      (Expression.interiorDefect (orders := Octahedron.orders)
      (realization := realization.bank) vertex).evaluate common :=
  Seam.Filling.star_turn vertex (retained vertex).closed _ rfl
    (retained vertex).star.transport (retained vertex).star.corners
    (retained vertex).star.backward (retained vertex).star.original_eq (retained vertex).star.period

/-- The actual six source observations retain their computed, unequal canonical-minus-filled integers. -/
private theorem corrections (vertex : Fin 6) :
    (interior vertex).1.val.2.2 = if vertex.val < 2 then 2 else if vertex.val = 2 then 0 else -2 := by
  have actual := (retained vertex).realizer.sourceObservation_correction arcs
    Realized.Canonical.canonical Realized.Canonical.canonicalFolds
    (Seam.Filling.linkVector (realization := realization) vertex) (Seam.Filling.linkVector_nonzero vertex)
    (interior vertex)
  change (interior vertex).1.val.2.2 =
    (((Seam.Word.ofPath (common := common)
      ((Octahedron.surface.links vertex).closedPath (closed vertex))).reverse).displacement arcs).winding -
      (retained vertex).star.filling.turn.winding at actual
  have canonicalWinding := (congrArg (fun value : Lifted 1 => value.winding) (canonical_turn vertex)).trans
    (word_windings vertex)
  have filledWinding := (congrArg (fun value : Lifted 1 => value.winding) (filling_turn vertex)).trans
    ((congrArg (fun value : Lifted 1 => value.winding) (defect_turn vertex)).trans (defect_windings vertex))
  have subtract_zero (value : Int) : value - 0 = value := by
    cases value <;> rfl
  exact (actual.trans (congrArg₂ (fun first last : Int => first - last) canonicalWinding filledWinding)).trans
    (subtract_zero _)

/-- The original checked-link source projection reads the SAME saved six independently computed integers. -/
private theorem source_corrections (vertex : Fin 6) :
    (cached.get vertex).sourceCorrection (observed.get vertex) =
      if vertex.val < 2 then 2 else if vertex.val = 2 then 0 else -2 :=
  ((cached.get vertex).sourceCorrection_interior (closed vertex) (observed.get vertex)).trans (corrections vertex)

/-- The original interior-vertex order retains its nontrivial signed canonical-minus-filled correction fold. -/
public theorem correction_fold :
    (Octahedron.surface.interiorVertices.map (fun vertex =>
      (cached.get vertex).sourceCorrection (observed.get vertex))).foldl Int.add 0 = -2 := by
  have same := Map.map_congr_left (values := Octahedron.surface.interiorVertices)
    (fun vertex _member => source_corrections vertex)
  exact (congrArg (fun values : List Int => values.foldl Int.add 0) same).trans (by decide)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.Links.Integers

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.Geometry.Rational.Polygon
open Purelib.Geometry.Rational.Polygon.Turning (Segment)
open Purelib.Geometry.Projective.Homography
open Purelib.RationalFunctions.Curve.Canonical

/-- Each actual corner index retains the same independent raw scan as its normalization parent. -/
public abbrev Segments (quarter : Quadrant) := DependentVector (fun side : Fin 3 =>
  Segment ((comparisons.get quarter).get side).traversal.initial.direction
    ((comparisons.get quarter).get side).traversal.turn)

/-- Materialize only the missing twelve normalized segments from the original noncollinear raw corner scans. -/
public def segments : DependentVector Segments := .ofFn fun quarter => .ofFn fun side =>
  let actual := (comparisons.get quarter).get side
  Segment.ofNoncollinearComparison actual ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    (Line.segment_edge_real _ _ (view quarter side)) (Line.segment_edge_imaginary _ _ (view quarter side))
    (Line.segment_edge_start _ _ (view quarter side)) (Line.segment_edge_stop _ _ (view quarter side))
    (determinant quarter side).ne'

/-- The normalized row retains its exact original same-scan constructor and actual endpoint operands. -/
private theorem segments_original (quarter : Quadrant) (side : Fin 3) :
    (segments.get quarter).get side = Segment.ofNoncollinearComparison ((comparisons.get quarter).get side)
      ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
      (Line.segment_edge_real _ _ (view quarter side)) (Line.segment_edge_imaginary _ _ (view quarter side))
      (Line.segment_edge_start _ _ (view quarter side)) (Line.segment_edge_stop _ _ (view quarter side))
      (determinant quarter side).ne' := by
  dsimp only [segments]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- The complete normalized-source tuple keeps its same original corner and normalized segment indices. -/
public abbrev SourceRows (quarter : Quadrant) :=
  DependentVector (fun side : Fin 3 => Segment.Sources ((segments.get quarter).get side))

/-- Build each genuinely missing normalized preparation, scan, cut partition and admitted radial bank once. -/
@[expose] public def sourceRows : DependentVector SourceRows := .ofFn fun quarter => .ofFn fun side =>
  Segment.sources ((segments.get quarter).get side)

/-- Normalization preserves the same original raw scanner's complete signed lift. -/
private theorem normalized_turn (quarter : Quadrant) (side : Fin 3) :
    ((segments.get quarter).get side).comparison.traversal.turn =
      ((comparisons.get quarter).get side).traversal.turn := ((segments.get quarter).get side).turn_eq

/-- The newly admitted radial source retains its SAME original raw corner's independently computed cut count. -/
private theorem source_crossings (quarter : Quadrant) (side : Fin 3) :
    ((sourceRows.get quarter).get side).comparison.traversal.crossings =
      ((comparisons.get quarter).get side).traversal.crossings :=
  Segment.Sources.crossings_eq ((comparisons.get quarter).get side)
    ((segments.get quarter).get side) ((sourceRows.get quarter).get side)

/-- Both inverse endpoint weights are read once from the original raw scan's complete positive sample caches. -/
@[expose] public def weights := vectorOfFn fun quarter : Quadrant => vectorOfFn fun side : Fin 3 =>
  (((comparisons.get quarter).get side).traversal.initial.length⁻¹,
    ((comparisons.get quarter).get side).traversal.terminal.length⁻¹)

/-- Every weight retains its exact original endpoint-sample provenance. -/
private theorem weights_original (quarter : Quadrant) (side : Fin 3) :
    (weights quarter) side = (((comparisons.get quarter).get side).traversal.initial.length⁻¹,
      ((comparisons.get quarter).get side).traversal.terminal.length⁻¹) := by
  rewrite [weights, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- The original endpoint samples give both actual weights their strict positivity. -/
public theorem weights_positive (quarter : Quadrant) (side : Fin 3) :
    0 < ((weights quarter) side).1 ∧ 0 < ((weights quarter) side).2 := by
  rewrite [weights_original]
  exact ⟨Order.Field.inv_pos_direct ((comparisons.get quarter).get side).traversal.initial.positive,
    Order.Field.inv_pos_direct ((comparisons.get quarter).get side).traversal.terminal.positive⟩

/-- Keep the genuine endpoint-weight homography once outside every radial-source callback. -/
public def matrices := vectorOfFn fun quarter : Quadrant => vectorOfFn fun side : Fin 3 =>
  Parameter.endpointWeights ((weights quarter) side).1 ((weights quarter) side).2

/-- Each retained matrix has its exact original positive endpoint-weight equation. -/
private theorem matrices_original (quarter : Quadrant) (side : Fin 3) :
    (matrices quarter) side = Parameter.endpointWeights ((weights quarter) side).1 ((weights quarter) side).2 := by
  rewrite [matrices, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Both normalized endpoints retain the true inverse-scale images of the same actual formal tangent operands. -/
private theorem weighted_endpoints (quarter : Quadrant) (side : Fin 3) :
    Turning.point ((comparisons.get quarter).get side).traversal.initial.direction =
      (⟨((weights quarter) side).1 * ((Corners.lefts quarter) side).re,
        ((weights quarter) side).1 * ((Corners.lefts quarter) side).im⟩ : Canonical) ∧
    Turning.point ((segments.get quarter).get side).product =
      (⟨((weights quarter) side).2 * ((Corners.rights quarter) side).re,
        ((weights quarter) side).2 * ((Corners.rights quarter) side).im⟩ : Canonical) := by
  rewrite [weights_original]
  have actual := Segment.ofNoncollinearComparison_weighted_endpoints ((comparisons.get quarter).get side)
    ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    (Line.segment_edge_real _ _ (view quarter side)) (Line.segment_edge_imaginary _ _ (view quarter side))
    (Line.segment_edge_start _ _ (view quarter side)) (Line.segment_edge_stop _ _ (view quarter side))
    (determinant quarter side).ne'
  have same := congrArg (fun value : Segment ((comparisons.get quarter).get side).traversal.initial.direction
      ((comparisons.get quarter).get side).traversal.turn =>
        Turning.point value.product) (segments_original quarter side)
  exact ⟨actual.1, same.trans actual.2⟩

/-- The same new radial source curve has the genuine endpoint-weighted presentation of its original raw corner. -/
public theorem weighted_curve (quarter : Quadrant) (side : Fin 3) :
    ((sourceRows.get quarter).get side).curve = Line.segment
      ⟨((weights quarter) side).1 * ((Corners.lefts quarter) side).re,
        ((weights quarter) side).1 * ((Corners.lefts quarter) side).im⟩
      ⟨((weights quarter) side).2 * ((Corners.rights quarter) side).re,
        ((weights quarter) side).2 * ((Corners.rights quarter) side).im⟩ :=
  ((sourceRows.get quarter).get side).curve_original.trans
    (congrArg₂ Line.segment (weighted_endpoints quarter side).1 (weighted_endpoints quarter side).2)

/-- Adopt that SAME completed source preparation and derivative tuple at its true weighted-curve index. -/
@[expose] public def weighted (quarter : Quadrant) (side : Fin 3) :=
  ((sourceRows.get quarter).get side).prepared.cast (weighted_curve quarter side)

/-- Actual positive weights make the retained denominator nonzero on the original whole corner interval. -/
private theorem denominator_nonzero (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) : Parameter.denominator ((matrices quarter) side) time ≠ 0 := by
  have positive := (weights_positive quarter side)
  have floor := Parameter.endpointWeights_floor ((weights quarter) side).1 ((weights quarter) side).2 time inside
  rewrite [← matrices_original quarter side] at floor
  exact ((Order.Basic.lt_min positive.1 positive.2).trans_le floor).ne'

/-- Whole-interval position transport retains both original curve and positive-clearing parameter owners. -/
public theorem position (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (weighted quarter side).position 1 time =
      Pair.scale (Parameter.denominator ((matrices quarter) side) time)
        ((view quarter side).position 1 (Parameter.value ((matrices quarter) side) time)) :=
  Line.weighted_position ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    ((weights quarter) side).1 ((weights quarter) side).2 (view quarter side) (weighted quarter side)
    ((matrices quarter) side) (matrices_original quarter side) time (denominator_nonzero quarter side time inside)

/-- The same whole-interval map retains BOTH actual formal tangent banks and its genuine radial summand. -/
public theorem tangent (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (weighted quarter side).tangent 1 time =
      Pair.scale ((matrices quarter) side).c
        ((view quarter side).position 1 (Parameter.value ((matrices quarter) side) time)) +
      Pair.scale (Parameter.denominator ((matrices quarter) side) time *
        Parameter.derivative ((matrices quarter) side) time)
          ((view quarter side).tangent 1 (Parameter.value ((matrices quarter) side) time)) :=
  Line.weighted_tangent ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    ((weights quarter) side).1 ((weights quarter) side).2 (view quarter side) (weighted quarter side)
    ((matrices quarter) side) (matrices_original quarter side) time (denominator_nonzero quarter side time inside)

/-- Positive endpoint weights keep every original homography image in the same raw whole-corner interval. -/
public theorem inside (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (contained : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ Parameter.value ((matrices quarter) side) time ∧
      Parameter.value ((matrices quarter) side) time ≤ 1 := by
  have range := Parameter.endpointWeights_inside ((weights quarter) side).1 ((weights quarter) side).2 time
    (weights_positive quarter side).1 (weights_positive quarter side).2 contained
  have same := congrArg (fun matrix => Parameter.value matrix time) (matrices_original quarter side)
  exact ⟨range.1.trans_eq same.symm, same.trans_le range.2⟩

/-- Nonzero canonical coordinates also exclude zero in the parameter-one pair. -/
private theorem pair_ne_zero {point : Canonical} (nonzero : point ≠ 0) :
    (⟨point.re, point.im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have real := congrArg (fun value : Pair Rational 1 => value.re) zero
  have imaginary := congrArg (fun value : Pair Rational 1 => value.im) zero
  exact nonzero (Canonical.ext real imaginary)

/-- A scan of an affine chord excludes zero in the original prepared coordinates. -/
private theorem corner_position_nonzero {first last : Canonical}
    (prepared : Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (Line.segment first last) 0 1)
    (comparison : Winding.Comparison prepared.edge 1)
    (time : Rational) (contained : 0 ≤ time ∧ time ≤ 1) :
    prepared.position 1 time ≠ 0 := by
  have domain : (Line.segment first last).denominatorAt time ≠ 0 := by
    rewrite [Line.segment_denominator]
    exact (by decide : (1 : Canonical) ≠ 0)
  have inside : prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop := by
    rewrite [prepared.edge_start, prepared.edge_stop]
    exact contained
  have point : (Line.segment first last).point time ≠ 0 :=
    prepared.point_nonzero_of_comparison 1 comparison time inside domain
  exact pair_ne_zero point

/-- The SAME independent raw corner scan excludes zero at every retained whole-interval source parameter. -/
public theorem nonzero (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (contained : 0 ≤ time ∧ time ≤ 1) : (view quarter side).position 1 time ≠ 0 :=
  corner_position_nonzero (view quarter side) ((comparisons.get quarter).get side) time contained

/-- The actual same-curve coefficient transport follows from both original formal differential banks.

The genuine positive endpoint weights and independent raw comparison give
the full interval domain and zero exclusion. The retained rational map and
its signed derivative, rather than endpoint phase or a desired source
comparison, determine the angular pullback.
-/
public theorem coefficient (quarter : Quadrant) (side : Fin 3) (time : Rational)
    (contained : 0 ≤ time ∧ time ≤ 1) :
    (weighted quarter side).turningCoefficient 1 time =
      (view quarter side).turningCoefficient 1 (Parameter.value ((matrices quarter) side) time) *
        (⟨Parameter.derivative ((matrices quarter) side) time, 0⟩ : Canonical) :=
  Line.weighted_coefficient ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
    ((weights quarter) side).1 ((weights quarter) side).2 (view quarter side) (weighted quarter side)
    ((matrices quarter) side) (matrices_original quarter side) (by decide) time
    (denominator_nonzero quarter side time contained)
    (nonzero quarter side _ (inside quarter side time contained))

/-- The newly completed original radial source keeps its genuine per-cell preparation and admission. -/
public theorem admitted (quarter : Quadrant) (side : Fin 3)
    (cell : Fin ((sourceRows.get quarter).get side).partition.count) :
    (Line.Radial.CellPrograms.program ((sourceRows.get quarter).get side).cells cell).Admits
      ((Line.Radial.CellPrograms.physical ((sourceRows.get quarter).get side).cells cell).turningCoefficient 1) :=
  ((sourceRows.get quarter).get side).admitted cell

/-- The actual formal interior-pair position selects its original counterclockwise canonical side. -/
@[expose] public def sector (quarter : Quadrant) (side : Fin 3) : Quadrant :=
  if side.val = 0 then quarter else if side.val = 1 then Quadrant.next quarter
  else Quadrant.next (Quadrant.next (Quadrant.next quarter))

/-- The four exact normalized coordinate axes retain the original cut convention. -/
private def axisDirection (quarter : Quadrant) : Direction 1 :=
  if quarter.val = 0 then Direction.one else if quarter.val = 1 then Direction.imaginary
  else if quarter.val = 2 then Direction.one.opposite else Direction.imaginary.conjugate

/-- Each scalar axis direction has the same original Gaussian coordinate point. -/
private theorem axis_point : ∀ quarter : Quadrant, Turning.point (axisDirection quarter) = Sector.base quarter :=
  by decide

/-- The actual initial sample retains the normalized direction of its SAME positive formal endpoint velocity. -/
private theorem initial_direction (quarter : Quadrant) (side : Fin 3) :
    ((comparisons.get quarter).get side).traversal.initial.direction = axisDirection (sector quarter side) := by
  have actual := initial_value quarter side
  have pair := Corners.actual_pair quarter side
  have endpoint := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) pair.1
  have coordinates : ∀ (quarter : Quadrant) (side : Fin 3),
      (⟨(Sector.base quarter *
        (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).re,
        (Sector.base quarter *
          (if side.val = 0 then (⟨1, 0⟩ : Canonical) else if side.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)).im⟩ :
        Pair Rational 1) = Pair.scale (if side.val = 1 then 2 else 1) (axisDirection (sector quarter side)).value :=
    by decide
  exact ((comparisons.get quarter).get side).traversal.initial.direction_eq_of_scale
    (if side.val = 1 then 2 else 1) ((by decide : ∀ side : Fin 3,
      (0 : Rational) < if side.val = 1 then 2 else 1) side) _ (actual.trans (endpoint.trans (coordinates quarter side)))

/-- The actual terminal sample retains the other genuine formal tangent operand and its own original cut. -/
private theorem terminal_direction (quarter : Quadrant) (side : Fin 3) :
    ((comparisons.get quarter).get side).traversal.terminal.direction =
      axisDirection (Quadrant.next (sector quarter side)) := by
  have actual := terminal_value quarter side
  have pair := Corners.actual_pair quarter side
  have endpoint := congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Pair Rational 1)) pair.2
  have coordinates : ∀ (quarter : Quadrant) (side : Fin 3),
      (⟨(Sector.base quarter *
        (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).re,
        (Sector.base quarter *
          (if side.val = 0 then (⟨0, 1⟩ : Canonical) else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)).im⟩ :
        Pair Rational 1) = Pair.scale 1 (axisDirection (Quadrant.next (sector quarter side))).value := by decide
  exact ((comparisons.get quarter).get side).traversal.terminal.direction_eq_of_scale 1 (by decide) _
    (actual.trans (endpoint.trans (coordinates quarter side)))

/-- The normalized segment endpoint is the terminal sample of the same independent original raw comparison. -/
private theorem product_original (quarter : Quadrant) (side : Fin 3) :
    ((segments.get quarter).get side).product = ((comparisons.get quarter).get side).traversal.terminal.direction :=
  (congrArg Segment.product (segments_original quarter side)).trans
    (Segment.ofNoncollinearComparison_product ((comparisons.get quarter).get side)
      ((Corners.lefts quarter) side) ((Corners.rights quarter) side)
      (Line.segment_edge_real _ _ (view quarter side)) (Line.segment_edge_imaginary _ _ (view quarter side))
      (Line.segment_edge_start _ _ (view quarter side)) (Line.segment_edge_stop _ _ (view quarter side))
      (determinant quarter side).ne')

/-- The SAME normalized whole source curve has the original canonical side presentation at every parameter.

Both formal tangent endpoints and original positive sample normalizations
supply this exact rational-curve equation. No programme, phase-only angle,
source reading or desired output comparison is a premise.
-/
private theorem canonical_curve (quarter : Quadrant) (side : Fin 3) :
    ((sourceRows.get quarter).get side).curve = Line.Radial.diamondSide (sector quarter side) := by
  apply ((sourceRows.get quarter).get side).curve_original.trans
  change Line.segment _ _ = Line.segment _ _
  apply congrArg₂ Line.segment
  · exact (congrArg Turning.point (initial_direction quarter side)).trans (axis_point _)
  · exact (congrArg Turning.point ((product_original quarter side).trans (terminal_direction quarter side))).trans
      (axis_point _)

/-- Reuse the old retained canonical programme pointer at the actual source corner's derived side. -/
@[expose] public def canonicalProgram (quarter : Quadrant) (side : Fin 3) :=
  Realized.Canonical.canonical.programs (sector quarter side)

/-- The SAME original canonical programme genuinely admits this actual normalized corner preparation.

The complete supplied normalized derivative bank and old canonical
preparation remain distinct operands of formal coefficient congruence.
The whole rational-curve identity derives the admission internally.
-/
public theorem canonical_admitted (quarter : Quadrant) (side : Fin 3) :
    (canonicalProgram quarter side).Admits (((sourceRows.get quarter).get side).prepared.turningCoefficient 1) :=
  (Realized.Canonical.canonical.admitted (sector quarter side)).congr fun time _lower _upper =>
    (Realized.Canonical.canonical.preparations.get (sector quarter side)).turningCoefficient_congr
      ((sourceRows.get quarter).get side).prepared
      ((Realized.Canonical.canonical.curves_eq (sector quarter side)).trans (canonical_curve quarter side).symm)
      rfl rfl 1 time

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial (CellPrograms cellAt)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- Each actual original radial tuple indexes its same complete preparation-pointer table. -/
public abbrev Physicals (quarter : Quadrant) (side : Fin 3) :=
  DependentVector (fun cell : Fin ((sourceRows.get quarter).get side).partition.count =>
    Prepared ((sourceRows.get quarter).get side).curve
      (cellAt ((sourceRows.get quarter).get side).partition cell).lower
      (cellAt ((sourceRows.get quarter).get side).partition cell).upper)

/-- Adopt all complete old cell preparations once, without re-running any differential or restriction producer. -/
public def physicals : DependentVector (fun quarter : Quadrant => DependentVector (Physicals quarter)) :=
  .ofFn fun quarter => .ofFn fun side => CellPrograms.physicals ((sourceRows.get quarter).get side).cells

/-- Each pointer-table entry is the same actual retained original cell preparation. -/
public theorem physicals_original (quarter : Quadrant) (side : Fin 3)
    (cell : Fin ((sourceRows.get quarter).get side).partition.count) :
    (((physicals.get quarter).get side).get cell) =
      CellPrograms.physical ((sourceRows.get quarter).get side).cells cell := by
  dsimp only [physicals]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.physicals_get _ _

/-- Each old admitted radial programme is adopted once into its original bounded pointer table. -/
@[expose] public def programs := DependentVector.ofFn fun quarter : Quadrant => DependentVector.ofFn fun side : Fin 3 =>
  CellPrograms.programs ((sourceRows.get quarter).get side).cells

/-- The programme-pointer table retains its actual complete original owner at every cell. -/
public theorem programs_original (quarter : Quadrant) (side : Fin 3)
    (cell : Fin ((sourceRows.get quarter).get side).partition.count) :
    ((programs.get quarter).get side) cell = CellPrograms.program ((sourceRows.get quarter).get side).cells cell := by
  dsimp only [programs]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.programs_get _ _

/-- Adopt each completed original radial programme head; no output factory is invoked by this table. -/
@[expose] public def heads := DependentVector.ofFn fun quarter : Quadrant => DependentVector.ofFn fun side : Fin 3 =>
  CellPrograms.heads ((sourceRows.get quarter).get side).cells

/-- The completed head table reads each exact original radial-cell head. -/
public theorem heads_original (quarter : Quadrant) (side : Fin 3)
    (cell : Fin ((sourceRows.get quarter).get side).partition.count) :
    ((heads.get quarter).get side) cell = CellPrograms.head ((sourceRows.get quarter).get side).cells cell := by
  dsimp only [heads]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  exact CellPrograms.heads_get _ _

/-- Keep each actual corner's original bounded radial programme word once in cell order. -/
public def words := DependentVector.ofFn fun quarter : Quadrant => vectorOfFn fun side : Fin 3 =>
  List.ofFn ((programs.get quarter).get side)

/-- Every saved word retains its exact same original bounded programme table. -/
public theorem words_original (quarter : Quadrant) (side : Fin 3) :
    (words.get quarter) side = List.ofFn ((programs.get quarter).get side) := by
  dsimp only [words]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- Complete only the twelve missing whole radial outputs from the SAME already retained cell heads. -/
public def outputs := DependentVector.ofFn fun quarter : Quadrant => vectorOfFn fun side : Fin 3 =>
  Sum.sumList (List.ofFn ((heads.get quarter).get side))

/-- Each new whole head folds those same retained programme outputs, with no programme/output replay. -/
public theorem outputs_original (quarter : Quadrant) (side : Fin 3) :
    (outputs.get quarter) side = RefinementProgram.outputSum ((words.get quarter) side) := by
  have actual : (outputs.get quarter) side = Sum.sumList (List.ofFn ((heads.get quarter).get side)) := by
    dsimp only [outputs]
    rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
    rfl
  exact actual.trans ((RefinementProgram.outputSum_ofFn_heads ((programs.get quarter).get side)
    ((heads.get quarter).get side) (fun cell => (heads_original quarter side cell).trans
      ((CellPrograms.head_original _ cell).trans
        (congrArg RefinementProgram.output (programs_original quarter side cell).symm)))).trans
          (congrArg RefinementProgram.outputSum (words_original quarter side).symm))

/-- Complete each genuinely missing whole radial geometric fold once beside its exact programme word. -/
@[expose] public def geometries := DependentVector.ofFn fun quarter : Quadrant => vectorOfFn fun side : Fin 3 =>
  RefinementProgram.geometricSum ((words.get quarter) side)

/-- Each saved whole geometric stream retains the exact same original programme-word provenance. -/
public theorem geometries_original (quarter : Quadrant) (side : Fin 3) :
    (geometries.get quarter) side = RefinementProgram.geometricSum ((words.get quarter) side) := by
  dsimp only [geometries]
  rewrite [DependentVector.ofFn_get, vectorOfFn_apply]
  rfl

/-- The same four old canonical programmes share their missing quarter-geometric views across all corner rows. -/
@[expose] public def canonicalGeometries := vectorOfFn fun quarter : Quadrant =>
  (Realized.Canonical.canonical.programs quarter).geometric

/-- The actual old canonical head and saved radial whole output determine the comparison type. -/
@[expose] public def Meaning (quarter : Quadrant) (side : Fin 3) :=
  NamedEquivalent (Realized.Canonical.canonicalHeads (sector quarter side)).name ((outputs.get quarter) side).name

/-- Genuine old canonical admission and the actual saved radial partition derive this same-corner source comparison.

All programme, physical-preparation, head and whole-fold operands are
completed before this controller. Its callbacks only project those exact
supplied entries; no programme, source, scanner or output factory runs.
-/
@[expose] public def compare (quarter : Quadrant) (side : Fin 3) : Meaning quarter side :=
  ((sourceRows.get quarter).get side).output_equivalent_ofObservations
    (canonicalProgram quarter side) (canonical_admitted quarter side)
    ((physicals.get quarter).get side) (physicals_original quarter side)
    ((programs.get quarter).get side) (programs_original quarter side)
    ((heads.get quarter).get side) (heads_original quarter side)
    ((words.get quarter) side) (words_original quarter side)
    (Realized.Canonical.canonicalHeads (sector quarter side)) ((outputs.get quarter) side)
    (vectorOfFn_apply _ _) (outputs_original quarter side)
    (canonicalGeometries (sector quarter side)) ((geometries.get quarter) side)
    (vectorOfFn_apply _ _) (geometries_original quarter side)

/-- Retain all actual twelve same-corner wholefold controllers before any later occurrence/source request. -/
@[expose] public def meanings : DependentVector (fun quarter : Quadrant => DependentVector (Meaning quarter)) :=
  .ofFn fun quarter => .ofFn (compare quarter)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same positive-interior corner selects the original whole, second-half or first-half parameter window. -/
@[expose] public def initial (side : Fin 3) : Rational := if side.val = 1 then 1 / 2 else 0

/-- The reference window's actual terminal parameter retains the original corner's orientation. -/
@[expose] public def terminal (side : Fin 3) : Rational := if side.val = 2 then 1 / 2 else 1

/-- Actual reference-ray lengths give the positive clearing factor at every original parameter. -/
public def clearing (side : Fin 3) (time : Rational) : Rational :=
  if side.val = 0 then 1 else if side.val = 1 then 2 - time else 1 + time

/-- The actual reference interpolation has its original whole or half-quarter rational parameter. -/
public def parameter (side : Fin 3) (time : Rational) : Rational :=
  if side.val = 0 then time else if side.val = 1 then 1 / (2 - time) else time / (1 + time)

/-- The genuine quotient derivative is retained separately from the value and clearing factor. -/
private def velocity (side : Fin 3) (time : Rational) : Rational :=
  if side.val = 0 then 1 else 1 / (clearing side time) ^ 2

/-- The actual affine clearing factor retains its signed formal derivative. -/
private def clearingDerivative (side : Fin 3) : Rational :=
  if side.val = 0 then 0 else if side.val = 1 then -1 else 1

/-- Every actual whole reference interval has a genuine unit clearing floor. -/
private theorem clearing_positive (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    0 < clearing side time := by
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices side with rfl | rfl | rfl
  · exact (by decide : (0 : Rational) < 1)
  · change 0 < 2 - time
    have floor := Arithmetic.sub_le_sub_left_direct upper 2
    exact (by decide : (0 : Rational) < 2 - 1).trans_le floor
  · change 0 < 1 + time
    exact Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide) lower

/-- The retained rational parameter reads its exact original cleared affine numerator. -/
private theorem parameter_cleared (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    clearing side time * parameter side time = if side.val = 1 then 1 else time := by
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices side with rfl | rfl | rfl
  · change 1 * time = time
    ring1
  · change (2 - time) * (1 / (2 - time)) = 1
    exact (show (2 - time) * (1 / (2 - time)) = (1 / (2 - time)) * (2 - time) by ring1).trans
      (Field.div_mul_cancel_of_ne _ _ (clearing_positive 1 time lower upper).ne')
  · change (1 + time) * (time / (1 + time)) = time
    exact (show (1 + time) * (time / (1 + time)) = (time / (1 + time)) * (1 + time) by ring1).trans
      (Field.div_mul_cancel_of_ne _ _ (clearing_positive 2 time lower upper).ne')

/-- The same fixed face axis distributes through actual affine coordinate interpolation. -/
private theorem interpolate (axis first last : Canonical) (time : Rational) :
    (⟨(axis * first).re + time * ((axis * last).re - (axis * first).re),
      (axis * first).im + time * ((axis * last).im - (axis * first).im)⟩ : Canonical) =
      axis * ⟨first.re + time * (last.re - first.re), first.im + time * (last.im - first.im)⟩ := by
  apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The same old canonical preparation reads its quarter coordinates at every parameter, before any normalization. -/
public theorem canonical_point (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (Realized.Canonical.canonical.curves (sector quarter side)).point time = Sector.base quarter *
      (if side.val = 0 then (⟨1 - time, time⟩ : Canonical)
        else if side.val = 1 then ⟨-time, 1 - time⟩ else ⟨time, time - 1⟩) := by
  have axes : ∀ (quarter : Quadrant) (side : Fin 3),
      (⟨(Quadrant.axis (sector quarter side)).x, (Quadrant.axis (sector quarter side)).y⟩ : Canonical) =
        Sector.base quarter * (if side.val = 0 then (⟨1, 0⟩ : Canonical)
          else if side.val = 1 then ⟨0, 1⟩ else ⟨0, -1⟩) ∧
      (⟨(Quadrant.axis (Quadrant.next (sector quarter side))).x,
        (Quadrant.axis (Quadrant.next (sector quarter side))).y⟩ : Canonical) =
          Sector.base quarter * (if side.val = 0 then (⟨0, 1⟩ : Canonical)
            else if side.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩) := by decide
  rewrite [Realized.Canonical.canonical.curves_eq]
  change (Line.segment _ _).point time = _
  rewrite [Line.segment_point, (axes quarter side).1, (axes quarter side).2, interpolate]
  apply congrArg (fun value : Canonical => Sector.base quarter * value)
  have sides : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases sides side with rfl | rfl | rfl
  · change (⟨1 + time * (0 - 1), 0 + time * (1 - 0)⟩ : Canonical) = ⟨1 - time, time⟩
    apply Canonical.ext <;> ring1
  · change (⟨0 + time * (-1 - 0), 1 + time * (0 - 1)⟩ : Canonical) = ⟨-time, 1 - time⟩
    apply Canonical.ext <;> ring1
  · change (⟨0 + time * (1 - 0), -1 + time * (0 - -1)⟩ : Canonical) = ⟨time, time - 1⟩
    apply Canonical.ext <;> ring1

/-- Scalar multiplication commutes with the same original fixed face axis without changing its complex owner. -/
private theorem scalar_axis (axis : Canonical) (factor first last : Rational) :
    (⟨factor, 0⟩ : Canonical) * (axis * ⟨first, last⟩) = axis * ⟨factor * first, factor * last⟩ := by
  apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The original reference corner's entire ray interpolation has its genuine cleared canonical-half map.

The two actual triangle tangent operands remain the reference inputs.
The two nonradial positions select opposite half-quarter windows; this
all-time identity does not assert a source or scanner equality.
-/
private theorem reference_point (corner : Corner Octahedron.owner) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Line.segment (Corners.referenceLeft corner) (Corners.referenceRight corner)).point time =
      (⟨clearing corner.position time, 0⟩ : Canonical) *
        (Realized.Canonical.canonical.curves (sector (Cells.quadrant corner.face) corner.position)).point
          (parameter corner.position time) := by
  have actual := Corners.reference_pair corner
  rewrite [Line.segment_point, actual.1, actual.2, canonical_point, scalar_axis, interpolate]
  apply congrArg (fun value : Canonical => Sector.base (Cells.quadrant corner.face) * value)
  have cleared := parameter_cleared corner.position time lower upper
  have sides : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases sides corner.position with side | side | side
  · rewrite [side]
    change (⟨1 + time * (0 - 1), 0 + time * (1 - 0)⟩ : Canonical) = ⟨1 * (1 - time), 1 * time⟩
    apply Canonical.ext <;> ring1
  · rewrite [side] at cleared ⊢
    change (2 - time) * parameter 1 time = 1 at cleared
    change (⟨-1 + time * (-1 - -1), 1 + time * (0 - 1)⟩ : Canonical) =
      ⟨(2 - time) * -parameter 1 time, (2 - time) * (1 - parameter 1 time)⟩
    apply Canonical.ext
    · change -1 + time * (-1 - -1) = (2 - time) * -parameter 1 time
      calc
        _ = -1 := by ring1
        _ = -((2 - time) * parameter 1 time) := congrArg Neg.neg cleared.symm
        _ = _ := by ring1
    · change 1 + time * (0 - 1) = (2 - time) * (1 - parameter 1 time)
      calc
        _ = (2 - time) - 1 := by ring1
        _ = (2 - time) - (2 - time) * parameter 1 time := congrArg (fun value => (2 - time) - value) cleared.symm
        _ = _ := by ring1
  · rewrite [side] at cleared ⊢
    change (1 + time) * parameter 2 time = time at cleared
    change (⟨0 + time * (1 - 0), -1 + time * (-1 - -1)⟩ : Canonical) =
      ⟨(1 + time) * parameter 2 time, (1 + time) * (parameter 2 time - 1)⟩
    apply Canonical.ext
    · change 0 + time * (1 - 0) = (1 + time) * parameter 2 time
      exact (show 0 + time * (1 - 0) = time by ring1).trans cleared.symm
    · change -1 + time * (-1 - -1) = (1 + time) * (parameter 2 time - 1)
      calc
        _ = time - (1 + time) := by ring1
        _ = (1 + time) * parameter 2 time - (1 + time) := congrArg (fun value => value - (1 + time)) cleared.symm
        _ = _ := by ring1

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Differentials

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same retained quotient derivative has its exact cleared numerator on each actual corner. -/
private theorem velocity_cleared (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    clearing side time * velocity side time =
      if side.val = 0 then 1 else if side.val = 1 then parameter side time else 1 - parameter side time := by
  have nonzero := (clearing_positive side time lower upper).ne'
  have mapped := parameter_cleared side time lower upper
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices side with rfl | rfl | rfl
  · change (1 : Rational) * 1 = 1
    ring1
  · change (2 - time) * velocity 1 time = parameter 1 time
    change (2 - time) * parameter 1 time = 1 at mapped
    change 2 - time ≠ 0 at nonzero
    have squareNonzero := Field.mul_ne_zero_direct nonzero nonzero
    have read : velocity 1 time * ((2 - time) * (2 - time)) = 1 := by
      change (1 / (2 - time) ^ 2) * ((2 - time) * (2 - time)) = 1
      rewrite [← pow_two]
      exact Field.div_mul_cancel_of_ne _ _ (by rewrite [pow_two]; exact squareNonzero)
    apply Field.mul_right_cancel_of_ne nonzero
    calc
      _ = velocity 1 time * ((2 - time) * (2 - time)) := by ring1
      _ = 1 := read
      _ = parameter 1 time * (2 - time) := mapped.symm.trans (by ring1)
  · change (1 + time) * velocity 2 time = 1 - parameter 2 time
    change (1 + time) * parameter 2 time = time at mapped
    change 1 + time ≠ 0 at nonzero
    have squareNonzero := Field.mul_ne_zero_direct nonzero nonzero
    have read : velocity 2 time * ((1 + time) * (1 + time)) = 1 := by
      change (1 / (1 + time) ^ 2) * ((1 + time) * (1 + time)) = 1
      rewrite [← pow_two]
      exact Field.div_mul_cancel_of_ne _ _ (by rewrite [pow_two]; exact squareNonzero)
    apply Field.mul_right_cancel_of_ne nonzero
    calc
      _ = velocity 2 time * ((1 + time) * (1 + time)) := by ring1
      _ = 1 := read
      _ = (1 + time) - time := by ring1
      _ = (1 + time) - (1 + time) * parameter 2 time := congrArg (fun value => (1 + time) - value) mapped.symm
      _ = _ := by ring1

/-- The old canonical differential reads its actual affine endpoint difference from the supplied formal bank. -/
public theorem canonical_tangent (quarter : Quadrant) (side : Fin 3) (time : Rational) :
    (Realized.Canonical.canonical.preparations.get (sector quarter side)).differential.tangent time =
      Sector.base quarter * (if side.val = 0 then (⟨-1, 1⟩ : Canonical)
        else if side.val = 1 then ⟨-1, -1⟩ else ⟨1, 1⟩) := by
  let source := Realized.Canonical.canonical
  let selected := sector quarter side
  let first : Canonical := ⟨(Quadrant.axis selected).x, (Quadrant.axis selected).y⟩
  let last : Canonical := ⟨(Quadrant.axis (Quadrant.next selected)).x, (Quadrant.axis (Quadrant.next selected)).y⟩
  have original : source.curves selected = Line.segment first last := source.curves_eq selected
  have actual := Line.segment_tangent first last
    ((source.preparations.get selected).differential.cast original) time
  rewrite [Differential.cast_tangent] at actual
  have firstRead : (source.curves selected).point 0 = first :=
    (congrArg (fun curve : RationalCurve => curve.point 0) original).trans (Line.segment_endpoints first last).1
  have lastRead : (source.curves selected).point 1 = last :=
    (congrArg (fun curve : RationalCurve => curve.point 1) original).trans (Line.segment_endpoints first last).2
  have endpoints : (source.preparations.get selected).differential.tangent time =
      ((source.curves selected).point 1) - ((source.curves selected).point 0) :=
    actual.trans (congrArg₂ (fun first last : Canonical => (⟨last.re - first.re, last.im - first.im⟩ : Canonical))
      firstRead.symm lastRead.symm)
  rewrite [canonical_point, canonical_point] at endpoints
  exact endpoints.trans (by
    have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
    rcases choices side with rfl | rfl | rfl
    · change Sector.base quarter * (⟨0, 1⟩ : Canonical) - Sector.base quarter * ⟨1, 0⟩ =
        Sector.base quarter * ⟨-1, 1⟩
      apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im] <;> ring1
    · change Sector.base quarter * (⟨-1, 0⟩ : Canonical) - Sector.base quarter * ⟨0, 1⟩ =
        Sector.base quarter * ⟨-1, -1⟩
      apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im] <;> ring1
    · change Sector.base quarter * (⟨1, 0⟩ : Canonical) - Sector.base quarter * ⟨0, -1⟩ =
        Sector.base quarter * ⟨1, 1⟩
      apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
        Basic.sub_re, Basic.sub_im] <;> ring1)

/-- Any supplied reference-ray derivative retains the actual outgoing-to-negative-incoming tangent operands. -/
private theorem reference_tangent (corner : Corner Octahedron.owner)
    (differential : Differential (Line.segment (Corners.referenceLeft corner) (Corners.referenceRight corner)))
    (time : Rational) : differential.tangent time = Sector.base (Cells.quadrant corner.face) *
      (if corner.position.val = 0 then (⟨-1, 1⟩ : Canonical)
        else if corner.position.val = 1 then ⟨0, -1⟩ else ⟨1, 0⟩) := by
  have operands := Corners.reference_pair corner
  rewrite [Line.segment_tangent, operands.1, operands.2]
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices corner.position with side | side | side
  · rewrite [side]
    change (⟨(Sector.base _ * (⟨0, 1⟩ : Canonical)).re - (Sector.base _ * (⟨1, 0⟩ : Canonical)).re,
      (Sector.base _ * (⟨0, 1⟩ : Canonical)).im - (Sector.base _ * (⟨1, 0⟩ : Canonical)).im⟩ : Canonical) =
      Sector.base (Cells.quadrant corner.face) * ⟨-1, 1⟩
    apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [side]
    change (⟨(Sector.base _ * (⟨-1, 0⟩ : Canonical)).re - (Sector.base _ * (⟨-1, 1⟩ : Canonical)).re,
      (Sector.base _ * (⟨-1, 0⟩ : Canonical)).im - (Sector.base _ * (⟨-1, 1⟩ : Canonical)).im⟩ : Canonical) =
      Sector.base (Cells.quadrant corner.face) * ⟨0, -1⟩
    apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [side]
    change (⟨(Sector.base _ * (⟨1, -1⟩ : Canonical)).re - (Sector.base _ * (⟨0, -1⟩ : Canonical)).re,
      (Sector.base _ * (⟨1, -1⟩ : Canonical)).im - (Sector.base _ * (⟨0, -1⟩ : Canonical)).im⟩ : Canonical) =
      Sector.base (Cells.quadrant corner.face) * ⟨1, 0⟩
    apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

/-- The actual whole reference ray and old canonical differential obey the full signed rational chain rule.

The real quotient velocity and affine scale derivative are both retained.
This is a formal derivative-bank statement and does not follow by
pointwise differentiation of the separately proved curve identity.
-/
private theorem tangent_map (corner : Corner Octahedron.owner)
    (differential : Differential (Line.segment (Corners.referenceLeft corner) (Corners.referenceRight corner)))
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    differential.tangent time =
      (⟨clearing corner.position time, 0⟩ : Canonical) *
        ((Realized.Canonical.canonical.preparations.get
          (sector (Cells.quadrant corner.face) corner.position)).differential.tangent
          (parameter corner.position time) * (⟨velocity corner.position time, 0⟩ : Canonical)) +
      (⟨clearingDerivative corner.position, 0⟩ : Canonical) *
        (Realized.Canonical.canonical.curves (sector (Cells.quadrant corner.face) corner.position)).point
          (parameter corner.position time) := by
  rewrite [reference_tangent, canonical_tangent, canonical_point]
  have actual := velocity_cleared corner.position time lower upper
  let axis := Sector.base (Cells.quadrant corner.face)
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices corner.position with side | side | side
  · rewrite [side]
    change axis * (⟨-1, 1⟩ : Canonical) =
      (⟨1, 0⟩ : Canonical) * (axis * ⟨-1, 1⟩ * ⟨1, 0⟩) + ⟨0, 0⟩ * (axis * ⟨1 - time, time⟩)
    apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
      Basic.add_re, Basic.add_im] <;> ring1
  · rewrite [side] at actual ⊢
    change (2 - time) * velocity 1 time = parameter 1 time at actual
    change axis * (⟨0, -1⟩ : Canonical) =
      (⟨2 - time, 0⟩ : Canonical) * (axis * ⟨-1, -1⟩ * ⟨velocity 1 time, 0⟩) +
        ⟨-1, 0⟩ * (axis * ⟨-parameter 1 time, 1 - parameter 1 time⟩)
    have identity (scale mapped derivative : Rational) :
        (⟨scale, 0⟩ : Canonical) * (axis * ⟨-1, -1⟩ * ⟨derivative, 0⟩) +
          ⟨-1, 0⟩ * (axis * ⟨-mapped, 1 - mapped⟩) =
        axis * ⟨-(scale * derivative) + mapped, -(scale * derivative) - 1 + mapped⟩ := by
      apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
        Basic.add_re, Basic.add_im] <;> ring1
    rewrite [identity, actual]
    apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1
  · rewrite [side] at actual ⊢
    change (1 + time) * velocity 2 time = 1 - parameter 2 time at actual
    change axis * (⟨1, 0⟩ : Canonical) =
      (⟨1 + time, 0⟩ : Canonical) * (axis * ⟨1, 1⟩ * ⟨velocity 2 time, 0⟩) +
        ⟨1, 0⟩ * (axis * ⟨parameter 2 time, parameter 2 time - 1⟩)
    have identity (scale mapped derivative : Rational) :
        (⟨scale, 0⟩ : Canonical) * (axis * ⟨1, 1⟩ * ⟨derivative, 0⟩) +
          ⟨1, 0⟩ * (axis * ⟨mapped, mapped - 1⟩) =
        axis * ⟨scale * derivative + mapped, scale * derivative + mapped - 1⟩ := by
      apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im,
        Basic.add_re, Basic.add_im] <;> ring1
    rewrite [identity, actual]
    apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Differentials

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Coefficients

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The same original affine canonical side excludes zero at every real rational parameter. -/
public theorem canonical_nonzero (quarter : Quadrant) (time : Rational) :
    (Realized.Canonical.canonical.preparations.get quarter).position 1 time ≠ 0 := by
  intro zero
  have horizontal := congrArg (fun value : Pair Rational 1 => value.re) zero
  have vertical := congrArg (fun value : Pair Rational 1 => value.im) zero
  change ((Realized.Canonical.canonical.curves quarter).point time).re = 0 at horizontal
  change ((Realized.Canonical.canonical.curves quarter).point time).im = 0 at vertical
  rewrite [Realized.Canonical.canonical.curves_eq] at horizontal vertical
  have origin : (⟨((Line.Radial.diamondSide quarter).point time).re,
      ((Line.Radial.diamondSide quarter).point time).im⟩ : Point Rational) = ⟨0, 0⟩ :=
    Point.ext horizontal vertical
  have coordinate :=  (Line.Radial.diamondSide_local quarter time).symm.trans
    ((Quadrant.unrotate_eq_origin quarter _).mpr origin)
  have first := congrArg Point.x coordinate
  have last := congrArg Point.y coordinate
  have scalar : (1 : Rational) = 0 :=
    (show (1 : Rational) = (1 - time) + time by ring1).trans
      ((congrArg₂ (fun left right : Rational => left + right) first last).trans (by decide))
  exact (by decide : (1 : Rational) ≠ 0) scalar

/-- The actual original reference preparation keeps the whole-parameter positive radial position transport. -/
public theorem position (corner : Corner Octahedron.owner)
    (prepared : Prepared (Line.segment (Corners.referenceLeft corner) (Corners.referenceRight corner)) 0 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    prepared.position 1 time = Pair.scale (clearing corner.position time)
      ((Realized.Canonical.canonical.preparations.get
        (sector (Cells.quadrant corner.face) corner.position)).position 1 (parameter corner.position time)) := by
  have actual := reference_point corner time lower upper
  apply Pair.ext
  · exact (congrArg Basic.re actual).trans (by
      dsimp only [Prepared.position, Pair.scale]
      change clearing corner.position time * _ - 0 * _ = clearing corner.position time * _
      ring1)
  · exact (congrArg Basic.im actual).trans (by
      dsimp only [Prepared.position, Pair.scale]
      change clearing corner.position time * _ + 0 * _ = clearing corner.position time * _
      ring1)

/-- Both retained formal derivatives keep the actual parameter and radial summands in their original pair owner. -/
private theorem tangent (corner : Corner Octahedron.owner)
    (prepared : Prepared (Line.segment (Corners.referenceLeft corner) (Corners.referenceRight corner)) 0 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    prepared.tangent 1 time = Pair.scale (clearing corner.position time)
      (Pair.scale (velocity corner.position time)
        ((Realized.Canonical.canonical.preparations.get
          (sector (Cells.quadrant corner.face) corner.position)).tangent 1 (parameter corner.position time))) +
      Pair.scale (clearingDerivative corner.position)
        ((Realized.Canonical.canonical.preparations.get
          (sector (Cells.quadrant corner.face) corner.position)).position 1 (parameter corner.position time)) := by
  have actual := Differentials.tangent_map corner prepared.differential time lower upper
  apply Pair.ext
  · exact (congrArg Basic.re actual).trans (by
      dsimp only [Prepared.position, Prepared.tangent, Pair.scale]
      simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im, Basic.add_re, Pair.add_re]
      ring1)
  · exact (congrArg Basic.im actual).trans (by
      dsimp only [Prepared.position, Prepared.tangent, Pair.scale]
      simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im, Basic.add_im, Pair.add_im]
      ring1)

/-- The true reference-corner angular coefficient is the original canonical coefficient under its rational map.

The supplied original reference preparation, both actual formal derivative
banks, positive clearing factor and genuine zero exclusion derive this
source-level identity. No programme, source balance or integer equation
is assumed, and no pointwise curve identity is differentiated.
-/
private theorem coefficient (corner : Corner Octahedron.owner)
    (prepared : Prepared (Line.segment (Corners.referenceLeft corner) (Corners.referenceRight corner)) 0 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    prepared.turningCoefficient 1 time =
      (Realized.Canonical.canonical.preparations.get
        (sector (Cells.quadrant corner.face) corner.position)).turningCoefficient 1 (parameter corner.position time) *
          (⟨velocity corner.position time, 0⟩ : Canonical) := by
  rewrite [prepared.turningCoefficient_unit, Prepared.turningCoefficient_unit,
    position corner prepared time lower upper,
    tangent corner prepared time lower upper,
    Plane.Turn.Differential.scale_radial (by decide : (0 : Rational) < 1)
      _ _ (canonical_nonzero _ _) _ _ (clearing_positive corner.position time lower upper).ne',
    Plane.Turn.Differential.tangent_scale]
  apply Canonical.ext <;> simp only [-eq_self, -iff_self, Basic.mul_re, Basic.mul_im] <;> ring1

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Coefficients

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- One shared original midpoint partition keeps its two actual ordered half-quarter cells. -/
public def division : AxisPartition 0 1 [1 / 2] := AxisPartition.build 0 1 (by decide) [1 / 2]

/-- The shared original cut bank has exactly its actual two ordered cells. -/
public theorem division_count : division.count = 2 := by decide

/-- Read one bounded interval directly from the same original shared partition cache. -/
@[expose] public def cell (index : Fin division.count) :=
  let original := Fin.cast division.count_eq index
  division.intervals[original.val]'original.isLt

/-- The bounded cell read is an actual occurrence of that same retained interval list. -/
private theorem cell_mem (index : Fin division.count) : cell index ∈ division.intervals :=
  List.getElem_mem (Fin.cast division.count_eq index).isLt

/-- Every actual cached cell has genuine original unit-side endpoint bounds. -/
public theorem bounds (index : Fin division.count) :
    (0 ≤ (cell index).lower ∧ (cell index).lower ≤ 1) ∧
      (0 ≤ (cell index).upper ∧ (cell index).upper ≤ 1) := by
  have actual := division.interval_bounds (cell_mem index)
  exact ⟨⟨actual.1, (cell index).ordered.le.trans actual.2⟩,
    ⟨actual.1.trans (cell index).ordered.le, actual.2⟩⟩

/-- Each old canonical curve indexes its missing oriented preparation views on that same shared partition. -/
public abbrev Pieces (quarter : Quadrant) := DependentVector (fun index : Fin division.count =>
  Prepared (Realized.Canonical.canonical.curves quarter) (cell index).lower (cell index).upper)

/-- Materialize only the missing interval views while retaining each complete old canonical differential bank. -/
@[expose] public def pieces : DependentVector Pieces := .ofFn fun quarter => DependentVector.ofFn fun index =>
  (Realized.Canonical.canonical.preparations.get quarter).restrict
    (cell index).lower (cell index).upper

/-- Every interval view retains the exact old preparation and original oriented endpoints. -/
public theorem pieces_original (quarter : Quadrant) (index : Fin division.count) :
    (pieces.get quarter).get index = (Realized.Canonical.canonical.preparations.get quarter).restrict
      (cell index).lower (cell index).upper := by
  dsimp only [pieces]
  rewrite [DependentVector.ofFn_get, DependentVector.ofFn_get]
  rfl

/-- Construct only the missing eight half-quarter coefficient tables from the same original source. -/
public def expressions := vectorOfFn fun quarter : Quadrant => vectorOfFn fun index : Fin division.count =>
  Realized.Canonical.canonical.intervalExpression quarter (cell index).lower (cell index).upper

/-- Each new table keeps its original source and exact shared-partition interval provenance. -/
public theorem expressions_original (quarter : Quadrant) (index : Fin division.count) :
    (expressions quarter) index = Realized.Canonical.canonical.intervalExpression quarter
      (cell index).lower (cell index).upper := by
  rewrite [expressions, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Build each missing interval programme once, sharing the old source floor, reciprocal and contraction block. -/
@[expose] public def programs : VectorData (VectorData RefinementProgram division.count) 4 :=
  vectorOfFn fun quarter => vectorOfFn fun index => Realized.Canonical.canonical.intervalProgram quarter
    (cell index).lower (cell index).upper (bounds index).1 (bounds index).2
    ((pieces.get quarter).get index) ((expressions quarter) index) (expressions_original quarter index)

/-- Read the complete original programme factory on the same supplied cache entries. -/
private theorem programs_original (quarter : Quadrant) (index : Fin division.count) :
    (programs quarter) index = Realized.Canonical.canonical.intervalProgram quarter
      (cell index).lower (cell index).upper (bounds index).1 (bounds index).2
      ((pieces.get quarter).get index) ((expressions quarter) index) (expressions_original quarter index) := by
  rewrite [programs, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Actual interval geometry and both old formal derivative banks derive each retained programme's admission. -/
public theorem admitted (quarter : Quadrant) (index : Fin division.count) :
    ((programs quarter) index).Admits (((pieces.get quarter).get index).turningCoefficient 1) := by
  rewrite [programs_original]
  exact Realized.Canonical.canonical.interval_admitted quarter
    (cell index).lower (cell index).upper (bounds index).1 (bounds index).2
    ((pieces.get quarter).get index) ((expressions quarter) index) (expressions_original quarter index)

/-- Complete the eight genuinely missing interval heads once, outside all partition and occurrence callbacks. -/
@[expose] public def heads := vectorOfFn fun quarter : Quadrant => vectorOfFn fun index : Fin division.count =>
  ((programs quarter) index).output

/-- Every retained interval head belongs to the same original interval programme. -/
public theorem heads_original (quarter : Quadrant) (index : Fin division.count) :
    (heads quarter) index = ((programs quarter) index).output := by
  rewrite [heads, vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Save each same old quarter's genuine chronological half-programme word once. -/
public def words := vectorOfFn fun quarter : Quadrant => List.ofFn (programs quarter)

/-- The saved two-cell word retains the exact original programme table and its bounded order. -/
public theorem words_original (quarter : Quadrant) : words quarter = List.ofFn (programs quarter) :=
  vectorOfFn_apply _ quarter

/-- Complete the four missing half-word outputs solely from their saved interval heads. -/
@[expose] public def outputs := vectorOfFn fun quarter : Quadrant => Sum.sumList (List.ofFn (heads quarter))

/-- The saved half-word output has exact original programme-word provenance, without output replay. -/
public theorem outputs_original (quarter : Quadrant) :
    outputs quarter = RefinementProgram.outputSum (words quarter) :=
  (vectorOfFn_apply _ quarter).trans
    ((RefinementProgram.outputSum_ofFn_heads (programs quarter) (heads quarter) (heads_original quarter)).trans
      (congrArg RefinementProgram.outputSum (words_original quarter).symm))

/-- Complete only the four missing whole half-word geometric streams from their same retained programme words. -/
@[expose] public def geometries := vectorOfFn fun quarter : Quadrant => RefinementProgram.geometricSum (words quarter)

/-- The original quarter head and supplied half-word head determine this actual partition comparison. -/
@[expose] public def Meaning (quarter : Quadrant) := NamedEquivalent
  (Realized.Canonical.canonicalHeads quarter).name (outputs quarter).name

/-- Exhaustive original partition geometry compares the same saved canonical programme with its actual half-word.

Every original head, interval preparation and whole fold is supplied.
The two half programmes genuinely admit their original restricted formal
coefficients; no source, winding or endpoint balance is assumed.
-/
@[expose] public def compare (quarter : Quadrant) : Meaning quarter :=
  (Realized.Canonical.canonical.preparations.get quarter).partition_output_equivalent_ofObservations 1 division
    (cell) (fun _ => rfl) (pieces.get quarter)
    (Realized.Canonical.canonical.programs quarter) (Realized.Canonical.canonical.admitted quarter)
    (programs quarter) (admitted quarter) (words quarter) (words_original quarter)
    (heads quarter) (heads_original quarter) (Realized.Canonical.canonicalHeads quarter) (outputs quarter)
    (vectorOfFn_apply _ quarter) (outputs_original quarter)
    (Readings.canonicalGeometries quarter) (geometries quarter)
    (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter)

/-- Retain the four completed actual source-partition controllers before any curved-corner occurrence request. -/
@[expose] public def meanings : DependentVector Meaning := .ofFn compare

/-- A nonradial actual corner keeps the original saved radial source head and corresponding ordered half-word. -/
private def CornerMeaning (quarter : Quadrant) (side : Fin 2) := NamedEquivalent
  ((Readings.outputs.get quarter) side.succ).name (outputs (sector quarter side.succ)).name

/-- Both saved wholefold controllers identify each actual curved corner with its true ordered source halves. -/
private def cornerMeanings : DependentVector (fun quarter : Quadrant => DependentVector (CornerMeaning quarter)) :=
  .ofFn fun quarter => .ofFn fun side =>
    (((Readings.meanings.get quarter).get side.succ).symm).trans (meanings.get (sector quarter side.succ))

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.Phase

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial

/-- The two actual half-source formal preparations have identical scalar coefficients in the original unit parameter.

Both original quarter curves and supplied formal derivative banks remain
separate. Their actual canonical coefficient readbacks and the same retained
physical interval derive the equality, without an endpoint or count premise.
-/
public theorem coefficient (first last : Quadrant) (index : Fin division.count) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    ((pieces.get first).get index).turningCoefficient 1 time =
      ((pieces.get last).get index).turningCoefficient 1 time := by
  let initial := (cell index).lower
  let terminal := (cell index).upper
  let mapped := initial + (terminal - initial) * time
  have inside := Box.coordinate_between (bounds index).1 (bounds index).2 ⟨lower, upper⟩
  have argument : initial + time * (terminal - initial) = mapped := by ring1
  rewrite [argument] at inside
  have chain (quarter : Quadrant) : ((pieces.get quarter).get index).turningCoefficient 1 time =
      (Realized.Canonical.canonical.preparations.get quarter).turningCoefficient 1 mapped *
        (⟨terminal - initial, 0⟩ : Canonical) := by
    rewrite [pieces_original]
    have actual := (Realized.Canonical.canonical.preparations.get quarter).turningCoefficient_restrict
      initial terminal 1 time
    rewrite [show (0 : Rational) + (1 - 0) * initial = initial by ring1,
      show (0 : Rational) + (1 - 0) * terminal = terminal by ring1] at actual
    exact actual
  exact (chain first).trans ((congrArg (fun value : Canonical => value * (⟨terminal - initial, 0⟩ : Canonical))
    ((Realized.Canonical.canonical.unit_coefficient first mapped inside.1 inside.2).trans
      (Realized.Canonical.canonical.unit_coefficient last mapped inside.1 inside.2).symm)).trans (chain last).symm)

/-- Actual nonradial corner incidence selects the initial phase half first and terminal phase half second. -/
@[expose] public def quarter (face : Quadrant) (index : Fin division.count) : Quadrant :=
  if index.val = 0 then sector face 1 else sector face 2

/-- The moving-phase word projects its original saved half programmes at the same ordered bounded cell. -/
@[expose] public def program (face : Quadrant) (index : Fin division.count) : RefinementProgram :=
  (programs (quarter face index)) index

/-- Every phase-half source genuinely admits the same original first canonical curve's restricted coefficient. -/
private theorem admitted (face : Quadrant) (index : Fin division.count) :
    (program face index).Admits (((pieces.get 0).get index).turningCoefficient 1) :=
  (Sources.admitted (quarter face index) index).congr
    (fun time lower upper => coefficient (quarter face index) 0 index time lower upper)

/-- Read the same completed original interval head; the phase view invokes no programme observer. -/
@[expose] public def head (face : Quadrant) (index : Fin division.count) := (heads (quarter face index)) index

/-- The phase-half head remains the completed head of its exact original saved programme. -/
private theorem head_original (face : Quadrant) (index : Fin division.count) :
    head face index = (program face index).output := heads_original (quarter face index) index

/-- Keep the true initial-half then terminal-half phase programme order once per original face sector. -/
public def words := vectorOfFn fun face : Quadrant => List.ofFn (program face)

/-- Each phase word retains that actual ordered programme-pointer list. -/
public theorem words_original (face : Quadrant) : words face = List.ofFn (program face) := vectorOfFn_apply _ face

/-- Complete only the four missing phase-half whole heads from their same saved original interval heads. -/
@[expose] public def outputs := vectorOfFn fun face : Quadrant => Sum.sumList (List.ofFn (head face))

/-- The saved whole phase-half output belongs to its unchanged actual original programme word. -/
private theorem outputs_original (face : Quadrant) : outputs face = RefinementProgram.outputSum (words face) :=
  (vectorOfFn_apply _ face).trans ((RefinementProgram.outputSum_ofFn_heads (program face) (head face)
    (head_original face)).trans (congrArg RefinementProgram.outputSum (words_original face).symm))

/-- Keep each genuinely missing whole phase-half geometry beside its original programme word. -/
private def geometries := vectorOfFn fun face : Quadrant => RefinementProgram.geometricSum (words face)

/-- The old first canonical head and actual selected phase-half word define this genuine source comparison. -/
private def CanonicalMeaning (face : Quadrant) := NamedEquivalent
  (Realized.Canonical.canonicalHeads 0).name (outputs face).name

/-- The same exhaustive partition and true cross-quarter coefficient laws compare the supplied complete observations. -/
private def compare (face : Quadrant) : CanonicalMeaning face :=
  (Realized.Canonical.canonical.preparations.get 0).partition_output_equivalent_ofObservations 1 division
    cell (fun _ => rfl) (pieces.get 0)
    (Realized.Canonical.canonical.programs 0) (Realized.Canonical.canonical.admitted 0)
    (program face) (admitted face) (words face) (words_original face) (head face) (head_original face)
    (Realized.Canonical.canonicalHeads 0) (outputs face) (vectorOfFn_apply _ 0) (outputs_original face)
    (Readings.canonicalGeometries 0) (geometries face) (vectorOfFn_apply _ 0) (vectorOfFn_apply _ face)

/-- Retain the four completed cross-quarter wholefold controllers before later phase/seam occurrence requests. -/
private def canonicalMeanings : DependentVector CanonicalMeaning := .ofFn compare

/-- The actual selected half word and original chronological three-window phase word remain distinct output owners. -/
@[expose] public def Meaning (face : Quadrant) :=
  NamedEquivalent (outputs face).name (Seams.Phase.Readings.outputs face).name

/-- Genuine canonical parameter and old window controllers identify the selected halves with the same moving phase.

The nonlinear old phase path and its chronological windows remain unchanged.
No rational inverse image of its intermediate angle is selected: the actual
whole-parameter controller is composed with the independently derived
canonical half partition, retaining all original programme and head owners.
-/
public def meanings : DependentVector Meaning := .ofFn fun face =>
  ((canonicalMeanings.get face).symm.trans (Seams.Phase.Readings.canonicalMeanings.get 0)).trans
    (Seams.Phase.Readings.meanings.get face)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Sources.Phase

namespace Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Incidence

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere.QuotientTrace.Sources.Radial
open Sources

/-- Every original reference-ray parameter stays in its actual whole or complementary canonical-half window. -/
public theorem bounds (side : Fin 3) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    initial side ≤ parameter side time ∧ parameter side time ≤ terminal side := by
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices side with rfl | rfl | rfl
  · exact ⟨lower, upper⟩
  · change (1 / 2 : Rational) ≤ 1 / (2 - time) ∧ 1 / (2 - time) ≤ 1
    constructor
    · apply (Field.le_div_iff_pos (clearing_positive 1 time lower upper)).mpr
      change (1 / 2 : Rational) * (2 - time) ≤ 1
      exact Arithmetic.le_of_sub_nonneg_direct
        ((Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2) lower).trans_eq (by
          calc
            (1 / 2 : Rational) * time = (1 / 2) * 2 - (1 / 2) * (2 - time) := by ring1
            _ = _ := congrArg (fun value : Rational => value - (1 / 2) * (2 - time))
              (by decide : (1 / 2 : Rational) * 2 = 1)))
    · apply (Field.div_le_iff_pos (clearing_positive 1 time lower upper)).mpr
      change (1 : Rational) ≤ 1 * (2 - time)
      exact Arithmetic.le_of_sub_nonneg_direct ((Arithmetic.sub_nonneg_direct upper).trans_eq (by ring1))
  · change (0 : Rational) ≤ time / (1 + time) ∧ time / (1 + time) ≤ 1 / 2
    constructor
    · exact Field.div_nonneg_direct lower (clearing_positive 2 time lower upper).le
    · apply (Field.div_le_iff_pos (clearing_positive 2 time lower upper)).mpr
      change time ≤ (1 / 2 : Rational) * (1 + time)
      exact Arithmetic.le_of_sub_nonneg_direct
        ((Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 2)
          (Arithmetic.sub_nonneg_direct upper)).trans_eq (by
          calc
            (1 / 2 : Rational) * (1 - time) = (1 / 2) * (1 + time) - ((1 / 2) * 2) * time := by ring1
            _ = (1 / 2) * (1 + time) - 1 * time :=
              congrArg (fun value : Rational => (1 / 2) * (1 + time) - value * time)
                (by decide : (1 / 2 : Rational) * 2 = 1)
            _ = _ := by ring1))

/-- The true reference maps retain both exact original endpoint parameters. -/
private theorem endpoints : ∀ side : Fin 3,
    parameter side 0 = initial side ∧ parameter side 1 = terminal side := by decide

/-- A bounded half index transports only its count into the actual original shared partition. -/
@[expose] public def halfIndex (index : Fin 2) : Fin division.count := Fin.cast division_count.symm index

/-- The original cached two cells retain their literal chronological half-quarter endpoints. -/
public theorem half_bounds : ∀ index : Fin 2,
    (cell (halfIndex index)).lower = (if index.val = 0 then 0 else 1 / 2) ∧
      (cell (halfIndex index)).upper = (if index.val = 0 then 1 / 2 else 1) := by decide

/-- The first nonradial reference corner selects the second half and the second selects the first. -/
@[expose] public def referenceIndex (side : Fin 2) : Fin division.count :=
  halfIndex (if side.val = 0 then 1 else 0)

/-- Both original reference endpoint parameters are the exact endpoints of their same retained source cell. -/
public theorem reference_bounds : ∀ side : Fin 2,
    (cell (referenceIndex side)).lower = initial side.succ ∧
      (cell (referenceIndex side)).upper = terminal side.succ := by decide

/-- The actual reference interpolation maps wholly into the same original selected half-source interval. -/
private theorem reference_inside (side : Fin 2) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (cell (referenceIndex side)).lower ≤ parameter side.succ time ∧
      parameter side.succ time ≤ (cell (referenceIndex side)).upper := by
  rewrite [(reference_bounds side).1, (reference_bounds side).2]
  exact bounds side.succ time lower upper

/-- Both actual formal reference tangent operands retain their genuine positive-scaled canonical window endpoints. -/
private theorem reference_endpoints (corner : Corner Octahedron.owner) :
    Corners.referenceLeft corner = (⟨clearing corner.position 0, 0⟩ : Canonical) *
      (Realized.Canonical.canonical.curves (sector (Cells.quadrant corner.face) corner.position)).point
        (initial corner.position) ∧
    Corners.referenceRight corner = (⟨clearing corner.position 1, 0⟩ : Canonical) *
      (Realized.Canonical.canonical.curves (sector (Cells.quadrant corner.face) corner.position)).point
        (terminal corner.position) := by
  have first := reference_point corner 0 (by decide) (by decide)
  have last := reference_point corner 1 (by decide) (by decide)
  rewrite [(Line.segment_endpoints _ _).1, (endpoints corner.position).1] at first
  rewrite [(Line.segment_endpoints _ _).2, (endpoints corner.position).2] at last
  exact ⟨first, last⟩

/-- The first nonradial corner's two scalar endpoints have their original half-scale phase. -/
private theorem first_phase_scalar : ∀ face : Quadrant,
    Basic.conj (Sector.base face * (⟨0, 1⟩ : Canonical)) *
      (Sector.base face * ⟨-1 / 2, 1 / 2⟩) =
        Corners.phaseFactor 1 * (⟨1 / 2, 0⟩ : Canonical) := by decide

/-- The last nonradial corner's two scalar endpoints have their original full-scale phase. -/
private theorem last_phase_scalar : ∀ face : Quadrant,
    Basic.conj (Sector.base face * (⟨1 / 2, -1 / 2⟩ : Canonical)) *
      (Sector.base face * ⟨1, 0⟩) = Corners.phaseFactor 2 * 1 := by
  have phase : Corners.phaseFactor 2 * 1 = (⟨1 / 2, 1 / 2⟩ : Canonical) := by
    change Curved.phase 1 * (⟨1 / 4, 0⟩ : Canonical) * 1 = _
    have terminal : Curved.phase 1 = (⟨2, 2⟩ : Canonical) := by decide
    rewrite [terminal]
    decide
  intro face
  rewrite [phase]
  exact (by decide : ∀ selected : Quadrant,
    Basic.conj (Sector.base selected * (⟨1 / 2, -1 / 2⟩ : Canonical)) *
      (Sector.base selected * ⟨1, 0⟩) = ⟨1 / 2, 1 / 2⟩) face

/-- The phase complement retains its true initial or terminal factor before endpoint normalization.

The first nonradial corner has the initial conjugate phase with a positive
half scale; the second retains the terminal phase with its true quarter
clearing. The same selected source curves and original half intervals
supply both operands, and no endpoint or source equality is assumed.
-/
public theorem phase_factor (face : Quadrant) (index : Fin 2) :
    Basic.conj ((Realized.Canonical.canonical.curves (Phase.quarter face (halfIndex index))).point
        (cell (halfIndex index)).lower) *
      (Realized.Canonical.canonical.curves (Phase.quarter face (halfIndex index))).point
        (cell (halfIndex index)).upper =
      Corners.phaseFactor index.succ * (if index.val = 0 then (⟨1 / 2, 0⟩ : Canonical) else 1) := by
  have choices : ∀ index : Fin 2, index = 0 ∨ index = 1 := by decide
  rcases choices index with rfl | rfl
  · rewrite [(half_bounds 0).1, (half_bounds 0).2]
    change Basic.conj ((Realized.Canonical.canonical.curves (sector face 1)).point 0) *
      (Realized.Canonical.canonical.curves (sector face 1)).point (1 / 2) =
        Corners.phaseFactor 1 * (⟨1 / 2, 0⟩ : Canonical)
    have first := canonical_point face 1 0
    have last := canonical_point face 1 (1 / 2)
    exact (congrArg₂ (fun a b : Canonical => Basic.conj a * b) first last).trans (first_phase_scalar face)
  · rewrite [(half_bounds 1).1, (half_bounds 1).2]
    change Basic.conj ((Realized.Canonical.canonical.curves (sector face 2)).point (1 / 2)) *
      (Realized.Canonical.canonical.curves (sector face 2)).point 1 = Corners.phaseFactor 2 * 1
    have first := canonical_point face 2 (1 / 2)
    have last := canonical_point face 2 1
    exact (congrArg₂ (fun a b : Canonical => Basic.conj a * b) first last).trans (last_phase_scalar face)

end Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans.Radial.Readings.ReferenceHalves.Incidence
