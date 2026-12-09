module

import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover
import Purelib.Geometry.Plane.Metric.Field.Conformal
import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Space.Sphere.Stereographic.Curvature
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Data.Rat.Sign.Jump
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Rational.Pair.Path.Affine
import Purelib.Polynomial.Clearance.Pair.Operations
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Metric.Connection.Scaled.FrameChange.Curve
import Purelib.Geometry.Plane.Metric.Field
import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Path.Trace
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Dependent.Parallel
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.RationalFunctions.Curve.Turning.Map.Differential
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Polynomial.Dense.Derivative
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Integration.Program.Gaussian.Rational.Affine
import Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.RationalFunctions.Curve.Canonical.Circle.Quarter
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Sphere.Stereographic.Transition.Frame
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Plane.Turn.Differential
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.RationalFunctions.Curve.Scale
import Purelib.Approximation.Gaussian.Coherent.Additive
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
import Purelib.RationalFunctions.Curve.Differential
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Geometry.Surfaces.Triangulation.Turning.Vertex
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.RationalFunctions.Curve.Turning.Clearance
import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Plane.Metric.Isometry
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Dense.Evaluation
import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Space.Sphere.Stereographic
import Purelib.Geometry.Plane.Metric.Field.DeterminantFactor.Frame
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Polynomial.Dense.Rational.Pair.Path.Differential
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.RationalFunctions.Curve.Turning.Scale
import Purelib.Integration.Program.Gaussian.Admission.Reversal
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Geometry.Space.Sphere.Stereographic.Transition

public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Meridians

/-!
# Reference Seams Strips on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.EquatorialStrips

open Purelib.Data
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam CommonParameter)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Geometry.Rational
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- Read the same original physical point in its original Gaussian carrier. -/
private abbrev coordinate (value : Point Rational) : Canonical := ⟨value.x, value.y⟩

/-- Select the original retained equatorial seam without reconstructing either frame. -/
public abbrev seam (quarter : Quadrant) := bank.seams.get (equatorialCell quarter)

/-- Read the actual original outgoing source vector at its original corner occurrence. -/
@[expose] public def sourceAxis (quarter : Quadrant) : Point Rational :=
  let occurrence := Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false
  (Reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position

/-- Read the actual opposite outgoing target vector used by the same cached seam frame. -/
@[expose] public def imageAxis (quarter : Quadrant) : Point Rational :=
  let occurrence := Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false
  opposite ((Reference.realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)

/-- The source axis is the same original chord velocity at its actual primary face. -/
private theorem source_axis (quarter : Quadrant) : sourceAxis quarter =
    (⟨((Curved.chordDifferentials.get quarter).tangent 0).re,
      ((Curved.chordDifferentials.get quarter).tangent 0).im⟩ : Point Rational) := by
  dsimp only [sourceAxis]
  rewrite [source_corner, chord_vector, Cells.quadrant_primary]
  rfl

/-- The opposite target axis is the same retained reflected chord with its original sign. -/
private theorem image_axis (quarter : Quadrant) : imageAxis quarter =
    opposite (⟨((Curved.chordDifferentials.get (Quadrant.reflected quarter)).tangent 0).re,
      ((Curved.chordDifferentials.get (Quadrant.reflected quarter)).tangent 0).im⟩ : Point Rational) := by
  dsimp only [imageAxis]
  rewrite [target_corner, chord_vector, Cells.quadrant_opposite]
  rfl

/-- Every supplied reference input retains the actual original unit form. -/
private theorem input_form (face : Fin 8) : (Reference.inputs face).form = Reference.form := by
  dsimp only [Reference.inputs]
  rewrite [vectorOfFn_apply]
  rfl

/-- The original common reference map has its retained unit factor. -/
private theorem reference_factor (face : Fin 8) : (Reference.common.maps.get face).factor = 1 :=
  CommonParameter.ofConstant_factor _ Reference.parameters face

/-- A supplied unit-form frame reads its genuine axis coordinates and retained unit factor. -/
private theorem unit_frame_matrix {form : Gram Rational}
    {change : Pair.ParameterMap Rational form.determinant 1} {axis : Point Rational}
    (frame : Gram.Frame form change axis) (matrix : form.matrix = ⟨1, 0, 0, 1⟩)
    (factor : change.factor = 1) : frame.map.matrix = ⟨axis.x, axis.y, -axis.y, axis.x⟩ := by
  rewrite [frame.map_eq]
  apply Matrix.ext <;> dsimp only [Gram.Frame.coordinateMatrix]
  all_goals simp only [-eq_self, -iff_self, matrix, factor]; ring1

/-- The original source frame is the genuine chord-coordinate matrix of that same cached axis. -/
public theorem source_matrix (quarter : Quadrant) : (seam quarter).source.map.matrix =
    ⟨(sourceAxis quarter).x, (sourceAxis quarter).y, -(sourceAxis quarter).y, (sourceAxis quarter).x⟩ :=
  unit_frame_matrix (seam quarter).source
    (congrArg Gram.matrix (input_form _)) (reference_factor _)

/-- The original target opposite frame retains its genuine chord-coordinate matrix. -/
private theorem image_matrix (quarter : Quadrant) : (seam quarter).target.map.matrix =
    ⟨(imageAxis quarter).x, (imageAxis quarter).y, -(imageAxis quarter).y, (imageAxis quarter).x⟩ :=
  unit_frame_matrix (seam quarter).target
    (congrArg Gram.matrix (input_form _)) (reference_factor _)

/-- The actual two chord axes have their genuine original quadrance two. -/
private theorem axis_norms (quarter : Quadrant) :
    (coordinate (sourceAxis quarter)).normSq = 2 ∧ (coordinate (imageAxis quarter)).normSq = 2 := by
  rewrite [source_axis, image_axis, Curved.chord_tangent, Curved.chord_tangent]
  have axes : ∀ q : Quadrant, (Sector.base q * (⟨-1, 1⟩ : Canonical)).normSq = 2 := by decide
  exact ⟨axes quarter, (show _ = _ from (by
    change (-((Sector.base (Quadrant.reflected quarter) * (⟨-1, 1⟩ : Canonical)))).normSq = 2
    rewrite [Canonical.normSq_neg]
    exact axes _))⟩

/-- Compute each genuinely missing source reference coordinate once from its original cached chord frame. -/
private def sourceReferenceVectors := vectorOfFn fun quarter : Quadrant =>
  transform (seam quarter).source.map.matrix (sourceAxis quarter)

/-- Compute each genuinely missing target reference coordinate once from its original opposite chord frame. -/
private def imageReferenceVectors := vectorOfFn fun quarter : Quadrant =>
  transform (seam quarter).target.map.matrix (imageAxis quarter)

/-- Read the same retained source reference coordinate without repeating its matrix-vector arithmetic. -/
public def sourceVector (quarter : Quadrant) : Point Rational := sourceReferenceVectors quarter

/-- Read the same retained target reference coordinate from its original missing-data cache. -/
public def imageVector (quarter : Quadrant) : Point Rational := imageReferenceVectors quarter

/-- Both actual chord-frame reference vectors are derived from their retained original quadrance. -/
public theorem vectors (quarter : Quadrant) : sourceVector quarter = ⟨2, 0⟩ ∧ imageVector quarter = ⟨2, 0⟩ := by
  have source := (axis_norms quarter).1
  have image := (axis_norms quarter).2
  constructor
  · rewrite [sourceVector, sourceReferenceVectors, vectorOfFn_apply, source_matrix]
    apply Point.ext <;> dsimp only [transform]
    · exact source
    · ring1
  · rewrite [imageVector, imageReferenceVectors, vectorOfFn_apply, image_matrix]
    apply Point.ext <;> dsimp only [transform]
    · exact image
    · ring1

/-- The original moving chord phase has its actual unit real-coordinate floor on the closed interval. -/
private theorem phase_lower (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (1 : Rational) ≤ (Curved.phase time).re := by
  have paid := Arithmetic.add_le_add_direct inside.1
    (Arithmetic.mul_nonneg_direct inside.1 (Arithmetic.sub_nonneg_direct inside.2))
  have translated := Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational)) paid
  exact (show (1 : Rational) = 1 + (0 + 0) by decide).trans_le
    (translated.trans_eq (by dsimp only [Curved.phase]; ring1))

/-- The original circle tangent clearing has a genuine positive value at every time. -/
private def circleScale (time : Rational) : Rational := (time ^ 2 + 1) * (time ^ 2 + 1)

/-- On the retained closed quarter, the same original circle clearing lies between one and four. -/
private theorem circle_scale (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    1 ≤ circleScale time ∧ circleScale time ≤ 4 := by
  have floor : (1 : Rational) ≤ time ^ 2 + 1 :=
    (Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct time) 1).trans_eq (by ring1)
  have ceiling : time ^ 2 + 1 ≤ (2 : Rational) := by
    have paid := Arithmetic.pow_le_pow_direct inside.1 inside.2 2
    exact (Arithmetic.add_le_add_right_direct paid 1).trans_eq (by decide)
  constructor
  · exact (show (1 : Rational) = 1 * 1 by decide).trans_le
      (Arithmetic.mul_le_mul_direct floor floor (by decide) ((by decide : (0 : Rational) ≤ 1).trans floor))
  · exact (Arithmetic.mul_le_mul_direct ceiling ceiling ((by decide : (0 : Rational) ≤ 1).trans floor)
      (by decide : (0 : Rational) ≤ 2)).trans_eq (by decide)

/-- Original constant frame action reads the same complex multiplier on every actual vector. -/
private theorem chord_action (axis : Point Rational) (matrix : Matrix Rational)
    (original : matrix = ⟨axis.x, axis.y, -axis.y, axis.x⟩) (value : Canonical) :
    coordinate (transform matrix (⟨value.re, value.im⟩ : Point Rational)) =
      (coordinate axis).conj * value := by
  rewrite [original]
  apply Canonical.ext <;> dsimp only [coordinate, transform, Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1

/-- Each true supplied curved tangent has the original phase in its own cached chord frame. -/
private theorem chord_velocity_product (quarter : Quadrant) (time : Rational) :
    ((coordinate (sourceAxis quarter)).conj * (Ordinary.curves quarter).point time) *
        (⟨circleScale time, 0⟩ : Canonical) = (⟨2, 0⟩ : Canonical) * Curved.phase time := by
  have actual := Curved.tangent_product quarter time
  rewrite [← Ordinary.point_original] at actual
  have axis : coordinate (sourceAxis quarter) = (Curved.chordDifferentials.get quarter).tangent time := by
    rewrite [source_axis, Curved.chord_tangent, Curved.chord_tangent]
    rfl
  have norm : (coordinate (sourceAxis quarter)).conj *
      (Curved.chordDifferentials.get quarter).tangent time = (⟨2, 0⟩ : Canonical) := by
    rewrite [← axis]
    have self (value : Canonical) : value.conj * value = (⟨value.normSq, 0⟩ : Canonical) := by
      apply Canonical.ext <;> dsimp only [Canonical.conj, Canonical.normSq]
      all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1
    rewrite [self, (axis_norms quarter).1]
    rfl
  calc
    _ = (coordinate (sourceAxis quarter)).conj *
        ((Ordinary.curves quarter).point time * (⟨circleScale time, 0⟩ : Canonical)) :=
      Gaussian.Basic.mul_assoc _ _ _
    _ = (coordinate (sourceAxis quarter)).conj *
        ((Curved.chordDifferentials.get quarter).tangent time * Curved.phase time) :=
      congrArg (fun value : Canonical => (coordinate (sourceAxis quarter)).conj * value) actual
    _ = ((coordinate (sourceAxis quarter)).conj *
        (Curved.chordDifferentials.get quarter).tangent time) * Curved.phase time :=
      (Gaussian.Basic.mul_assoc _ _ _).symm
    _ = _ := congrArg (fun value : Canonical => value * Curved.phase time) norm

/-- A supplied retained edge is transformed by the actual constant coordinate matrix, keeping its endpoints. -/
public def frameEdge (matrix : Matrix Rational) (edge : PolynomialEdge) : PolynomialEdge :=
  ⟨DensePolynomial.scale matrix.a edge.realPart + DensePolynomial.scale matrix.b edge.imagPart,
    DensePolynomial.scale matrix.c edge.realPart + DensePolynomial.scale matrix.d edge.imagPart,
    edge.start, edge.stop⟩

/-- The genuinely missing transformed coefficient tables read the same original frame action. -/
private theorem frame_edge_value (matrix : Matrix Rational) (edge : PolynomialEdge) (time : Rational) :
    Path.value (frameEdge matrix edge) 1 time =
      (⟨(transform matrix (⟨(Path.value edge 1 time).re, (Path.value edge 1 time).im⟩ : Point Rational)).x,
        (transform matrix (⟨(Path.value edge 1 time).re,
          (Path.value edge 1 time).im⟩ : Point Rational)).y⟩ : Pair Rational 1) := by
  apply Pair.ext <;> dsimp only [Path.value, frameEdge, transform]
  all_goals rewrite [DensePolynomial.eval_add, DensePolynomial.eval_scale, DensePolynomial.eval_scale]; rfl

/-- The new source coordinate edge uses actual affine time reflection of the old velocity coefficient tables. -/
public def sourceEdges := vectorOfFn fun quarter : Quadrant =>
  frameEdge (seam quarter).source.map.matrix ((Ordinary.Scans.views quarter).edge.affine 1 (-1) 0 1)

/-- The new image coordinate edge keeps the saved Möbius-time curve and the original opposite target frame. -/
public def imageEdges := vectorOfFn fun quarter : Quadrant =>
  frameEdge (seam quarter).target.map.matrix
    (frameEdge (Matrix.scalarScale (-1) Matrix.identity) (CommonTime.preparations.get quarter).edge)

/-- The supplied source tables read the real reflected old velocity in its cached original chord frame. -/
private theorem source_edge_value (quarter : Quadrant) (time : Rational) :
    Path.value (sourceEdges quarter) 1 time =
      Pair.scale (CommonTime.sourceScale quarter (1 - time))
        (⟨((coordinate (sourceAxis quarter)).conj * (Ordinary.curves quarter).point (1 - time)).re,
          ((coordinate (sourceAxis quarter)).conj *
            (Ordinary.curves quarter).point (1 - time)).im⟩ : Pair Rational 1) := by
  dsimp only [sourceEdges]
  rewrite [vectorOfFn_apply, frame_edge_value, Winding.affine_value]
  have time_eq : (1 : Rational) + -1 * time = 1 - time := by ring1
  rewrite [time_eq, CommonTime.source_value, source_matrix]
  apply Pair.ext <;> dsimp only [transform, Pair.scale, coordinate, Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1

/-- The supplied image tables retain the genuine negative target velocity in its original opposite chord frame. -/
private theorem image_edge_value (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Path.value (imageEdges quarter) 1 time =
      Pair.scale (CommonTime.imageScale quarter time)
        (⟨((coordinate (imageAxis quarter)).conj * -((CommonTime.horizontals.get quarter).curve.point time)).re,
          ((coordinate (imageAxis quarter)).conj *
            -((CommonTime.horizontals.get quarter).curve.point time)).im⟩ : Pair Rational 1) := by
  dsimp only [imageEdges]
  rewrite [vectorOfFn_apply, frame_edge_value, frame_edge_value, CommonTime.image_value quarter time lower,
    image_matrix]
  apply Pair.ext <;> dsimp only [transform, Pair.scale, Matrix.scalarScale, Matrix.identity,
    coordinate, Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
    Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]; ring1

/-- The actual opposite target axis is the negative of the same retained reflected outgoing source axis. -/
private theorem opposite_axis (quarter : Quadrant) : coordinate (imageAxis quarter) =
    -coordinate (sourceAxis (Quadrant.reflected quarter)) := by
  rewrite [image_axis, source_axis]
  rfl

/-- Both original target signs cancel in the actual opposite-frame chord phase product. -/
private theorem image_chord_product (quarter : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    ((coordinate (imageAxis quarter)).conj * -((CommonTime.horizontals.get quarter).curve.point time)) *
        (⟨circleScale (Circle.reverseQuarter time), 0⟩ : Canonical) =
      (⟨2, 0⟩ : Canonical) * Curved.phase (Circle.reverseQuarter time) := by
  have actual := chord_velocity_product (Quadrant.reflected quarter) (Circle.reverseQuarter time)
  rewrite [opposite_axis, CommonTime.position quarter time lower, ← Ordinary.point_original]
  apply Eq.trans _ actual
  apply Canonical.ext <;> dsimp only [Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
    Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]; ring1

/-- The true retained clearing and chord product derive a positive half-unit selected coordinate. -/
private theorem coordinate_lower (coordinate scale circle phase : Rational)
    (scaleFloor : 1 ≤ scale) (circleFloor : 1 ≤ circle) (circleCeiling : circle ≤ 4)
    (phaseFloor : 1 ≤ phase) (product : coordinate * circle = scale * (2 * phase)) :
    (1 / 2 : Rational) ≤ coordinate := by
  have circlePositive : 0 < circle := (by decide : (0 : Rational) < 1).trans_le circleFloor
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := circle) _ circlePositive
  have left := Arithmetic.mul_le_mul_of_nonneg_left_direct circleCeiling (by decide : (0 : Rational) ≤ 1 / 2)
  have right := Arithmetic.mul_le_mul_direct scaleFloor phaseFloor (by decide : (0 : Rational) ≤ 1)
    ((by decide : (0 : Rational) ≤ 1).trans scaleFloor)
  have doubled := Arithmetic.mul_le_mul_of_nonneg_left_direct right (by decide : (0 : Rational) ≤ 2)
  exact (left.trans_eq (by decide)).trans
    ((show (2 : Rational) = 2 * (1 * 1) by decide).trans_le
      (doubled.trans_eq (by rewrite [product]; ring1)))

/-- A real constant multiplier has its literal original complex real-coordinate product. -/
private theorem mul_real_re (value : Canonical) (scalar : Rational) :
    (value * (⟨scalar, 0⟩ : Canonical)).re = value.re * scalar := by
  simp only [Gaussian.Basic.mul_re]
  ring1

/-- The derived chord quadrance multiplies the actual phase's real coordinate by two. -/
private theorem twice_re (value : Canonical) : ((⟨2, 0⟩ : Canonical) * value).re = 2 * value.re := by
  simp only [Gaussian.Basic.mul_re]
  ring1

/-- The source edge's real coordinate has a genuine positive lower bound on its original reflected quarter. -/
private theorem source_edge_lower (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (1 / 2 : Rational) ≤ (Path.value (sourceEdges quarter) 1 time).re := by
  have reflected : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
    ⟨Arithmetic.sub_nonneg_direct inside.2, by
      exact (Arithmetic.add_le_add_direct (Basic.le_refl (1 : Rational))
        (Arithmetic.neg_le_neg_direct inside.1)).trans_eq (by ring1)⟩
  have product := congrArg Canonical.re (chord_velocity_product quarter (1 - time))
  rewrite [mul_real_re, twice_re] at product
  apply coordinate_lower _ _ _ _ (CommonTime.velocity_denominator_lower quarter (1 - time))
    (circle_scale _ reflected).1 (circle_scale _ reflected).2 (phase_lower _ reflected)
  rewrite [source_edge_value]
  change CommonTime.sourceScale quarter (1 - time) * _ * circleScale (1 - time) = _
  calc
    _ = CommonTime.sourceScale quarter (1 - time) *
        (((coordinate (sourceAxis quarter)).conj * (Ordinary.curves quarter).point (1 - time)).re *
          circleScale (1 - time)) := by ring1
    _ = _ := by
      rewrite [product]
      rfl

/-- The image edge's real coordinate has the same genuine floor on the saved nonlinear quarter. -/
private theorem image_edge_lower (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    (1 / 2 : Rational) ≤ (Path.value (imageEdges quarter) 1 time).re := by
  have reflected := Circle.reverseQuarter_bounds time inside.1 inside.2
  have product := congrArg Canonical.re (image_chord_product quarter time inside.1)
  rewrite [mul_real_re, twice_re] at product
  apply coordinate_lower _ _ _ _ (CommonTime.denominator_lower quarter time inside.1)
    (circle_scale _ reflected).1 (circle_scale _ reflected).2 (phase_lower _ reflected)
  rewrite [image_edge_value quarter time inside.1]
  change CommonTime.imageScale quarter time * _ * circleScale (Circle.reverseQuarter time) = _
  calc
    _ = CommonTime.imageScale quarter time *
        (((coordinate (imageAxis quarter)).conj * -((CommonTime.horizontals.get quarter).curve.point time)).re *
          circleScale (Circle.reverseQuarter time)) := by ring1
    _ = _ := by
      rewrite [product]
      rfl

/-- The coefficient matrix is full complex multiplication in the same unit quadratic parameter.

Its multiplier is the actual saved chord-coordinate polynomial vector divided
by the original chord quadrance two. No quotient-domain extension is asserted.
-/
@[expose] public def coefficientMatrix (edge : PolynomialEdge) (time : Rational) : Matrix Rational :=
  ⟨edge.realPart.eval time / 2, -(edge.imagPart.eval time / 2),
    edge.imagPart.eval time / 2, edge.realPart.eval time / 2⟩

/-- Full coefficient multiplication sends the derived chord reference coordinate to the original polynomial vector. -/
private theorem coefficient_action (edge : PolynomialEdge) (time : Rational) :
    transform (coefficientMatrix edge time) (⟨2, 0⟩ : Point Rational) =
      (⟨(Path.value edge 1 time).re, (Path.value edge 1 time).im⟩ : Point Rational) := by
  apply Point.ext <;> dsimp only [transform, coefficientMatrix, Path.value]
  all_goals
    calc
      _ = _ / 2 + _ / 2 := by ring1
      _ = _ := Fraction.Field.two_halves _

/-- Build the genuinely missing full polynomial matrix of the same retained cleared coefficient vector. -/
public def coefficientTables (edge : PolynomialEdge) : Matrix (Sparse Rational 2) :=
  let real := Sparse.mul (Sparse.constant (1 / 2)) (Sparse.ofDense (1 : Fin 2) edge.realPart)
  let imaginary := Sparse.mul (Sparse.constant (1 / 2)) (Sparse.ofDense (1 : Fin 2) edge.imagPart)
  ⟨real, Sparse.neg imaginary, imaginary, real⟩

/-- The actual polynomial matrix tables read the same full retained coefficient multiplication. -/
private theorem coefficient_tables_value (edge : PolynomialEdge) (point : Canonical) :
    Matrix.map (fun table : Sparse Rational 2 => table.eval
      (Point.environment (⟨point.re, point.im⟩ : Point Rational))) (coefficientTables edge) =
        coefficientMatrix edge point.im := by
  apply Matrix.ext <;> dsimp only [Matrix.map, coefficientTables, coefficientMatrix]
  all_goals
    repeat first
      | rewrite [Sparse.eval_neg]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.ofDense_eval]
    rewrite [Point.environment_one]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Construct the endpoint interpolation directly from the original base and edge polynomials. -/
@[expose] public def coefficients (edge : PolynomialEdge) (base : Point Rational) : VectorData (Sparse Rational 2) 2 :=
  let time := Sparse.atom (0 : Fin 2)
  let complement := Sparse.sub (Sparse.constant 1) time
  .cons (Sparse.add (Sparse.mul complement (Sparse.constant base.x))
      (Sparse.mul time (Sparse.ofDense (1 : Fin 2) edge.realPart)))
    (.cons (Sparse.add (Sparse.mul complement (Sparse.constant base.y))
      (Sparse.mul time (Sparse.ofDense (1 : Fin 2) edge.imagPart))) .nil)

/-- The compact coefficient tables read the actual base-to-edge interpolation. -/
private theorem coefficients_value (edge : PolynomialEdge) (base : Point Rational) (point : Canonical) :
    Grid.image (coefficients edge base 0) (coefficients edge base 1) point =
      (⟨(1 - point.re) * base.x + point.re * edge.realPart.eval point.im,
        (1 - point.re) * base.y + point.re * edge.imagPart.eval point.im⟩ : Point Rational) := by
  apply Point.ext
  all_goals
    dsimp only [Grid.image, coefficients, Purelib.Data.Vector.get]
    repeat first
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_constant]
      | rewrite [Sparse.eval_atom]
      | rewrite [Sparse.ofDense_eval]
    rewrite [Point.environment_zero, Point.environment_one]
    rfl

/-- The compact interpolation realizes the original full matrix action on the retained chord vector. -/
private theorem coefficients_realization (edge : PolynomialEdge) (base : Point Rational)
    (original : base = ⟨2, 0⟩) :
    Strip.Realization (coefficientMatrix edge) base (coefficients edge base) := by
  intro point
  apply (coefficients_value edge base point).trans
  rewrite [original]
  have action := coefficient_action edge point.im
  have real := congrArg Point.x action
  have imaginary := congrArg Point.y action
  apply Point.ext <;> dsimp only [transform, Matrix.identityInterpolation, Matrix.add,
    Matrix.scalarScale, Matrix.identity]
  · have normalized : (coefficientMatrix edge point.im).a * 2 +
        (coefficientMatrix edge point.im).b * 0 = _ := real
    calc
      _ = (1 - point.re) * 2 + point.re *
          ((coefficientMatrix edge point.im).a * 2 + (coefficientMatrix edge point.im).b * 0) :=
        congrArg (fun value : Rational => (1 - point.re) * 2 + point.re * value) normalized.symm
      _ = _ := by ring1
  · have normalized : (coefficientMatrix edge point.im).c * 2 +
        (coefficientMatrix edge point.im).d * 0 = _ := imaginary
    calc
      _ = (1 - point.re) * 0 + point.re *
          ((coefficientMatrix edge point.im).c * 2 + (coefficientMatrix edge point.im).d * 0) :=
        congrArg (fun value : Rational => (1 - point.re) * 0 + point.re * value) normalized.symm
      _ = _ := by ring1

/-- Retain the missing polynomial interpolation of each original source chord-coordinate edge. -/
public def sourceCoordinates := vectorOfFn fun quarter : Quadrant =>
  coefficients (sourceEdges quarter) (sourceVector quarter)

/-- Retain the missing polynomial interpolation of each actual common-time opposite-frame edge. -/
public def imageCoordinates := vectorOfFn fun quarter : Quadrant =>
  coefficients (imageEdges quarter) (imageVector quarter)

/-- The genuine missing source similarity family uses the same retained transformed coefficient tables. -/
public def sourceMatrices (quarter : Quadrant) (time : Rational) := coefficientMatrix (sourceEdges quarter) time

/-- The genuine missing target similarity family uses the saved nonlinear parameter coefficient tables. -/
@[expose] public def imageMatrices (quarter : Quadrant) (time : Rational) := coefficientMatrix (imageEdges quarter) time

/-- Each new source table realizes the actual full polynomial matrix interpolation. -/
private theorem source_realization (quarter : Quadrant) :
    Strip.Realization (sourceMatrices quarter) (sourceVector quarter) (sourceCoordinates quarter) := by
  dsimp only [sourceCoordinates]
  rewrite [vectorOfFn_apply]
  exact coefficients_realization _ _ (vectors quarter).1

/-- Each new image table realizes the same retained nonlinear-time full coefficient multiplication. -/
private theorem image_realization (quarter : Quadrant) :
    Strip.Realization (imageMatrices quarter) (imageVector quarter) (imageCoordinates quarter) := by
  dsimp only [imageCoordinates]
  rewrite [vectorOfFn_apply]
  exact coefficients_realization _ _ (vectors quarter).2

/-- A true positive interpolation retains the smaller endpoint floor over the whole closed parameter interval. -/
private theorem interpolation_lower (coordinate time : Rational) (nonnegative : 0 ≤ time)
    (upper : time ≤ 1) (bounded : (1 / 2 : Rational) ≤ coordinate) :
    (1 / 2 : Rational) ≤ (1 - time) * 2 + time * coordinate := by
  have complement := Arithmetic.sub_nonneg_direct upper
  have first := Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 / 2 : Rational) ≤ 2) complement
  have last := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded nonnegative
  exact (show (1 / 2 : Rational) = (1 - time) * (1 / 2) + time * (1 / 2) by ring1).trans_le
    (Arithmetic.add_le_add_direct first last)

/-- The entire source interpolation has a genuine positive real-coordinate floor. -/
public theorem source_lower (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (1 / 2 : Rational) ≤ (Grid.image (sourceCoordinates quarter 0) (sourceCoordinates quarter 1) point).x := by
  dsimp only [sourceCoordinates]
  rewrite [vectorOfFn_apply, coefficients_value _ _, (vectors quarter).1]
  exact interpolation_lower _ point.re inside.1 inside.2.1 (source_edge_lower quarter point.im inside.2.2)

/-- The entire target interpolation has the same actual positive real-coordinate floor. -/
private theorem image_lower (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (1 / 2 : Rational) ≤ (Grid.image (imageCoordinates quarter 0) (imageCoordinates quarter 1) point).x := by
  dsimp only [imageCoordinates]
  rewrite [vectorOfFn_apply, coefficients_value _ _, (vectors quarter).2]
  exact interpolation_lower _ point.re inside.1 inside.2.1 (image_edge_lower quarter point.im inside.2.2)

/-- The actual initial reference coordinates select the real pivot in both genuine polynomial grids. -/
public theorem pivots (quarter : Quadrant) :
    Point.Vector.Pivot.axis
      (Grid.image (sourceCoordinates quarter 0) (sourceCoordinates quarter 1) (Grid.vertices Box.unit 0)) = false ∧
    Point.Vector.Pivot.axis
      (Grid.image (imageCoordinates quarter 0) (imageCoordinates quarter 1) (Grid.vertices Box.unit 0)) = false := by
  have origin : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have scalar (value endpoint : Rational) : (1 - 0) * value + 0 * endpoint = value := by ring1
  constructor
  · dsimp only [sourceCoordinates]
    rewrite [vectorOfFn_apply, origin, coefficients_value _ _, (vectors quarter).1]
    change Point.Vector.Pivot.axis (⟨(1 - 0) * 2 + 0 * _, (1 - 0) * 0 + 0 * _⟩ : Point Rational) = false
    rewrite [scalar, scalar]
    have size := Point.Vector.Pivot.normSq_le_twice_selected (⟨2, 0⟩ : Point Rational)
    cases actual : Point.Vector.Pivot.axis (⟨2, 0⟩ : Point Rational) with
    | false => rfl
    | true =>
      rewrite [actual] at size
      exact False.elim ((by decide : ¬ ((2 : Rational) ^ 2 + 0 ^ 2 ≤ 2 * 0 ^ 2)) size)
  · dsimp only [imageCoordinates]
    rewrite [vectorOfFn_apply, origin, coefficients_value _ _, (vectors quarter).2]
    change Point.Vector.Pivot.axis (⟨(1 - 0) * 2 + 0 * _, (1 - 0) * 0 + 0 * _⟩ : Point Rational) = false
    rewrite [scalar, scalar]
    have size := Point.Vector.Pivot.normSq_le_twice_selected (⟨2, 0⟩ : Point Rational)
    cases actual : Point.Vector.Pivot.axis (⟨2, 0⟩ : Point Rational) with
    | false => rfl
    | true =>
      rewrite [actual] at size
      exact False.elim ((by decide : ¬ ((2 : Rational) ^ 2 + 0 ^ 2 ≤ 2 * 0 ^ 2)) size)

/-- A unit-parameter polynomial edge joining the two supplied original image points. -/
private def interpolationLine (first last : Point Rational) : PolynomialEdge :=
  ⟨Substitution.Affine.linear first.x (last.x - first.x),
    Substitution.Affine.linear first.y (last.y - first.y), 0, 1⟩

/-- The diagonal of the original base-to-edge interpolation, retaining the supplied dense edge tables. -/
private def interpolationDiagonal (edge : PolynomialEdge) (base : Point Rational) : PolynomialEdge :=
  ⟨Substitution.Affine.linear base.x (-base.x) + DensePolynomial.shift 1 edge.realPart,
    Substitution.Affine.linear base.y (-base.y) + DensePolynomial.shift 1 edge.imagPart, 0, 1⟩

/-- The five actual unit-square interpolation restrictions and the cached reverse diagonal. -/
public def interpolationPaths (edge : PolynomialEdge) (base : Point Rational) : Paths Quadrilateral.disk :=
  let initial : Point Rational := ⟨edge.realPart.eval 0, edge.imagPart.eval 0⟩
  let terminal : Point Rational := ⟨edge.realPart.eval 1, edge.imagPart.eval 1⟩
  let diagonal := interpolationDiagonal edge base
  .cons (interpolationLine terminal base)
    (.cons (interpolationLine base base)
      (.cons (interpolationLine base initial)
        (.cons (edge.restrict 0 1) (.cons diagonal (.cons (diagonal.affine 1 (-1) 0 1) .nil)))))

/-- A retained linear edge reads the original affine image between its supplied endpoints. -/
private theorem interpolation_line_value (first last : Point Rational) (time : Rational) :
    Path.value (interpolationLine first last) 1 time =
      (⟨(1 - time) * first.x + time * last.x,
        (1 - time) * first.y + time * last.y⟩ : Pair Rational 1) := by
  apply Pair.ext <;> dsimp only [Path.value, interpolationLine]
  all_goals rewrite [Substitution.Affine.linear_eval]; ring1

/-- The retained diagonal reads the original interpolation at the same two unit parameters. -/
private theorem interpolation_diagonal_value (edge : PolynomialEdge) (base : Point Rational) (time : Rational) :
    Path.value (interpolationDiagonal edge base) 1 time =
      (⟨(1 - time) * base.x + time * edge.realPart.eval time,
        (1 - time) * base.y + time * edge.imagPart.eval time⟩ : Pair Rational 1) := by
  apply Pair.ext <;> dsimp only [Path.value, interpolationDiagonal]
  all_goals
    rewrite [DensePolynomial.eval_add, Substitution.Affine.linear_eval,
      DensePolynomial.eval_shift]
    simp only [pow_one]
    ring1

/-- Every retained interpolation occurrence has the original unit interval. -/
public theorem interpolation_paths_unit (edge : PolynomialEdge) (base : Point Rational) :
    UnitParameters (interpolationPaths edge base) := by
  intro slot
  have actual : ∀ index : Fin 6,
      ((interpolationPaths edge base) index).start = 0 ∧
        ((interpolationPaths edge base) index).stop = 1 := by
    intro index
    refine Fin.cases ⟨rfl, rfl⟩ ?_ index
    intro index
    refine Fin.cases ⟨rfl, rfl⟩ ?_ index
    intro index
    refine Fin.cases ⟨rfl, rfl⟩ ?_ index
    intro index
    refine Fin.cases ⟨rfl, rfl⟩ ?_ index
    intro index
    refine Fin.cases ⟨rfl, rfl⟩ ?_ index
    intro index
    refine Fin.cases ⟨rfl, rfl⟩ ?_ index
    intro empty
    exact Fin.elim0 empty
  exact actual slot.code

/-- The two actual diagonal occurrences share one cached polynomial and its reverse substitution. -/
public theorem interpolation_paths_opposite (edge : PolynomialEdge) (base : Point Rational) :
    Opposite (interpolationPaths edge base) := by
  intro index
  refine Fin.cases ?_ (fun empty => Fin.elim0 empty) index
  rfl

/-- Each original topology occurrence follows its actual unit-square parameter segment. -/
private theorem interpolation_parameter (time : Rational) (index : Fin 6) :
    Grid.parameter (Grid.vertices Box.unit) (Slot.ofCode Quadrilateral.disk index) time =
      ((.cons (⟨1 - time, 1⟩ : Canonical)
        (.cons ⟨0, 1 - time⟩ (.cons ⟨time, 0⟩ (.cons ⟨1, time⟩
          (.cons ⟨time, time⟩ (.cons ⟨1 - time, 1 - time⟩ .nil)))))) : VectorData Canonical 6) index := by
  have v0 : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have v1 : Grid.vertices Box.unit 1 = (⟨1, 1⟩ : Canonical) := Grid.vertices_get Box.unit 1
  have v2 : Grid.vertices Box.unit 2 = (⟨0, 1⟩ : Canonical) := Grid.vertices_get Box.unit 2
  have v3 : Grid.vertices Box.unit 3 = (⟨1, 0⟩ : Canonical) := Grid.vertices_get Box.unit 3
  refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
    (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
      (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) index) index) index) index) index
  all_goals
    first
    | change Affine.line (Grid.vertices Box.unit 1)
        (Grid.vertices Box.unit 2 - Grid.vertices Box.unit 1) time = ⟨1 - time, 1⟩
    | change Affine.line (Grid.vertices Box.unit 2)
        (Grid.vertices Box.unit 0 - Grid.vertices Box.unit 2) time = ⟨0, 1 - time⟩
    | change Affine.line (Grid.vertices Box.unit 0)
        (Grid.vertices Box.unit 3 - Grid.vertices Box.unit 0) time = ⟨time, 0⟩
    | change Affine.line (Grid.vertices Box.unit 3)
        (Grid.vertices Box.unit 1 - Grid.vertices Box.unit 3) time = ⟨1, time⟩
    | change Affine.line (Grid.vertices Box.unit 0)
        (Grid.vertices Box.unit 1 - Grid.vertices Box.unit 0) time = ⟨time, time⟩
    | change Affine.line (Grid.vertices Box.unit 1)
        (Grid.vertices Box.unit 0 - Grid.vertices Box.unit 1) time = ⟨1 - time, 1 - time⟩
  all_goals
    repeat first | rewrite [v0] | rewrite [v1] | rewrite [v2] | rewrite [v3]
    apply Canonical.ext <;> dsimp [Affine.line] <;> ring1

/-- The compact paths realize all six original interpolation occurrences. -/
private theorem interpolation_paths_realized (edge : PolynomialEdge) (base : Point Rational) :
    Grid.Realization (coefficients edge base 0) (coefficients edge base 1)
      (Grid.vertices Box.unit) (interpolationPaths edge base) := by
  intro slot time
  have actual : ∀ index : Fin 6,
      Path.value ((interpolationPaths edge base) index) 1 time =
        (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
          (Grid.parameter (Grid.vertices Box.unit) (Slot.ofCode Quadrilateral.disk index) time)).x,
          (Grid.image (coefficients edge base 0) (coefficients edge base 1)
          (Grid.parameter (Grid.vertices Box.unit) (Slot.ofCode Quadrilateral.disk index) time)).y⟩ :
          Pair Rational 1) := by
    intro index
    refine Fin.cases ?_ (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
      (fun index => Fin.cases ?_ (fun index => Fin.cases ?_
        (fun index => Fin.cases ?_ (fun empty => Fin.elim0 empty) index) index) index) index) index) index
    · change Path.value (interpolationLine ⟨edge.realPart.eval 1, edge.imagPart.eval 1⟩ base) 1 time = _
      rewrite [interpolation_parameter]
      change _ = (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨1 - time, 1⟩ : Canonical)).x, (Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1)
      rewrite [coefficients_value edge base, interpolation_line_value]
      apply Pair.ext <;> dsimp only [] <;> ring1
    · change Path.value (interpolationLine base base) 1 time = _
      rewrite [interpolation_parameter]
      change _ = (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨0, 1 - time⟩ : Canonical)).x, (Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨0, 1 - time⟩ : Canonical)).y⟩ : Pair Rational 1)
      rewrite [coefficients_value edge base, interpolation_line_value]
      apply Pair.ext <;> dsimp only [] <;> ring1
    · change Path.value (interpolationLine base ⟨edge.realPart.eval 0, edge.imagPart.eval 0⟩) 1 time = _
      rewrite [interpolation_parameter]
      change _ = (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨time, 0⟩ : Canonical)).x, (Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 1)
      rewrite [coefficients_value edge base, interpolation_line_value]
      apply Pair.ext <;> dsimp only []
    · change Path.value (edge.restrict 0 1) 1 time = _
      rewrite [interpolation_parameter]
      change _ = (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨1, time⟩ : Canonical)).x, (Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨1, time⟩ : Canonical)).y⟩ : Pair Rational 1)
      rewrite [coefficients_value edge base]
      apply Pair.ext <;> dsimp only [PolynomialEdge.restrict, Path.value] <;> ring1
    · change Path.value (interpolationDiagonal edge base) 1 time = _
      rewrite [interpolation_parameter]
      change _ = (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨time, time⟩ : Canonical)).x, (Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨time, time⟩ : Canonical)).y⟩ : Pair Rational 1)
      rewrite [coefficients_value edge base, interpolation_diagonal_value]
      apply Pair.ext <;> dsimp only []
    · change Path.value ((interpolationDiagonal edge base).affine 1 (-1) 0 1) 1 time = _
      rewrite [interpolation_parameter]
      change _ = (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨1 - time, 1 - time⟩ : Canonical)).x, (Grid.image (coefficients edge base 0) (coefficients edge base 1)
        (⟨1 - time, 1 - time⟩ : Canonical)).y⟩ : Pair Rational 1)
      rewrite [coefficients_value edge base]
      rewrite [Winding.affine_value, show (1 : Rational) + -1 * time = 1 - time by ring1,
        interpolation_diagonal_value]
      apply Pair.ext <;> dsimp only []
  have retained := actual slot.code
  rewrite [Slot.ofCode_code] at retained
  exact retained

/-- The compact paths have the actual image endpoints of their retained parameter vertices. -/
private theorem interpolation_paths_endpoints (edge : PolynomialEdge) (base : Point Rational) :
    Endpoints (interpolationPaths edge base) (fun index =>
      (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1) (Grid.vertices Box.unit index)).x,
        (Grid.image (coefficients edge base 0) (coefficients edge base 1) (Grid.vertices Box.unit index)).y⟩ :
        Pair Rational 1)) := by
  intro slot
  have unit := interpolation_paths_unit edge base slot
  have realized := interpolation_paths_realized edge base
  constructor
  · rewrite [unit.1, realized]
    exact congrArg (fun point : Canonical =>
      (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1) point).x,
        (Grid.image (coefficients edge base 0) (coefficients edge base 1) point).y⟩ : Pair Rational 1))
      (Affine.line_zero (Grid.vertices Box.unit slot.edge.start) _)
  · rewrite [unit.2, realized]
    exact congrArg (fun point : Canonical =>
      (⟨(Grid.image (coefficients edge base 0) (coefficients edge base 1) point).x,
        (Grid.image (coefficients edge base 0) (coefficients edge base 1) point).y⟩ : Pair Rational 1))
      (Affine.line_one (Grid.vertices Box.unit slot.edge.start)
        (Grid.vertices Box.unit slot.edge.finish))

/-- A retained realization preserves points, tangents and winding against coordinate restrictions.

The two path banks keep their own polynomial and derivative caches. Their
pointwise readings identify tangents and the actual doubled Cauchy programs.
-/
private theorem grid_path_agreement (horizontal vertical : Sparse Rational 2)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Grid.Realization horizontal vertical (Grid.vertices Box.unit) originalPaths)
    (slot : Slot Quadrilateral.disk) :
    let retained := path originalPaths slot
    let restricted := path (Grid.paths horizontal vertical (Grid.vertices Box.unit)) slot
    (∀ time, Path.value retained 1 time = Path.value restricted 1 time) ∧
      (∀ time, PolynomialEdge.tangent retained.derivatives 1 time =
        PolynomialEdge.tangent restricted.derivatives 1 time) ∧
      retained.doubledWinding = restricted.doubledWinding := by
  have values (time : Rational) : Path.value (path originalPaths slot) 1 time =
      Path.value (path (Grid.paths horizontal vertical (Grid.vertices Box.unit)) slot) 1 time :=
    (realized slot time).trans (Grid.paths_value horizontal vertical (Grid.vertices Box.unit) slot time).symm
  refine ⟨values, ?_, ?_⟩
  · intro time
    exact Path.tangent_eq_of_values _ _ _ _ rfl rfl 1 values time
  · have retained := unit slot
    have restricted := Grid.paths_unit horizontal vertical (Grid.vertices Box.unit) slot
    dsimp only [PolynomialEdge.doubledWinding]
    rewrite [retained.1, retained.2, restricted.1, restricted.2]
    apply CauchyIndex.Basic.cauchyIndex2_eq_of_eval_eq
    · intro time
      exact congrArg Pair.re (values time)
    · intro time
      exact congrArg Pair.im (values time)

/-- Transport a compact path realization along equality of the actual polynomial images. -/
public theorem interpolation_paths_realized_from (edge : PolynomialEdge) (base : Point Rational)
    (horizontal vertical : Sparse Rational 2)
    (same : ∀ point, Grid.image (coefficients edge base 0) (coefficients edge base 1) point =
      Grid.image horizontal vertical point) :
    Grid.Realization horizontal vertical (Grid.vertices Box.unit) (interpolationPaths edge base) := by
  intro slot time
  exact (interpolation_paths_realized edge base slot time).trans
    (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1)) (same _))

/-- Transport compact path endpoints along the same actual polynomial image equality. -/
public theorem interpolation_paths_endpoints_from (edge : PolynomialEdge) (base : Point Rational)
    (horizontal vertical : Sparse Rational 2)
    (same : ∀ point, Grid.image (coefficients edge base 0) (coefficients edge base 1) point =
      Grid.image horizontal vertical point) :
    Endpoints (interpolationPaths edge base) (fun index =>
      (⟨(Grid.image horizontal vertical (Grid.vertices Box.unit index)).x,
        (Grid.image horizontal vertical (Grid.vertices Box.unit index)).y⟩ : Pair Rational 1)) := by
  intro slot
  have original := interpolation_paths_endpoints edge base slot
  exact ⟨original.1.trans (congrArg (fun point : Point Rational =>
    (⟨point.x, point.y⟩ : Pair Rational 1)) (same _)),
    original.2.trans (congrArg (fun point : Point Rational =>
      (⟨point.x, point.y⟩ : Pair Rational 1)) (same _))⟩

/-- Construct each source leaf from its original edge and the compact interpolation paths. -/
public def sourceLeaves := DependentVector.ofFnParallelWith 4 fun quarter : Quadrant =>
  Grid.ofCoordinateLowerFrom (sourceCoordinates quarter 0) (sourceCoordinates quarter 1) Box.unit false
    (1 / 2) (by decide) (pivots quarter).1 (source_lower quarter)
    (interpolationPaths (sourceEdges quarter) (sourceVector quarter))
    (interpolation_paths_unit _ _)
    (by
      dsimp only [sourceCoordinates]
      rewrite [vectorOfFn_apply]
      exact interpolation_paths_realized _ _)
    (by
      dsimp only [sourceCoordinates]
      rewrite [vectorOfFn_apply]
      exact interpolation_paths_endpoints _ _)
    (interpolation_paths_opposite _ _)

/-- Construct each target leaf with its retained nonlinear-time edge and compact paths. -/
private def imageLeaves := DependentVector.ofFnParallelWith 4 fun quarter : Quadrant =>
  Grid.ofCoordinateLowerFrom (imageCoordinates quarter 0) (imageCoordinates quarter 1) Box.unit false
    (1 / 2) (by decide) (pivots quarter).2 (image_lower quarter)
    (interpolationPaths (imageEdges quarter) (imageVector quarter))
    (interpolation_paths_unit _ _)
    (by
      dsimp only [imageCoordinates]
      rewrite [vectorOfFn_apply]
      exact interpolation_paths_realized _ _)
    (by
      dsimp only [imageCoordinates]
      rewrite [vectorOfFn_apply]
      exact interpolation_paths_endpoints _ _)
    (interpolation_paths_opposite _ _)

/-- Each source leaf retains its original vertices and its compact edge interpolation bank. -/
private theorem source_leaf_original (quarter : Quadrant) :
    (sourceLeaves.get quarter).vertices = Grid.vertices Box.unit ∧
      (sourceLeaves.get quarter).originalPaths = interpolationPaths (sourceEdges quarter) (sourceVector quarter) := by
  dsimp only [sourceLeaves]
  rewrite [DependentVector.ofFnParallelWith_get 4]
  exact ⟨Grid.ofCoordinateLowerFrom_vertices .., Grid.ofCoordinateLowerFrom_paths ..⟩

/-- Each target leaf retains its original vertices and its nonlinear-time interpolation bank. -/
private theorem image_leaf_original (quarter : Quadrant) :
    (imageLeaves.get quarter).vertices = Grid.vertices Box.unit ∧
      (imageLeaves.get quarter).originalPaths = interpolationPaths (imageEdges quarter) (imageVector quarter) := by
  dsimp only [imageLeaves]
  rewrite [DependentVector.ofFnParallelWith_get 4]
  exact ⟨Grid.ofCoordinateLowerFrom_vertices .., Grid.ofCoordinateLowerFrom_paths ..⟩

/-- Each source occurrence agrees in point, tangent and raw winding with its original coordinate restriction. -/
public theorem source_path_agreement (quarter : Quadrant) (slot : Slot Quadrilateral.disk) :
    let retained := path (sourceLeaves.get quarter).originalPaths slot
    let original := path (Grid.paths (sourceCoordinates quarter 0) (sourceCoordinates quarter 1)
      (Grid.vertices Box.unit)) slot
    (∀ time, Path.value retained 1 time = Path.value original 1 time) ∧
      (∀ time, PolynomialEdge.tangent retained.derivatives 1 time =
        PolynomialEdge.tangent original.derivatives 1 time) ∧
      retained.doubledWinding = original.doubledWinding := by
  dsimp only
  repeat first | rewrite [(source_leaf_original quarter).2]
  dsimp only [sourceCoordinates]
  rewrite [vectorOfFn_apply]
  exact grid_path_agreement _ _ _ (interpolation_paths_unit _ _) (interpolation_paths_realized _ _) slot

/-- Each target occurrence agrees in point, tangent and raw winding with its original coordinate restriction. -/
private theorem image_path_agreement (quarter : Quadrant) (slot : Slot Quadrilateral.disk) :
    let retained := path (imageLeaves.get quarter).originalPaths slot
    let original := path (Grid.paths (imageCoordinates quarter 0) (imageCoordinates quarter 1)
      (Grid.vertices Box.unit)) slot
    (∀ time, Path.value retained 1 time = Path.value original 1 time) ∧
      (∀ time, PolynomialEdge.tangent retained.derivatives 1 time =
        PolynomialEdge.tangent original.derivatives 1 time) ∧
      retained.doubledWinding = original.doubledWinding := by
  dsimp only
  repeat first | rewrite [(image_leaf_original quarter).2]
  dsimp only [imageCoordinates]
  rewrite [vectorOfFn_apply]
  exact grid_path_agreement _ _ _ (interpolation_paths_unit _ _) (interpolation_paths_realized _ _) slot

/-- The source physical side is read from its same retained leaf path bank. -/
public def sourcePhysical (quarter : Quadrant) : PolynomialEdge :=
  path (sourceLeaves.get quarter).originalPaths (.boundary ⟨3, by decide⟩)

/-- The target physical side is read from its same retained nonlinear-time leaf path bank. -/
public def imagePhysical (quarter : Quadrant) : PolynomialEdge :=
  path (imageLeaves.get quarter).originalPaths (.boundary ⟨3, by decide⟩)

/-- Read the actual source physical-side scanner without another construction. -/
public def sourceComparison (quarter : Quadrant) : Comparison (sourcePhysical quarter) 1 :=
  comparison (sourceLeaves.get quarter).originalComparisons (.boundary ⟨3, by decide⟩)

/-- Read the actual target physical-side scanner from its own saved leaf. -/
public def imageComparison (quarter : Quadrant) : Comparison (imagePhysical quarter) 1 :=
  comparison (imageLeaves.get quarter).originalComparisons (.boundary ⟨3, by decide⟩)

/-- All new physical sides retain their genuine unit parameter endpoints. -/
private theorem physical_units (quarter : Quadrant) :
    (sourcePhysical quarter).start = 0 ∧ (sourcePhysical quarter).stop = 1 ∧
      (imagePhysical quarter).start = 0 ∧ (imagePhysical quarter).stop = 1 :=
  ⟨((sourceLeaves.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)).1,
    ((sourceLeaves.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)).2,
    ((imageLeaves.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)).1,
    ((imageLeaves.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)).2⟩

/-- The new source physical side has the exact all-time value of its supplied transformed old coefficient edge. -/
public theorem source_restriction (quarter : Quadrant) (time : Rational) :
    Path.value (sourcePhysical quarter) 1 time = Path.value (sourceEdges quarter) 1 time := by
  have actual := Strip.physical_value (source_realization quarter) (sourceLeaves.get quarter)
    (source_leaf_original quarter).1 rfl time
  have scalar : (0 : Rational) + time * (1 - 0) = time := by ring1
  change Path.value (sourcePhysical quarter) 1 time =
    (⟨(transform (sourceMatrices quarter (0 + time * (1 - 0))) (sourceVector quarter)).x,
      (transform (sourceMatrices quarter (0 + time * (1 - 0))) (sourceVector quarter)).y⟩ : Pair Rational 1) at actual
  rewrite [scalar, (vectors quarter).1, sourceMatrices, coefficient_action] at actual
  exact actual

/-- The new target physical side keeps the all-time value of its supplied nonlinear-time coefficient edge. -/
public theorem image_restriction (quarter : Quadrant) (time : Rational) :
    Path.value (imagePhysical quarter) 1 time = Path.value (imageEdges quarter) 1 time := by
  have actual := Strip.physical_value (image_realization quarter) (imageLeaves.get quarter)
    (image_leaf_original quarter).1 rfl time
  have scalar : (0 : Rational) + time * (1 - 0) = time := by ring1
  change Path.value (imagePhysical quarter) 1 time =
    (⟨(transform (imageMatrices quarter (0 + time * (1 - 0))) (imageVector quarter)).x,
      (transform (imageMatrices quarter (0 + time * (1 - 0))) (imageVector quarter)).y⟩ : Pair Rational 1) at actual
  rewrite [scalar, (vectors quarter).2, imageMatrices, coefficient_action] at actual
  exact actual

/-- The actual source filled side retains its connector lift, signed crossing and raw telescopes. -/
private theorem source_connector_readings (quarter : Quadrant) :
    Lifted.compose (comparison (sourceLeaves.get quarter).originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
      (comparison (sourceLeaves.get quarter).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn =
        (comparison (sourceLeaves.get quarter).originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn.inverse ∧
      boundaryCrossings (sourceLeaves.get quarter).originalComparisons = 0 ∧
        sumFin (fun index => (path (sourceLeaves.get quarter).originalPaths (.boundary index)).doubledWinding) = 0 :=
  Strip.connector_readings_of_comparisons (source_realization quarter)
    (sourceLeaves.get quarter) (source_leaf_original quarter).1 rfl (by decide : (0 : Rational) < 1)
    (sourceLeaves.get quarter).originalComparisons

/-- The actual image filled side retains its own connector lift, crossing and raw-normalization data. -/
private theorem image_connector_readings (quarter : Quadrant) :
    Lifted.compose (comparison (imageLeaves.get quarter).originalComparisons (.boundary ⟨2, by decide⟩)).traversal.turn
      (comparison (imageLeaves.get quarter).originalComparisons (.boundary ⟨3, by decide⟩)).traversal.turn =
        (comparison (imageLeaves.get quarter).originalComparisons (.boundary ⟨0, by decide⟩)).traversal.turn.inverse ∧
      boundaryCrossings (imageLeaves.get quarter).originalComparisons = 0 ∧
        sumFin (fun index => (path (imageLeaves.get quarter).originalPaths (.boundary index)).doubledWinding) = 0 :=
  Strip.connector_readings_of_comparisons (image_realization quarter)
    (imageLeaves.get quarter) (image_leaf_original quarter).1 rfl (by decide : (0 : Rational) < 1)
    (imageLeaves.get quarter).originalComparisons

/-- The actual source constant multiplier is read from its original retained chord-frame column. -/
public def sourceMultipliers := vectorOfFn fun quarter : Quadrant =>
  (⟨(seam quarter).source.map.matrix.a, (seam quarter).source.map.matrix.c⟩ : Pair Rational 1)

/-- The actual target constant multiplier retains the incoming-vector sign and original opposite-frame column. -/
public def imageMultipliers := vectorOfFn fun quarter : Quadrant =>
  (⟨-(seam quarter).target.map.matrix.a, -(seam quarter).target.map.matrix.c⟩ : Pair Rational 1)

/-- Both actual constant multipliers retain their original axis and sign. -/
private theorem multipliers (quarter : Quadrant) :
    sourceMultipliers quarter = (⟨(sourceAxis quarter).x, -(sourceAxis quarter).y⟩ : Pair Rational 1) ∧
    imageMultipliers quarter = (⟨-(imageAxis quarter).x, (imageAxis quarter).y⟩ : Pair Rational 1) := by
  constructor
  · dsimp only [sourceMultipliers]
    rewrite [vectorOfFn_apply, source_matrix]
    rfl
  · dsimp only [imageMultipliers]
    rewrite [vectorOfFn_apply, image_matrix]
    apply Pair.ext <;> ring1

/-- Both original chord-frame multipliers are nonzero by their actual quadrance-two readbacks. -/
private theorem multipliers_nonzero (quarter : Quadrant) :
    sourceMultipliers quarter ≠ 0 ∧ imageMultipliers quarter ≠ 0 := by
  have nonzero (value : Pair Rational 1) (norm : value.re * value.re + value.im * value.im = 2) : value ≠ 0 := by
    intro zero
    rewrite [zero] at norm
    exact (by decide : ¬ ((0 : Rational) * 0 + 0 * 0 = 2)) norm
  constructor
  · apply nonzero
    rewrite [(multipliers quarter).1]
    have actual := (axis_norms quarter).1
    exact (show _ = (coordinate (sourceAxis quarter)).normSq by
      dsimp only [coordinate, Canonical.normSq]; ring1).trans actual
  · apply nonzero
    rewrite [(multipliers quarter).2]
    have actual := (axis_norms quarter).2
    exact (show _ = (coordinate (imageAxis quarter)).normSq by
      dsimp only [coordinate, Canonical.normSq]; ring1).trans actual

/-- The new source side is the actual constant-frame image of the old whole scan at affine reflected time. -/
private theorem source_multiple (quarter : Quadrant) (time : Rational) :
    Path.value (sourcePhysical quarter) 1 time =
      sourceMultipliers quarter * Path.value (Ordinary.Scans.views quarter).edge 1 (1 - time) := by
  rewrite [source_restriction]
  dsimp only [sourceEdges]
  rewrite [vectorOfFn_apply, frame_edge_value, Winding.affine_value, source_matrix, (multipliers quarter).1]
  have scalar : (1 : Rational) + -1 * time = 1 - time := by ring1
  rewrite [scalar]
  apply Pair.ext <;> dsimp only [transform]
  all_goals simp only [Pair.mul_re, Pair.mul_im]; ring1

/-- The new image side is the actual incoming-frame image of the saved whole Möbius-time scan. -/
private theorem image_multiple (quarter : Quadrant) (time : Rational) :
    Path.value (imagePhysical quarter) 1 time =
      imageMultipliers quarter * Path.value (CommonTime.preparations.get quarter).edge 1 time := by
  rewrite [image_restriction]
  dsimp only [imageEdges]
  rewrite [vectorOfFn_apply, frame_edge_value, frame_edge_value, image_matrix, (multipliers quarter).2]
  apply Pair.ext <;> dsimp only [transform, Matrix.scalarScale, Matrix.identity]
  all_goals simp only [Pair.mul_re, Pair.mul_im]; ring1

/-- The source whole scan and its distinct reflected chord-coordinate leaf retain the full inverse lift and cut data. -/
private theorem source_readings (quarter : Quadrant) :
    let source := Ordinary.Scans.comparisons.get quarter
    let image := sourceComparison quarter
    image.traversal.turn = source.traversal.turn.inverse ∧
      image.traversal.crossings + source.traversal.crossings =
        Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction +
          Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction -
            Direction.branchCarry source.traversal.turn.direction Direction.one ∧
      (sourcePhysical quarter).doubledWinding = -(Ordinary.Scans.views quarter).edge.doubledWinding -
        (Sign.Jump.signJump 1 ((sourcePhysical quarter).imagPart.eval image.interval.lower *
          ((sourceMultipliers quarter).im * (Ordinary.Scans.views quarter).edge.imagPart.eval
            source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 ((sourcePhysical quarter).imagPart.eval image.interval.upper *
          ((sourceMultipliers quarter).im * (Ordinary.Scans.views quarter).edge.imagPart.eval
            source.interval.lower)) := by
  have first : (sourceComparison quarter).interval.lower = 0 :=
    (sourceComparison quarter).start_eq.trans (physical_units quarter).1
  have last : (sourceComparison quarter).interval.upper = 1 :=
    (sourceComparison quarter).stop_eq.trans (physical_units quarter).2.1
  have oldFirst := congrArg Interval.Bounds.lower (Ordinary.Scans.interval quarter)
  have oldLast := congrArg Interval.Bounds.upper (Ordinary.Scans.interval quarter)
  have proper : (sourceComparison quarter).interval.lower < (sourceComparison quarter).interval.upper := by
    rewrite [first, last]
    decide
  have initial : 1 - (sourceComparison quarter).interval.lower =
      (Ordinary.Scans.comparisons.get quarter).interval.upper := by
    rewrite [first, oldLast]
    decide
  have terminal : 1 - (sourceComparison quarter).interval.upper =
      (Ordinary.Scans.comparisons.get quarter).interval.lower := by
    rewrite [last, oldFirst]
    decide
  exact (Ordinary.Scans.comparisons.get quarter).reflected_similarity_readings
    (sourceComparison quarter) proper 1 initial terminal (sourceMultipliers quarter)
    (multipliers_nonzero quarter).1 (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one]
      exact source_multiple quarter time)

/-- The nonlinear target path and its opposite-frame leaf retain the full similarity and raw correction. -/
private theorem image_readings (quarter : Quadrant) :
    let source := CommonTime.comparisons.get quarter
    let image := imageComparison quarter
    image.traversal.turn = source.turn ∧
      image.traversal.crossings - source.crossings =
        Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction -
          Direction.branchCarry source.initial.direction source.terminal.direction ∧
      (imagePhysical quarter).doubledWinding = (CommonTime.preparations.get quarter).edge.doubledWinding -
        (Sign.Jump.signJump 1 ((imagePhysical quarter).imagPart.eval source.source.interval.lower *
          ((imageMultipliers quarter).im * (CommonTime.preparations.get quarter).edge.imagPart.eval
            source.source.interval.lower)) : Int) +
        Sign.Jump.signJump 1 ((imagePhysical quarter).imagPart.eval source.source.interval.upper *
          ((imageMultipliers quarter).im * (CommonTime.preparations.get quarter).edge.imagPart.eval
            source.source.interval.upper)) := by
  have first : (imageComparison quarter).interval.lower = 0 :=
    (imageComparison quarter).start_eq.trans (physical_units quarter).2.2.1
  have last : (imageComparison quarter).interval.upper = 1 :=
    (imageComparison quarter).stop_eq.trans (physical_units quarter).2.2.2
  have sourceInterval : (CommonTime.comparisons.get quarter).source.interval =
      Transition.FramePath.parameterBounds := by
    rewrite [CommonTime.comparisons, DependentVector.ofFn_get]
    exact CommonTime.interval quarter
  have oldFirst := congrArg Interval.Bounds.lower sourceInterval
  have oldLast := congrArg Interval.Bounds.upper sourceInterval
  have intervals : (imageComparison quarter).interval = (CommonTime.comparisons.get quarter).source.interval := by
    have unit (value : Interval.Bounds) (initial : value.lower = 0) (terminal : value.upper = 1) :
        value = Transition.FramePath.parameterBounds := by
      cases value
      cases initial
      cases terminal
      rfl
    exact (unit _ first last).trans sourceInterval.symm
  have proper : (CommonTime.comparisons.get quarter).source.interval.lower <
      (CommonTime.comparisons.get quarter).source.interval.upper := by
    rewrite [oldFirst, oldLast]
    decide
  exact (CommonTime.comparisons.get quarter).similarity_readings (imageComparison quarter)
    intervals proper (imageMultipliers quarter) (multipliers_nonzero quarter).2 (fun _ => 1)
    (fun _ _ => by decide) (by intro time _; rewrite [Pair.scale_one]; exact image_multiple quarter time)

/-- Each actual inverse reference transition retains the same source-inverse and target frame factors. -/
private theorem inverse_reference (quarter : Quadrant) :
    bank.map (equatorialCell quarter) true =
      Matrix.Invertible.mul (seam quarter).source.map.inverse (seam quarter).target.map := by
  apply (bank.map_reverse (equatorialCell quarter) false).trans
  change (seam quarter).transition.map.inverse = _
  rewrite [(seam quarter).transition.map_eq, (seam quarter).transition.inverse_eq,
    Matrix.Invertible.inverse_product (by decide), Matrix.Invertible.inverse_inverse]
  rfl

/-- The original source frame determinant is its genuine cached chord quadrance two. -/
private theorem source_determinant (quarter : Quadrant) : (seam quarter).source.map.matrix.determinant = 2 := by
  rewrite [source_matrix]
  exact (show _ = (coordinate (sourceAxis quarter)).normSq by
    dsimp only [Matrix.determinant, coordinate, Canonical.normSq]; ring1).trans (axis_norms quarter).1

/-- Read the actual cached inverse seam's complex column once, preserving its original map owner. -/
private def phaseFactors := vectorOfFn fun quarter : Quadrant =>
  let matrix := (bank.map (equatorialCell quarter) true).matrix
  (⟨matrix.a, matrix.c⟩ : Canonical)

/-- The same inverse seam column reads only the two original frame matrices and retained determinant. -/
private theorem phase_factor (quarter : Quadrant) : phaseFactors quarter =
    let source := sourceAxis quarter
    let image := imageAxis quarter
    (⟨(source.x * image.x + source.y * image.y) / 2,
      (source.y * image.x - source.x * image.y) / 2⟩ : Canonical) := by
  dsimp only [phaseFactors]
  rewrite [vectorOfFn_apply, inverse_reference]
  change (⟨(Matrix.mul (seam quarter).source.map.inverse.matrix (seam quarter).target.map.matrix).a,
    (Matrix.mul (seam quarter).source.map.inverse.matrix (seam quarter).target.map.matrix).c⟩ : Canonical) = _
  dsimp only [Matrix.Invertible.inverse]
  rewrite [source_determinant, source_matrix, image_matrix]
  apply Canonical.ext <;> dsimp only [Matrix.mul, Matrix.scalarScale, Matrix.adjugate]
  all_goals simp only [Fraction.Field.div_eq_mul_inv_direct]; ring1

/-- The actual retained inverse reference seam factors have genuine unit norm. -/
private theorem phase_factor_norm (quarter : Quadrant) : (phaseFactors quarter).normSq = 1 := by
  rewrite [phase_factor, source_axis, image_axis, Curved.chord_tangent, Curved.chord_tangent]
  have cases : ∀ selected : Quadrant, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases quarter with rfl | rfl | rfl | rfl
  all_goals decide

/-- The retained inverse seam and both original chord-frame multipliers obey their actual cocycle. -/
private theorem phase_factor_action (quarter : Quadrant) :
    phaseFactors quarter * (coordinate (sourceAxis quarter)).conj = (coordinate (imageAxis quarter)).conj := by
  rewrite [phase_factor, source_axis, image_axis, Curved.chord_tangent, Curved.chord_tangent]
  have cases : ∀ selected : Quadrant, selected = 0 ∨ selected = 1 ∨ selected = 2 ∨ selected = 3 := by decide
  rcases cases quarter with rfl | rfl | rfl | rfl
  all_goals decide

/-- The first actual cached inverse seam is the negative quarter rotation, with its cut-changing sign retained. -/
private theorem phase_factor_zero : phaseFactors 0 = (⟨0, -1⟩ : Canonical) := by
  rewrite [phase_factor, source_axis, image_axis, Curved.chord_tangent, Curved.chord_tangent]
  decide

/-- The old quotient curve's true denominator domain follows from its retained unit quadrance floor. -/
private theorem original_phase_defined (quarter : Quadrant) (time : Rational) :
    (QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time ≠ 0 := by
  have floor := QuotientTrace.output_denominator_one_le quarter time
  intro zero
  rewrite [zero, Canonical.normSq_zero] at floor
  exact (by decide : ¬ ((1 : Rational) ≤ 0)) floor

/-- The same original quotient point has its genuine unit norm before denominator clearing. -/
private theorem original_phase_norm (quarter : Quadrant) (time : Rational) :
    ((QuotientTrace.traces.get quarter).output.outputCurve.point time).normSq = 1 := by
  let trace := QuotientTrace.traces.get quarter
  have norm := Transition.FramePath.quotient_norm
    (arcPreparations.get quarter) time
    (QuotientTrace.data quarter time) (QuotientTrace.frames quarter time) trace
  have point := trace.output.outputPrepared.path_normSq time (original_phase_defined quarter time)
  have positive := Transition.FramePath.quotient_scale_positive
    (arcPreparations.get quarter) time trace
  have nonzero := Fraction.Field.mul_ne_zero_direct positive.ne' positive.ne'
  apply Fraction.mul_left_cancel_of_nonzero nonzero
  change (trace.output.outputCurve.denominatorAt time).normSq *
      (trace.output.outputCurve.denominatorAt time).normSq * (trace.output.outputCurve.point time).normSq =
    (trace.output.outputCurve.denominatorAt time).normSq * (trace.output.outputCurve.denominatorAt time).normSq * 1
  exact (show _ = (trace.output.outputCurve.denominatorAt time).normSq ^ 2 *
      (trace.output.outputCurve.point time).normSq by ring1).trans
    (point.symm.trans (norm.trans (by ring1)))

/-- Construct only the missing actual phase curves by scaling each saved old quotient numerator. -/
public def phaseCurves := vectorOfFn fun quarter : Quadrant =>
  (QuotientTrace.traces.get quarter).output.outputCurve.scale (phaseFactors quarter)

/-- Each missing phase differential reuses the complete old denominator derivative cache. -/
private def phaseDifferentials := DependentVector.ofFn fun quarter : Quadrant =>
  (QuotientTrace.traces.get quarter).output.outputPrepared.differential.scale (phaseFactors quarter)
    (phaseCurves quarter) (vectorOfFn_apply _ quarter)

/-- Each new phase preparation adopts its supplied differential once at the original two endpoints. -/
public def phasePreparations := DependentVector.ofFn fun quarter : Quadrant =>
  Prepared.ofDifferential (phaseDifferentials.get quarter) 0 1

/-- The missing transformed phase retains exactly the original denominator polynomial. -/
private theorem phase_denominator (quarter : Quadrant) : (phaseCurves quarter).denominator =
    (QuotientTrace.traces.get quarter).output.outputCurve.denominator := by
  dsimp only [phaseCurves]
  rewrite [vectorOfFn_apply]
  rfl

/-- The transformed phase has the exact original denominator-derivative table, not a replay of that work. -/
private theorem phase_denominator_derivative (quarter : Quadrant) :
    (phaseDifferentials.get quarter).denominatorDerivative =
      (QuotientTrace.traces.get quarter).output.outputPrepared.differential.denominatorDerivative := by
  dsimp only [phaseDifferentials]
  rewrite [DependentVector.ofFn_get]
  exact Differential.scale_denominatorDerivative _ _ _ _

/-- The actual missing transformed phase point is the cached inverse seam factor times the original quotient point. -/
private theorem phase_point (quarter : Quadrant) (time : Rational) :
    (phaseCurves quarter).point time = phaseFactors quarter *
      (QuotientTrace.traces.get quarter).output.outputCurve.point time := by
  dsimp only [phaseCurves]
  rewrite [vectorOfFn_apply]
  exact RationalCurve.scale_point _ _ _

/-- The transformed phase retains the actual unit norm through the original unit inverse-seam factor. -/
private theorem phase_point_norm (quarter : Quadrant) (time : Rational) :
    ((phaseCurves quarter).point time).normSq = 1 := by
  rewrite [phase_point, Canonical.normSq_mul, phase_factor_norm, original_phase_norm]
  decide

/-- The genuinely missing phase preparation has its original closed unit interval. -/
private theorem phase_proper (quarter : Quadrant) :
    (phasePreparations.get quarter).edge.start < (phasePreparations.get quarter).edge.stop := by
  rewrite [(phasePreparations.get quarter).edge_start, (phasePreparations.get quarter).edge_stop]
  decide

/-- New phase clearances use the same original denominator floor and the derived unit point norm. -/
private def phaseClearances := DependentVector.ofFn fun quarter : Quadrant =>
  (phasePreparations.get quarter).clearance
    ⟨(phasePreparations.get quarter).edge.start, (phasePreparations.get quarter).edge.stop,
      (phase_proper quarter).le⟩ 1 1 (by decide) (by decide)
    (fun time _ => by
      dsimp only [RationalCurve.denominatorAt]
      rewrite [phase_denominator]
      exact original_phase_defined quarter time)
    (fun time _ => by
      dsimp only [RationalCurve.denominatorAt]
      rewrite [phase_denominator]
      exact QuotientTrace.output_denominator_one_le quarter time)
    (fun time _ => (phase_point_norm quarter time).symm.le)

/-- Scan only the missing transformed phase paths, keeping all original phase scans separate. -/
private def phaseComparisons := DependentVector.ofFn fun quarter : Quadrant =>
  Comparison.scan (phasePreparations.get quarter).edge (by decide : (0 : Rational) < 1)
    (phase_proper quarter) (phaseClearances.get quarter)

/-- The same transformed phase retains its original exact denominator domain. -/
private theorem phase_defined (quarter : Quadrant) (time : Rational) :
    (phaseCurves quarter).denominatorAt time ≠ 0 := by
  dsimp only [RationalCurve.denominatorAt]
  rewrite [phase_denominator]
  exact original_phase_defined quarter time

/-- The transformed cleared phase is the actual constant inverse-seam product of the old saved phase polynomial. -/
private theorem phase_multiple (quarter : Quadrant) (time : Rational) :
    Path.value (phasePreparations.get quarter).edge 1 time =
      (⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) *
        Path.value (QuotientTrace.traces.get quarter).output.outputPrepared.edge 1 time := by
  have actual := (phasePreparations.get quarter).value_eq 1 time (phase_defined quarter time)
  change Path.value (phasePreparations.get quarter).edge 1 time =
    Pair.scale ((phaseCurves quarter).denominatorAt time).normSq
      (⟨((phaseCurves quarter).point time).re, ((phaseCurves quarter).point time).im⟩ : Pair Rational 1) at actual
  rewrite [actual, phase_point,
    (QuotientTrace.traces.get quarter).output.outputPrepared.value_eq 1 time (original_phase_defined quarter time)]
  dsimp only [RationalCurve.denominatorAt]
  rewrite [phase_denominator]
  apply Pair.ext <;> dsimp only [Pair.scale, Prepared.position]
  all_goals simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.mul_re, Pair.mul_im]; ring1

/-- The actual cached inverse reference factor stays nonzero in its original unit quadratic coordinates. -/
private theorem phase_factor_nonzero (quarter : Quadrant) :
    (⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) ≠ 0 := by
  intro zero
  have norm := phase_factor_norm quarter
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  change (phaseFactors quarter).re = 0 at real
  change (phaseFactors quarter).im = 0 at imaginary
  dsimp only [Canonical.normSq] at norm
  rewrite [real, imaginary] at norm
  exact (by decide : ¬ ((0 : Rational) * 0 + 0 * 0 = 1)) norm

/-- The new transformed phase scan retains its full similarity to the independent original phase scan.

The actual constant factor changes absolute cuts. Both endpoint branch
corrections and the original raw normalization remain explicit.
-/
private theorem phase_readings (quarter : Quadrant) :
    let source := QuotientTrace.quotientComparisons.get quarter
    let image := phaseComparisons.get quarter
    image.traversal.turn = source.traversal.turn ∧
      image.traversal.crossings - source.traversal.crossings =
        Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction -
          Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction ∧
      (phasePreparations.get quarter).edge.doubledWinding =
        (QuotientTrace.traces.get quarter).output.outputPrepared.edge.doubledWinding -
        (Sign.Jump.signJump 1 ((phasePreparations.get quarter).edge.imagPart.eval source.interval.lower *
          ((phaseFactors quarter).im *
            (QuotientTrace.traces.get quarter).output.outputPrepared.edge.imagPart.eval source.interval.lower)) : Int) +
        Sign.Jump.signJump 1 ((phasePreparations.get quarter).edge.imagPart.eval source.interval.upper *
          ((phaseFactors quarter).im *
            (QuotientTrace.traces.get quarter).output.outputPrepared.edge.imagPart.eval source.interval.upper)) := by
  have first : (phaseComparisons.get quarter).interval.lower = 0 :=
    (phaseComparisons.get quarter).start_eq.trans (phasePreparations.get quarter).edge_start
  have last : (phaseComparisons.get quarter).interval.upper = 1 :=
    (phaseComparisons.get quarter).stop_eq.trans (phasePreparations.get quarter).edge_stop
  have original := Transition.FramePath.quotient_interval (arcPreparations.get quarter)
    (QuotientTrace.traces.get quarter) (QuotientTrace.quotientComparisons.get quarter)
  have intervals : (phaseComparisons.get quarter).interval =
      (QuotientTrace.quotientComparisons.get quarter).interval := by
    have equal (left right : Interval.Bounds) (initial : left.lower = right.lower)
        (terminal : left.upper = right.upper) : left = right := by
      cases left
      cases right
      dsimp only at initial terminal
      cases initial
      cases terminal
      rfl
    exact equal _ _ (first.trans original.1.symm) (last.trans original.2.symm)
  have proper : (QuotientTrace.quotientComparisons.get quarter).interval.lower <
      (QuotientTrace.quotientComparisons.get quarter).interval.upper := by
    rewrite [original.1, original.2]
    decide
  exact (QuotientTrace.quotientComparisons.get quarter).similarity_readings (phaseComparisons.get quarter)
    intervals proper ⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ (phase_factor_nonzero quarter)
    (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one]
      exact phase_multiple quarter time)

/-- Read the actual source form at the same retained original seam occurrence. -/
private abbrev sourceForm (quarter : Quadrant) :=
  (Reference.inputs (Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face).form

/-- Read the actual target form at that original paired seam occurrence. -/
private abbrev imageForm (quarter : Quadrant) :=
  (Reference.inputs (Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face).form

/-- The original smooth sphere form is the retained unit reference form at every actual equatorial point. -/
private theorem metric_unit (point : Point Rational)
    (unit : radiusSquared.eval (Point.environment point) = 1) : metric.formAt point = Reference.form := by
  dsimp only [Field.formAt, metric]
  rewrite [density_on_circle point unit, RationalFunction.eval_constant]
  rfl

/-- The actual cached source Jacobian determinant is one on the same original equatorial curve. -/
private theorem chart_factor (quarter : Quadrant) (time : Rational) : (QuotientTrace.data quarter time).factor = 1 := by
  rewrite [(QuotientTrace.data quarter time).factor_original,
    Transition.determinant_eval _ (boundaries.arc_overlap quarter time)]
  have unit := boundaries.arc_radius quarter time
  rewrite [radiusSquared_eval] at unit
  rewrite [unit]
  decide

/-- Both actual smooth chart metric owners read their respective retained reference forms on this equatorial pair. -/
private theorem chart_metrics (quarter : Quadrant) (time : Rational) :
    metric.formAt (boundaries.point quarter 1 time) = sourceForm quarter ∧
      Opposite.metric.formAt (QuotientTrace.data quarter time).image = imageForm quarter := by
  constructor
  · exact (metric_unit _ (boundaries.arc_radius quarter time)).trans (input_form _).symm
  · have unit := Transition.image_radius (boundaries.point quarter 1 time) (boundaries.arc_overlap quarter time)
    rewrite [boundaries.arc_radius] at unit
    have actual : radiusSquared.eval (Point.environment (QuotientTrace.data quarter time).image) = 1 := by
      rewrite [(QuotientTrace.data quarter time).image_eq, unit]
      decide
    exact (metric_unit _ actual).trans (input_form _).symm

/-- The actual original chart pullback specializes to the same two retained reference forms on the true curve. -/
private theorem chart_pullback (quarter : Quadrant) (time : Rational) :
    sourceForm quarter = (imageForm quarter).pullback (QuotientTrace.data quarter time).jacobian := by
  have actual := Transition.metric_pullback (QuotientTrace.data quarter time) (boundaries.arc_overlap quarter time)
  rewrite [(chart_metrics quarter time).1, (chart_metrics quarter time).2] at actual
  exact actual

/-- The original cached Jacobian view and its genuine pullback define the actual equatorial isometry.

The certificate adopts the same original source form as its pullback cache;
it does not extend any nonlinear parameter inverse outside its domain.
-/
private def chartIsometries (quarter : Quadrant) (time : Rational) :
    Gram.Isometry (sourceForm quarter) (imageForm quarter) (QuotientTrace.data quarter time).invertible :=
  Gram.Isometry.ofPullback 1
    ((chart_factor quarter time).symm.trans (QuotientTrace.data quarter time).factor_eq)
    (by decide) (sourceForm quarter) (chart_pullback quarter time) rfl

/-- The true reflected source velocity keeps its original physical curve owner. -/
private def sourceVectors (quarter : Quadrant) (time : Rational) : Point Rational :=
  let original := (Ordinary.curves quarter).point (1 - time)
  ⟨original.re, original.im⟩

/-- The incoming target velocity keeps its actual saved nonlinear-time curve and derived opposite sign. -/
private def imageVectors (quarter : Quadrant) (time : Rational) : Point Rational :=
  let original := (CommonTime.horizontals.get quarter).curve.point time
  ⟨-original.re, -original.im⟩

/-- The actual signed Möbius derivative supplies a positive incidence factor with the original opposite target frame. -/
private theorem mapped_velocity (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    imageVectors quarter time = Point.Vector.scale (CommonTime.speed time)
      (transform (QuotientTrace.data quarter time).jacobian (sourceVectors quarter (1 - time))) := by
  have involution : (1 : Rational) - (1 - time) = time := by ring1
  have actual := jacobian_tangent quarter time
  dsimp only [velocity] at actual
  rewrite [← Ordinary.point_original] at actual
  dsimp only [imageVectors, sourceVectors]
  rewrite [involution, actual, CommonTime.position_conjugate quarter time inside.1]
  apply Point.ext <;> dsimp only [Point.Vector.scale, Canonical.conj]
  all_goals simp only [-eq_self, -iff_self, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1

/-- The source interpolation matrix has the actual retained frame/velocity value and its original positive clearing. -/
private theorem source_frame_value (quarter : Quadrant) (time : Rational) :
    transform (sourceMatrices quarter (1 - time)) (sourceVector quarter) =
      Point.Vector.scale (CommonTime.sourceScale quarter time)
        (transform (seam quarter).source.map.matrix (sourceVectors quarter (1 - time))) := by
  have involution : (1 : Rational) - (1 - time) = time := by ring1
  rewrite [(vectors quarter).1, sourceMatrices, coefficient_action]
  have actual := source_edge_value quarter (1 - time)
  rewrite [involution] at actual
  rewrite [actual, source_matrix]
  apply Point.ext <;> dsimp only [Point.Vector.scale, transform, sourceVectors, coordinate, Canonical.conj, Pair.scale]
  all_goals rewrite [involution]; simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im]; ring1

/-- The target interpolation matrix has the same original opposite-frame/velocity reading on the genuine domain. -/
private theorem image_frame_value (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    transform (imageMatrices quarter time) (imageVector quarter) =
      Point.Vector.scale (CommonTime.imageScale quarter time)
        (transform (seam quarter).target.map.matrix (imageVectors quarter time)) := by
  rewrite [(vectors quarter).2, imageMatrices, coefficient_action]
  have actual := image_edge_value quarter time inside.1
  rewrite [actual, image_matrix]
  apply Point.ext <;> dsimp only [Point.Vector.scale, transform, imageVectors, coordinate, Canonical.conj, Pair.scale]
  all_goals
    simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Gaussian.Basic.neg_re, Gaussian.Basic.neg_im]
    ring1

/-- The original source frame's stored quadrance is the same independently derived chord quadrance two. -/
private theorem source_quadrance (quarter : Quadrant) : (seam quarter).source.quadrance = 2 := by
  have formMatrix := congrArg Gram.matrix (input_form
    (Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face)
  apply (seam quarter).source.quadrance_eq.trans
  change (sourceForm quarter).quadrance (sourceAxis quarter) = 2
  dsimp only [Gram.quadrance, Gram.pairing]
  rewrite [formMatrix]
  exact (show _ = (coordinate (sourceAxis quarter)).normSq by
    dsimp only [Reference.form, Gram.ofCoefficients, Gram.ofMatrix, coordinate, Canonical.normSq]
    ring1).trans (axis_norms quarter).1

/-- The actual original overlap Jacobian has its unit-radius complex column on the retained equator. -/
private theorem jacobian_unit (quarter : Quadrant) (time : Rational) :
    (QuotientTrace.data quarter time).jacobian =
      let point := boundaries.point quarter 1 time
      (⟨point.y * point.y - point.x * point.x, -2 * point.x * point.y,
        2 * point.x * point.y, point.y * point.y - point.x * point.x⟩ : Matrix Rational) := by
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
  exact actual

/-- The old phase polynomial keeps its original denominator clearing of that same actual Jacobian column. -/
private theorem original_phase_value (quarter : Quadrant) (time : Rational) :
    Path.value (QuotientTrace.traces.get quarter).output.outputPrepared.edge 1 time =
      Pair.scale ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq
        (⟨(QuotientTrace.data quarter time).jacobian.a,
          (QuotientTrace.data quarter time).jacobian.c⟩ : Pair Rational 1) := by
  rewrite [jacobian_unit]
  exact Transition.FramePath.quotient_value (arcPreparations.get quarter) time
    (QuotientTrace.data quarter time) (QuotientTrace.frames quarter time) (QuotientTrace.traces.get quarter)

/-- The original two arbitrary chord frames and actual Jacobian derive their genuine normalized transition column. -/
private theorem frame_phase_column (quarter : Quadrant) (time : Rational) :
    coordinate (transform (seam quarter).target.map.matrix
      (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter))) =
      (⟨2, 0⟩ : Canonical) * (phaseFactors quarter *
        (⟨(QuotientTrace.data quarter time).jacobian.a,
          (QuotientTrace.data quarter time).jacobian.c⟩ : Canonical)) := by
  have frame := chord_action (imageAxis quarter) (seam quarter).target.map.matrix
    (image_matrix quarter) (coordinate (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter)))
  change coordinate (transform (seam quarter).target.map.matrix
      (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter))) =
    (coordinate (imageAxis quarter)).conj *
      coordinate (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter)) at frame
  have original := Reference.Seams.Phase.matrix_action quarter time (coordinate (sourceAxis quarter))
  change coordinate (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter)) = _ at original
  rewrite [original, ← phase_factor_action] at frame
  have norm : (coordinate (sourceAxis quarter)).conj * coordinate (sourceAxis quarter) =
      (⟨2, 0⟩ : Canonical) := by
    have readback := chord_action (sourceAxis quarter) (seam quarter).source.map.matrix
      (source_matrix quarter) (coordinate (sourceAxis quarter))
    have saved : sourceVector quarter = transform (seam quarter).source.map.matrix (sourceAxis quarter) := by
      dsimp only [sourceVector, sourceReferenceVectors]
      exact vectorOfFn_apply _ _
    exact readback.symm.trans (congrArg coordinate (saved.symm.trans (vectors quarter).1))
  apply frame.trans
  calc
    _ = (phaseFactors quarter *
        (⟨(QuotientTrace.data quarter time).jacobian.a,
          (QuotientTrace.data quarter time).jacobian.c⟩ : Canonical)) *
      ((coordinate (sourceAxis quarter)).conj * coordinate (sourceAxis quarter)) := by ring1
    _ = _ := by rewrite [norm]; ring1

/-- Retain the actual positive ratio between the phase denominator clearing and signed Möbius speed. -/
private def phaseFrameClearing (quarter : Quadrant) (time : Rational) :=
  ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq / CommonTime.speed time

/-- The phase ratio is positive on the actual original closed interval, including both endpoints. -/
private theorem phase_frame_positive (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 < phaseFrameClearing quarter time := Fraction.Order.Field.div_pos_direct
  (Transition.FramePath.quotient_scale_positive (arcPreparations.get quarter) time (QuotientTrace.traces.get quarter))
  (CommonTime.speed_positive time inside.1)

/-- The transformed phase scanner reads the genuine signed normalized frame-isometry column.

The original inverse-seam factor, actual Jacobian, retained source quadrance,
positive denominator ratio and genuine Möbius speed derive this coefficient.
-/
private theorem phase_frame_reading (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Path.value (phasePreparations.get quarter).edge 1 time =
      Pair.scale (phaseFrameClearing quarter time) (Pair.scale (CommonTime.speed time)
        (Pair.scale (seam quarter).source.quadrance⁻¹
          (⟨(transform (seam quarter).target.map.matrix
              (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter))).x,
            (transform (seam quarter).target.map.matrix
              (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter))).y⟩ : Pair Rational 1))) := by
  have frame := frame_phase_column quarter time
  have real := congrArg Canonical.re frame
  have imaginary := congrArg Canonical.im frame
  change (transform (seam quarter).target.map.matrix
      (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter))).x = _ at real
  change (transform (seam quarter).target.map.matrix
      (transform (QuotientTrace.data quarter time).jacobian (sourceAxis quarter))).y = _ at imaginary
  have cancel := Fraction.Field.div_mul_cancel_of_ne
    ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq
    (CommonTime.speed time) (CommonTime.speed_positive time inside.1).ne'
  have half := Fraction.Field.inv_mul_cancel (2 : Rational) (by decide)
  have scalar : phaseFrameClearing quarter time * CommonTime.speed time * (2⁻¹ * 2) =
      ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq := by
    dsimp only [phaseFrameClearing]
    rewrite [cancel, half]
    exact Fraction.Field.mul_one_direct _
  have paid (value : Rational) : phaseFrameClearing quarter time * CommonTime.speed time *
      (2⁻¹ * (2 * value)) =
        ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq * value := by
    calc
      _ = (phaseFrameClearing quarter time * CommonTime.speed time * (2⁻¹ * 2)) * value := by ring1
      _ = _ := congrArg (fun scalar : Rational => scalar * value) scalar
  rewrite [phase_multiple, original_phase_value, source_quadrance, real, imaginary]
  apply Pair.ext <;> dsimp only [Pair.scale]
  all_goals simp only [Gaussian.Basic.mul_re, Gaussian.Basic.mul_im, Pair.mul_re, Pair.mul_im]
  · have actual := paid ((phaseFactors quarter).re * (QuotientTrace.data quarter time).jacobian.a -
      (phaseFactors quarter).im * (QuotientTrace.data quarter time).jacobian.c)
    exact (show _ = ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq *
        ((phaseFactors quarter).re * (QuotientTrace.data quarter time).jacobian.a -
          (phaseFactors quarter).im * (QuotientTrace.data quarter time).jacobian.c) by ring1).trans
      (actual.symm.trans (by ring1))
  · have actual := paid ((phaseFactors quarter).re * (QuotientTrace.data quarter time).jacobian.c +
      (phaseFactors quarter).im * (QuotientTrace.data quarter time).jacobian.a)
    exact (show _ = ((QuotientTrace.traces.get quarter).output.outputCurve.denominatorAt time).normSq *
        ((phaseFactors quarter).re * (QuotientTrace.data quarter time).jacobian.c +
          (phaseFactors quarter).im * (QuotientTrace.data quarter time).jacobian.a) by ring1).trans
      (actual.symm.trans (by ring1))

/-- The actual three independent scans derive the genuine reflected frame-incidence law on each equatorial pair.

Both leaves, all original chart/frame owners and the transformed phase scan
remain operands. The full lift, both endpoint carries and the raw correction
come from their actual geometric matrix/velocity readbacks.
-/
private theorem frame_readings (quarter : Quadrant) :
    let source := sourceComparison quarter
    let image := imageComparison quarter
    let phase := phaseComparisons.get quarter
    image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
      image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
        Direction.carry (by decide : (0 : Rational) < 1)
          phase.traversal.terminal.direction source.traversal.initial.direction -
        Direction.carry (by decide : (0 : Rational) < 1)
          phase.traversal.initial.direction source.traversal.terminal.direction ∧
      (imagePhysical quarter).doubledWinding = (phasePreparations.get quarter).edge.doubledWinding -
        (sourcePhysical quarter).doubledWinding -
        (Sign.Jump.signJump 1 ((imagePhysical quarter).imagPart.eval image.interval.lower *
          ((phasePreparations.get quarter).edge.imagPart.eval image.interval.lower *
            (sourcePhysical quarter).imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 ((imagePhysical quarter).imagPart.eval image.interval.upper *
          ((phasePreparations.get quarter).edge.imagPart.eval image.interval.upper *
            (sourcePhysical quarter).imagPart.eval source.interval.lower)) := by
  have phaseInterval : (phaseComparisons.get quarter).interval =
      (comparison (imageLeaves.get quarter).originalComparisons (.boundary ⟨3, by decide⟩)).interval := by
    have phaseFirst := (phaseComparisons.get quarter).start_eq.trans (phasePreparations.get quarter).edge_start
    have phaseLast := (phaseComparisons.get quarter).stop_eq.trans (phasePreparations.get quarter).edge_stop
    have imageFirst := (imageComparison quarter).start_eq.trans (physical_units quarter).2.2.1
    have imageLast := (imageComparison quarter).stop_eq.trans (physical_units quarter).2.2.2
    have equal (left right : Interval.Bounds) (initial : left.lower = right.lower)
        (terminal : left.upper = right.upper) : left = right := by
      cases left
      cases right
      dsimp only at initial terminal
      cases initial
      cases terminal
      rfl
    exact equal _ _ (phaseFirst.trans imageFirst.symm) (phaseLast.trans imageLast.symm)
  dsimp only [sourceComparison, imageComparison]
  apply Strip.physical_readings_of_frames (source_realization quarter) (image_realization quarter)
    (sourceLeaves.get quarter) (imageLeaves.get quarter)
    (source_leaf_original quarter).1 (image_leaf_original quarter).1 rfl rfl (by decide : (0 : Rational) < 1)
    (sourceLeaves.get quarter).originalComparisons (imageLeaves.get quarter).originalComparisons
    (phaseComparisons.get quarter) phaseInterval
    (fun _ _ => sourceForm quarter) (fun _ _ => imageForm quarter)
    (fun _ _ => Reference.common.maps.get
      (Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face)
    (fun _ _ => Reference.common.maps.get
      (Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face)
    (fun _ => sourceAxis quarter) (fun _ => imageAxis quarter)
    (fun _ _ => (seam quarter).source) (fun _ _ => (seam quarter).target)
    (fun time _ => (QuotientTrace.data quarter time).invertible)
    (fun time _ => chartIsometries quarter time)
    (fun time _ => by
      rewrite [reference_factor, reference_factor]
      change (1 : Rational) = 1 * 1
      decide)
    (sourceVectors quarter) (imageVectors quarter) CommonTime.speed
    (mapped_velocity quarter)
    (phaseFrameClearing quarter) (CommonTime.sourceScale quarter) (CommonTime.imageScale quarter)
    (phase_frame_positive quarter) (fun time _ => CommonTime.sourceScale_positive quarter time)
    (fun time inside => (by decide : (0 : Rational) < 1).trans_le
      (CommonTime.denominator_lower quarter time inside.1))
    (phase_frame_reading quarter)
  · intro time _
    have scalar : (0 : Rational) + (1 - time) * (1 - 0) = 1 - time := by ring1
    change transform (sourceMatrices quarter (0 + (1 - time) * (1 - 0))) (sourceVector quarter) = _
    rewrite [scalar]
    exact source_frame_value quarter time
  · intro time inside
    have scalar : (0 : Rational) + time * (1 - 0) = time := by ring1
    change transform (imageMatrices quarter (0 + time * (1 - 0))) (imageVector quarter) = _
    rewrite [scalar]
    exact image_frame_value quarter time inside

/-- The transformed phase retains the independent original clockwise half turn rather than a zero residual. -/
private theorem phase_turn (quarter : Quadrant) : (phaseComparisons.get quarter).traversal.turn =
    (Lifted.halfTurn (by decide : (0 : Rational) < 1)).inverse :=
  (phase_readings quarter).1.trans
    (Transition.FramePath.quotient_quarter_turn (arcPreparations.get quarter)
      (QuotientTrace.traces.get quarter) (QuotientTrace.quotientComparisons.get quarter))

end Purelib.Examples.Geometry.Sphere.Reference.Seams.EquatorialStrips

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam)
open Purelib.Topology.Surface.Triangulation

/-- This exact type retains the original same-face metric/map and actual signed axis. -/
@[expose] public def At (reversed : Bool) (occurrence : Corner Octahedron.owner) :=
  Gram.Frame (inputs occurrence.face).form (common.maps.get occurrence.face)
    (if reversed then opposite ((realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)
      else (realization.face occurrence.face).triangle.edgeVectorAt occurrence.position)

/-- The original equatorial cell determines its genuine source face. -/
@[expose] public def sourceFace (quadrant : Fin 4) : Fin 8 :=
  (Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quadrant) false).face

/-- The same cell retains its genuine opposite-target face. -/
@[expose] public def imageFace (quadrant : Fin 4) : Fin 8 :=
  (Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quadrant) true).face

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Data.Gaussian.Basic (Canonical)

/-- The position-one occurrence selects its original source or opposite-target chord frame. -/
@[expose] public def entry (face : Fin 8) : Fin Octahedron.owner.internalEdges.length × Bool :=
  match Octahedron.surface.incidence.slot ⟨face, 1⟩ with
  | .interior cell reversed => ⟨cell, reversed⟩
  | .boundary impossible => Fin.elim0 impossible

/-- The selected chord cell retains its same checked face-corner occurrence. -/
private theorem entry_original (face : Fin 8) :
    Slot.interior (entry face).1 (entry face).2 = Octahedron.surface.incidence.slot ⟨face, 1⟩ := by
  dsimp only [entry]
  cases original : Octahedron.surface.incidence.slot ⟨face, 1⟩ with
  | interior cell reversed => rfl
  | boundary impossible => exact Fin.elim0 impossible

/-- The original incidence recovers the same face and its actual position-one axis. -/
public theorem corner_original (face : Fin 8) :
    Seam.sourceCorner (surface := Octahedron.surface) (entry face).1 (entry face).2 = ⟨face, 1⟩ :=
  (congrArg Octahedron.surface.incidence.corner (entry_original face)).trans
    (Octahedron.surface.incidence.corner_slot ⟨face, 1⟩)

/-- The per-face chord view selects the old full frame and transports only its corner index. -/
@[expose] public def selected (face : Fin 8) : At (entry face).2 ⟨face, 1⟩ :=
  Eq.ndrec (motive := At (entry face).2) (bank.frame (entry face).1 (entry face).2) (corner_original face)

/-- The complete selected record is the same original source or opposite-target frame pointer. -/
private theorem selected_original (face : Fin 8) :
    HEq (selected face) (bank.frame (entry face).1 (entry face).2) := by
  have transported {first last : Corner Octahedron.owner} (reversed : Bool) (same : first = last)
      (original : At reversed first) : HEq (Eq.ndrec (motive := At reversed) original same) original := by
    cases same
    rfl
  exact transported (entry face).2 (corner_original face) (bank.frame (entry face).1 (entry face).2)

/-- Projecting the actual transported frame reads the same retained original matrix. -/
private theorem selected_matrix (face : Fin 8) :
    (selected face).map.matrix = (bank.frame (entry face).1 (entry face).2).map.matrix := by
  have transported {first last : Corner Octahedron.owner} (reversed : Bool) (same : first = last)
      (original : At reversed first) :
      (Eq.ndrec (motive := At reversed) original same).map.matrix = original.map.matrix := by
    cases same
    rfl
  exact transported (entry face).2 (corner_original face) (bank.frame (entry face).1 (entry face).2)

/-- Retain all eight same original chord-frame pointers before subsequent coefficient or corner producers. -/
@[expose] public def frames : DependentVector (fun face : Fin 8 => At (entry face).2 ⟨face, 1⟩) :=
  .ofFn selected

/-- Every cached chord frame preserves the complete original retained source or opposite-target record. -/
private theorem frames_original (face : Fin 8) :
    HEq (frames.get face) (bank.frame (entry face).1 (entry face).2) :=
  (heq_of_eq (DependentVector.ofFn_get selected face)).trans (selected_original face)

/-- The true source face selects the same original equatorial forward cell. -/
public theorem source_entry (quadrant : Quadrant) :
    entry (sourceFace quadrant) = ⟨equatorialCell quadrant, false⟩ := by
  have corner : (⟨sourceFace quadrant, 1⟩ : Corner Octahedron.owner) =
      Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quadrant) false := by
    dsimp only [sourceFace]
    rewrite [source_corner]
    rfl
  dsimp only [entry]
  rewrite [corner]
  change (match Octahedron.surface.incidence.slot
    (Octahedron.surface.incidence.corner (.interior (equatorialCell quadrant) false)) with
      | .interior cell reversed => (⟨cell, reversed⟩ : Fin Octahedron.owner.internalEdges.length × Bool)
      | .boundary impossible => Fin.elim0 impossible) = _
  rewrite [Octahedron.surface.incidence.slot_corner]
  rfl

/-- The true opposite face selects the same original reversed equatorial cell. -/
public theorem image_entry (quadrant : Quadrant) :
    entry (imageFace quadrant) = ⟨equatorialCell quadrant, true⟩ := by
  have corner : (⟨imageFace quadrant, 1⟩ : Corner Octahedron.owner) =
      Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quadrant) true := by
    dsimp only [imageFace]
    rewrite [show Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quadrant) true =
      Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quadrant) false from rfl, target_corner]
    rfl
  dsimp only [entry]
  rewrite [corner]
  change (match Octahedron.surface.incidence.slot
    (Octahedron.surface.incidence.corner (.interior (equatorialCell quadrant) true)) with
      | .interior cell reversed => (⟨cell, reversed⟩ : Fin Octahedron.owner.internalEdges.length × Bool)
      | .boundary impossible => Fin.elim0 impossible) = _
  rewrite [Octahedron.surface.incidence.slot_corner]
  rfl

/-- Source adoption keeps the same complete frame, rather than constructing a common replacement. -/
private theorem source_original (quadrant : Quadrant) :
    HEq (frames.get (sourceFace quadrant)) (bank.frame (equatorialCell quadrant) false) := by
  apply (frames_original (sourceFace quadrant)).trans
  rewrite [source_entry]
  rfl

/-- Opposite-target adoption retains the exact original signed axis and complete cached frame. -/
private theorem image_original (quadrant : Quadrant) :
    HEq (frames.get (imageFace quadrant)) (bank.frame (equatorialCell quadrant) true) := by
  apply (frames_original (imageFace quadrant)).trans
  rewrite [image_entry]
  rfl

/-- The common source chord-frame matrix is literally the retained local strip-frame matrix. -/
public theorem source_matrix (quadrant : Quadrant) :
    (frames.get (sourceFace quadrant)).map.matrix = (bank.frame (equatorialCell quadrant) false).map.matrix := by
  rewrite [show frames.get (sourceFace quadrant) = selected (sourceFace quadrant)
    from DependentVector.ofFn_get selected (sourceFace quadrant), selected_matrix, source_entry]
  rfl

/-- The common image frame uses the original opposite-target strip matrix without an extra phase. -/
private theorem image_matrix (quadrant : Quadrant) :
    (frames.get (imageFace quadrant)).map.matrix = (bank.frame (equatorialCell quadrant) true).map.matrix := by
  rewrite [show frames.get (imageFace quadrant) = selected (imageFace quadrant)
    from DependentVector.ofFn_get selected (imageFace quadrant), selected_matrix, image_entry]
  rfl

/-- The same cached source reference is its genuine vector in the adopted per-face chord frame. -/
public theorem source_reference (quadrant : Quadrant) :
    EquatorialStrips.sourceVector quadrant =
      transform (frames.get (sourceFace quadrant)).map.matrix (EquatorialStrips.sourceAxis quadrant) := by
  rewrite [source_matrix]
  dsimp only [EquatorialStrips.sourceVector, EquatorialStrips.sourceReferenceVectors]
  rewrite [vectorOfFn_apply]
  rfl

/-- The actual opposite target reference keeps its original vector and adopted same-face chord matrix. -/
public theorem image_reference (quadrant : Quadrant) :
    EquatorialStrips.imageVector quadrant =
      transform (frames.get (imageFace quadrant)).map.matrix (EquatorialStrips.imageAxis quadrant) := by
  rewrite [image_matrix]
  dsimp only [EquatorialStrips.imageVector, EquatorialStrips.imageReferenceVectors]
  rewrite [vectorOfFn_apply]
  rfl

/-- The complete original source interpolation is already in the adopted common chord-frame coordinates. -/
private theorem source_realization (quadrant : Quadrant) (point : Canonical) :
    Grid.image (EquatorialStrips.sourceCoordinates quadrant 0) (EquatorialStrips.sourceCoordinates quadrant 1) point =
      transform (Matrix.identityInterpolation
        (EquatorialStrips.sourceMatrices quadrant point.im) point.re)
        (transform (frames.get (sourceFace quadrant)).map.matrix (EquatorialStrips.sourceAxis quadrant)) :=
  (EquatorialStrips.source_realization quadrant point).trans
    (congrArg (transform (Matrix.identityInterpolation
      (EquatorialStrips.sourceMatrices quadrant point.im) point.re)) (source_reference quadrant))

/-- The original nonlinear-time image interpolation retains the same opposite-target common frame. -/
private theorem image_realization (quadrant : Quadrant) (point : Canonical) :
    Grid.image (EquatorialStrips.imageCoordinates quadrant 0) (EquatorialStrips.imageCoordinates quadrant 1) point =
      transform (Matrix.identityInterpolation
        (EquatorialStrips.imageMatrices quadrant point.im) point.re)
        (transform (frames.get (imageFace quadrant)).map.matrix (EquatorialStrips.imageAxis quadrant)) :=
  (EquatorialStrips.image_realization quadrant point).trans
    (congrArg (transform (Matrix.identityInterpolation
      (EquatorialStrips.imageMatrices quadrant point.im) point.re)) (image_reference quadrant))

/-- Read the exact existing coordinate tables of either original oriented equatorial occurrence. -/
@[expose] public def coordinates (quadrant : Quadrant) : Bool → VectorData (Sparse Rational 2) 2
  | false => EquatorialStrips.sourceCoordinates quadrant
  | true => EquatorialStrips.imageCoordinates quadrant

/-- Adopt the complete original leaf pointer in the same common chord-frame occurrence container. -/
private def leaves (quadrant : Quadrant) : (reversed : Bool) →
    Grid.LeafData (coordinates quadrant reversed 0) (coordinates quadrant reversed 1) Box.unit ((1 / 2) ^ 2)
  | false => EquatorialStrips.sourceLeaves.get quadrant
  | true => EquatorialStrips.imageLeaves.get quadrant

/-- The source adoption preserves every original vertex, path, scan and pivot certificate as a complete value. -/
private theorem source_leaf_original (quadrant : Quadrant) :
    leaves quadrant false = EquatorialStrips.sourceLeaves.get quadrant := rfl

/-- The opposite-target adoption preserves its complete same original leaf and all six scan controllers. -/
private theorem image_leaf_original (quadrant : Quadrant) :
    leaves quadrant true = EquatorialStrips.imageLeaves.get quadrant := rfl

/-- Every source controller in the common-frame bank is the same complete original retained comparison. -/
private theorem source_comparison_original (quadrant : Quadrant) (slot : Fin 6) :
    HEq ((leaves quadrant false).originalComparisons.get slot)
      ((EquatorialStrips.sourceLeaves.get quadrant).originalComparisons.get slot) := HEq.rfl

/-- Every opposite-target controller keeps its original path index and complete saved value. -/
private theorem image_comparison_original (quadrant : Quadrant) (slot : Fin 6) :
    HEq ((leaves quadrant true).originalComparisons.get slot)
      ((EquatorialStrips.imageLeaves.get quadrant).originalComparisons.get slot) := HEq.rfl

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform opposite displacement)
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam CommonParameter)
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Geometry.Rational (Box)

/-- Retain the actual eight radial internal-cell indices in their original checked incidence order. -/
@[expose] public def cells : VectorData (Fin Octahedron.owner.internalEdges.length) 8 := vectorOfFn fun index =>
  Cells.edgeIndex ⟨if index.val < 4 then 2 * index.val else index.val + 4,
    by have bounded := index.isLt; split <;> omega0⟩

/-- Read the actual original source corner of one retained radial internal cell. -/
public abbrev sourceCorner (index : Fin 8) :=
  Seam.sourceCorner (surface := Octahedron.surface) (cells index) false

/-- Read the paired original target corner without replacing its local chart or orientation. -/
public abbrev imageCorner (index : Fin 8) :=
  Seam.targetCorner (surface := Octahedron.surface) (cells index) false

/-- Read the same original source and opposite-target ray frames retained by a radial seam. -/
private abbrev seam (index : Fin 8) := bank.seams.get (cells index)

/-- Every selected actual occurrence is radial, and both original faces remain in their same physical chart. -/
public theorem radial (index : Fin 8) : (sourceCorner index).position.val ≠ 1 ∧
    (imageCorner index).position.val ≠ 1 ∧
      ((sourceCorner index).face.val < 4 ↔ (imageCorner index).face.val < 4) :=
  (by decide : ∀ index : Fin 8, (sourceCorner index).position.val ≠ 1 ∧
    (imageCorner index).position.val ≠ 1 ∧
      ((sourceCorner index).face.val < 4 ↔ (imageCorner index).face.val < 4)) index

/-- The original same-chart radial pairs exchange their actual coordinate endpoints, not merely ambient labels. -/
private theorem endpoints (index : Fin 8) :
    Cells.cornerPoint (imageCorner index) = Cells.cornerPoint (sourceCorner index).next ∧
      Cells.cornerPoint (imageCorner index).next = Cells.cornerPoint (sourceCorner index) :=
  (by decide : ∀ index : Fin 8,
    Cells.cornerPoint (imageCorner index) = Cells.cornerPoint (sourceCorner index).next ∧
      Cells.cornerPoint (imageCorner index).next = Cells.cornerPoint (sourceCorner index)) index

/-- Read an original native face edge with its complete unchanged triangle and bounded corner indices. -/
public abbrev referenceEdge (corner : Corner Octahedron.owner) : Point Rational :=
  (Reference.realization.face corner.face).triangle.edgeVectorAt corner.position

/-- Read the actual source axis from its same original face triangle cache. -/
private def sourceAxis (index : Fin 8) : Point Rational :=
  referenceEdge (sourceCorner index)

/-- Read the opposite of the actual paired outgoing target axis from its original cache. -/
private def imageAxis (index : Fin 8) : Point Rational :=
  opposite (referenceEdge (imageCorner index))

/-- Each retained native reference edge reads its actual original coordinate endpoints. -/
private theorem reference_edge (corner : Corner Octahedron.owner) :
    referenceEdge corner =
      displacement (Cells.cornerPoint corner) (Cells.cornerPoint corner.next) := by
  dsimp only [referenceEdge]
  rewrite [(Reference.realization.face corner.face).edgeVector_readback,
    Curved.input_points, Reference.point_original, Reference.point_original]
  rfl

/-- All eight actual source/opposite-target axes agree and retain their true native unit quadrance. -/
private theorem axes (index : Fin 8) : sourceAxis index = imageAxis index ∧
    (sourceAxis index).x ^ 2 + (sourceAxis index).y ^ 2 = 1 := by
  dsimp only [sourceAxis, imageAxis]
  rewrite [reference_edge, reference_edge]
  exact (by decide : ∀ index : Fin 8,
    displacement (Cells.cornerPoint (sourceCorner index)) (Cells.cornerPoint (sourceCorner index).next) =
      opposite (displacement (Cells.cornerPoint (imageCorner index)) (Cells.cornerPoint (imageCorner index).next)) ∧
    (displacement (Cells.cornerPoint (sourceCorner index)) (Cells.cornerPoint (sourceCorner index).next)).x ^ 2 +
      (displacement (Cells.cornerPoint (sourceCorner index)) (Cells.cornerPoint (sourceCorner index).next)).y ^ 2 = 1)
    index

/-- Every actual retained native reference form remains the original unit coefficient owner. -/
public theorem input_form (face : Fin 8) : (Reference.inputs face).form = Reference.form := by
  dsimp only [Reference.inputs]
  rewrite [vectorOfFn_apply]
  rfl

/-- The original positive common-parameter map retains its genuine unit factor. -/
public theorem reference_factor (face : Fin 8) : (Reference.common.maps.get face).factor = 1 :=
  CommonParameter.ofConstant_factor _ Reference.parameters face

/-- The two separate original native frames have equal maps because their true metrics, factors and axes agree. -/
private theorem frame_same (index : Fin 8) : (seam index).source.map = (seam index).target.map := by
  exact (Gram.Frame.map_congr (seam index).source (seam index).target
    ((input_form _).trans (input_form _).symm)
    ((reference_factor _).trans (reference_factor _).symm) (axes index).1.symm).symm

/-- The actual original cached radial transition is identity in its own native source/opposite-target coordinates. -/
private theorem transition_matrix (index : Fin 8) : (bank.map (cells index) false).matrix = Matrix2.identity :=
  congrArg Matrix2.Invertible.matrix ((seam index).transition.map_eq_identity (frame_same index))

/-- Read an original chart coordinate in the same Gaussian curve carrier. -/
private abbrev coordinate (point : Point Rational) : Canonical := ⟨point.x, point.y⟩

/-- Each original radial curve is its same true reference segment with the original coordinate endpoints. -/
private theorem curve_segment (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    Cells.boundaryCurve boundaries corner =
      Line.segment (coordinate (Cells.cornerPoint corner)) (coordinate (Cells.cornerPoint corner.next)) := by
  rewrite [Curved.radial_reference corner.face corner.position radial]
  dsimp only [Curved.referencePoint]
  rewrite [Curved.input_points, Reference.point_original, Reference.point_original]
  rfl

/-- All eight original same-chart radial positions meet under their true affine reversal, including pole endpoints. -/
private theorem point_incidence (index : Fin 8) (time : Rational) :
    (Cells.boundaryCurve boundaries (imageCorner index)).point (1 - time) =
      (Cells.boundaryCurve boundaries (sourceCorner index)).point time := by
  rewrite [curve_segment _ (radial index).1, curve_segment _ (radial index).2.1,
    (endpoints index).1, (endpoints index).2]
  exact (Line.segment_reverse _ _ (1 - time)).trans
    (congrArg (fun value : Rational => (Line.segment _ _).point value) (by ring1))

/-- Select only the existing outgoing or incoming radial differential tangent at its actual original corner. -/
private def velocity (corner : Corner Octahedron.owner) (time : Rational) : Canonical :=
  if corner.position.val = 0 then (Curved.Corners.radials.get (Cells.quadrant corner.face)).1.tangent time
  else (Curved.Corners.radials.get (Cells.quadrant corner.face)).2.tangent time

/-- The same saved formal radial differential reads its actual original outgoing reference edge at every time. -/
private theorem velocity_value (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1)
    (time : Rational) : velocity corner time = coordinate (referenceEdge corner) := by
  rcases corner with ⟨face, position⟩
  have choices : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases choices position with rfl | rfl | rfl
  · dsimp only [velocity]
    rewrite [ite_eq_left (by decide), boundaries.radial_out_tangent, reference_edge ⟨face, 0⟩]
    change Sector.base (Cells.quadrant face) = coordinate
      (displacement (⟨0, 0⟩ : Point Rational) (Quadrant.axis (Cells.quadrant face)))
    apply Canonical.ext <;> dsimp only [coordinate, displacement, Sector.base] <;> ring1
  · exact False.elim (radial rfl)
  · dsimp only [velocity]
    rewrite [ite_eq_right (by decide), boundaries.radial_in_tangent, reference_edge ⟨face, 2⟩]
    change -(Sector.base (Quadrant.next (Cells.quadrant face))) = coordinate
      (displacement (Quadrant.axis (Quadrant.next (Cells.quadrant face))) (⟨0, 0⟩ : Point Rational))
    apply Canonical.ext
    · change -(Quadrant.axis (Quadrant.next (Cells.quadrant face))).x =
        0 - (Quadrant.axis (Quadrant.next (Cells.quadrant face))).x
      ring1
    · change -(Quadrant.axis (Quadrant.next (Cells.quadrant face))).y =
        0 - (Quadrant.axis (Quadrant.next (Cells.quadrant face))).y
      ring1

/-- The actual target tangent at reversed time is opposite the source tangent before applying the chain factor. -/
private theorem velocity_incidence (index : Fin 8) (time : Rational) :
    velocity (imageCorner index) (1 - time) = -velocity (sourceCorner index) time := by
  rewrite [velocity_value _ (radial index).1, velocity_value _ (radial index).2.1]
  change coordinate (referenceEdge (imageCorner index)) = -coordinate (sourceAxis index)
  rewrite [(axes index).1]
  apply Canonical.ext
  · change (referenceEdge (imageCorner index)).x = -(-(referenceEdge (imageCorner index)).x)
    ring1
  · change (referenceEdge (imageCorner index)).y = -(-(referenceEdge (imageCorner index)).y)
    ring1

/-- The true reflected target derivative retains its separate negative affine chain factor. -/
private theorem reflected_velocity (index : Fin 8) (time : Rational) :
    velocity (imageCorner index) (1 - time) * (⟨-1, 0⟩ : Canonical) =
      velocity (sourceCorner index) time := by
  rewrite [velocity_incidence]
  apply Canonical.ext
  · change (-(velocity (sourceCorner index) time).re) * (-1) -
        (-(velocity (sourceCorner index) time).im) * 0 = (velocity (sourceCorner index) time).re
    ring1
  · change (-(velocity (sourceCorner index) time).re) * 0 +
        (-(velocity (sourceCorner index) time).im) * (-1) = (velocity (sourceCorner index) time).im
    ring1

/-- Read the genuinely varying physical metric factor at the actual original source radial point. -/
@[expose] public def scale (index : Fin 8) (time : Rational) : Rational :=
  density.eval (Point.environment
    (⟨((Cells.boundaryCurve boundaries (sourceCorner index)).point time).re,
      ((Cells.boundaryCurve boundaries (sourceCorner index)).point time).im⟩ : Point Rational))

/-- The actual radial physical metric factor is positive throughout its original domain, including the pole. -/
private theorem scale_positive (index : Fin 8) (time : Rational) : 0 < scale index time := density_positive _

/-- The original sphere coefficient field is its positive conformal multiple of the native unit form at every point. -/
private theorem physical_metric (point : Point Rational) : (metric.formAt point).matrix =
    Matrix2.scalarScale (density.eval (Point.environment point)) Matrix2.identity := by
  dsimp only [Field.formAt, metric]
  rewrite [Purelib.RationalFunctions.Multivariate.RationalFunction.eval_constant]
  apply Matrix2.ext <;> dsimp only [Gram.ofCoefficients, Gram.ofMatrix, Matrix2.scalarScale, Matrix2.identity]
  all_goals ring1

/-- Each original radial source frame retains its actual unit axis quadrance. -/
private theorem source_quadrance (index : Fin 8) : (seam index).source.quadrance = 1 := by
  have actual := (seam index).source.quadrance_eq
  change (seam index).source.quadrance =
    (Reference.inputs (sourceCorner index).face).form.quadrance (sourceAxis index) at actual
  have unit : Reference.form.quadrance (sourceAxis index) =
      (sourceAxis index).x ^ 2 + (sourceAxis index).y ^ 2 := by
    dsimp only [Reference.form, Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
    ring1
  have original := congrArg (fun form : Gram Rational => form.quadrance (sourceAxis index))
    (input_form (sourceCorner index).face)
  exact actual.trans (original.trans (unit.trans (axes index).2))

/-- Read the original native source frame on its own actual retained radial velocity. -/
public def sourceVectorAt (index : Fin 8) : Point Rational :=
  transform (seam index).source.map.matrix (sourceAxis index)

/-- Read the original opposite-target frame on the oriented target velocity, before reflection of time. -/
public def imageVectorAt (index : Fin 8) : Point Rational :=
  opposite (transform (seam index).target.map.matrix (imageAxis index))

/-- Every original radial source frame derives the same positive real unit coordinate. -/
public theorem source_vector (index : Fin 8) : sourceVectorAt index = (⟨1, 0⟩ : Point Rational) := by
  have actual : sourceVectorAt index = (⟨(seam index).source.quadrance, 0⟩ : Point Rational) :=
    (seam index).source.axis_readback
  exact actual.trans (congrArg (fun value : Rational => (⟨value, 0⟩ : Point Rational)) (source_quadrance index))

/-- Every original oriented target velocity derives the same negative real coordinate in its cached opposite frame. -/
public theorem image_vector (index : Fin 8) : imageVectorAt index = (⟨-1, 0⟩ : Point Rational) := by
  have actual : imageVectorAt index = opposite (⟨(seam index).target.quadrance, 0⟩ : Point Rational) :=
    congrArg opposite (seam index).target.axis_readback
  have quadrance := (seam index).transition.quadrance_eq.symm.trans (source_quadrance index)
  exact actual.trans (congrArg (fun value : Rational => opposite (⟨value, 0⟩ : Point Rational)) quadrance)

/-- Retain one actual source coordinate value shared by the eight proved identical numeric radial realizations. -/
public def sourceVector : Point Rational := sourceVectorAt 0

/-- Retain one actual target coordinate value shared by the eight proved identical numeric radial realizations. -/
public def imageVector : Point Rational := imageVectorAt 0

/-- The shared numeric source value is derived from the actual original frame, rather than chosen as a reference ray. -/
private theorem source_vector_original (index : Fin 8) : sourceVectorAt index = sourceVector :=
  (source_vector index).trans (source_vector 0).symm

/-- The shared numeric image value preserves the separate original target frame of each actual occurrence. -/
private theorem image_vector_original (index : Fin 8) : imageVectorAt index = imageVector :=
  (image_vector index).trans (image_vector 0).symm

/-- The normalized native radial matrix family is the identity, with the physical conformal factor kept separately. -/
@[expose] public def matrices (_time : Rational) : Matrix2 Rational := Matrix2.identity

/-- Build the actual polynomial interpolation from the retained native matrix and radial vector tables. -/
public def coordinates (vector : Point Rational) : VectorData (Sparse Rational 2) 2 :=
  coefficients (Matrix2.map Sparse.constant Matrix2.identity)
    ⟨Sparse.constant vector.x, Sparse.constant vector.y⟩

/-- The polynomial tables read the same full interpolation of the normalized radial matrix on its actual vector. -/
public theorem realization (vector : Point Rational) : Strip.Realization matrices vector (coordinates vector) := by
  intro point
  have actual := coefficients_value (Matrix2.map Sparse.constant Matrix2.identity)
    (⟨Sparse.constant vector.x, Sparse.constant vector.y⟩ : Point (Sparse Rational 2)) point
  dsimp only [coordinates]
  rewrite [actual]
  dsimp only [Matrix2.map]
  repeat rewrite [Sparse.eval_constant]
  rfl

/-- The genuine normalized radial matrix family has zero displacement from identity throughout the whole box. -/
public theorem displacement_zero (point : Canonical) (_inside : Box.unit.Contains point) :
    ((matrices point.im).a - 1) ^ 2 + (matrices point.im).b ^ 2 + (matrices point.im).c ^ 2 +
      ((matrices point.im).d - 1) ^ 2 ≤ 0 := by
  change ((1 : Rational) - 1) ^ 2 + 0 ^ 2 + 0 ^ 2 + (1 - 1) ^ 2 ≤ 0
  decide

/-- Materialize the positive-ray radial interpolation leaf and its six independent saved comparisons once. -/
public def sourceLeaf :=
  Strip.prepare Box.unit matrices sourceVector (coordinates sourceVector) (realization sourceVector)
    1 (by dsimp only [sourceVector]; rewrite [source_vector 0]; decide)
    (by decide) rfl (by decide) 0 displacement_zero (by decide)

/-- Materialize the negative-ray radial interpolation leaf and its six independent saved comparisons once. -/
public def imageLeaf :=
  Strip.prepare Box.unit matrices imageVector (coordinates imageVector) (realization imageVector)
    1 (by dsimp only [imageVector]; rewrite [image_vector 0]; decide)
    (by decide) rfl (by decide) 0 displacement_zero (by decide)

/-- Read the same retained source physical-side path from its original constructed leaf. -/
private abbrev sourcePhysical := path sourceLeaf.val.originalPaths (.boundary ⟨3, by decide⟩)

/-- Read the same retained oriented target physical-side path from its original constructed leaf. -/
private abbrev imagePhysical := path imageLeaf.val.originalPaths (.boundary ⟨3, by decide⟩)

/-- Adopt the already constructed source physical comparison without rebuilding its scan or path. -/
public def sourceComparison := comparison sourceLeaf.val.originalComparisons (.boundary ⟨3, by decide⟩)

/-- Adopt the already constructed image physical comparison without rebuilding its scan or path. -/
public def imageComparison := comparison imageLeaf.val.originalComparisons (.boundary ⟨3, by decide⟩)

/-- The source physical path is the actual native frame reading of every retained radial source velocity. -/
private theorem source_physical (index : Fin 8) (time : Rational) :
    Path.value sourcePhysical 1 time =
      (⟨(sourceVectorAt index).x, (sourceVectorAt index).y⟩ : Pair Rational 1) := by
  have actual := Strip.physical_value (realization sourceVector) sourceLeaf.val sourceLeaf.property rfl time
  rewrite [source_vector_original index]
  exact actual.trans (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (Point.Vector.transform_identity sourceVector))

/-- The target physical path retains the oriented target tangent, with no reflected-derivative sign inserted. -/
private theorem image_physical (index : Fin 8) (time : Rational) :
    Path.value imagePhysical 1 time =
      (⟨(imageVectorAt index).x, (imageVectorAt index).y⟩ : Pair Rational 1) := by
  have actual := Strip.physical_value (realization imageVector) imageLeaf.val imageLeaf.property rfl time
  rewrite [image_vector_original index]
  exact actual.trans (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (Point.Vector.transform_identity imageVector))

/-- The native identity transition pairs the two saved physical scans with their full endpoint and raw corrections. -/
private theorem physical_readings :
    imageComparison.traversal.turn = sourceComparison.traversal.turn.inverse ∧
      imageComparison.traversal.crossings + sourceComparison.traversal.crossings =
        Direction.branchCarry imageComparison.traversal.initial.direction
          imageComparison.traversal.terminal.direction +
          Direction.branchCarry sourceComparison.traversal.initial.direction
            sourceComparison.traversal.terminal.direction -
            Direction.branchCarry sourceComparison.traversal.turn.direction Direction.one ∧
      imagePhysical.doubledWinding = -sourcePhysical.doubledWinding -
        (Sign.Jump.signJump 1 (imagePhysical.imagPart.eval imageComparison.interval.lower *
          ((-(1 : Pair Rational 1)).im * sourcePhysical.imagPart.eval sourceComparison.interval.upper)) : Int) +
        Sign.Jump.signJump 1 (imagePhysical.imagPart.eval imageComparison.interval.upper *
          ((-(1 : Pair Rational 1)).im * sourcePhysical.imagPart.eval sourceComparison.interval.lower)) := by
  exact Strip.physical_readings_of_transition (realization sourceVector) (realization imageVector)
    sourceLeaf.val imageLeaf.val sourceLeaf.property imageLeaf.property rfl rfl
    sourceComparison imageComparison Matrix2.identity (1 : Pair Rational 1) (by decide) (by rfl)
    1 (by decide) (by decide) (fun _ => rfl) (by
      dsimp only [sourceVector, imageVector]
      rewrite [source_vector 0, image_vector 0]
      rfl)

/-- Any supplied original unit-metric ray frame reads the actual retained rotation of its same axis. -/
public theorem native_matrix {form : Gram Rational}
    {change : Pair.ParameterMap Rational form.determinant 1} {axis : Point Rational}
    (frame : Gram.Frame form change axis) (formOriginal : form = Reference.form)
    (factorOriginal : change.factor = 1) :
    frame.map.matrix = (⟨axis.x, axis.y, -axis.y, axis.x⟩ : Matrix2 Rational) := by
  have a : form.matrix.a = 1 := congrArg (fun value : Gram Rational => value.matrix.a) formOriginal
  have b : form.matrix.b = 0 := congrArg (fun value : Gram Rational => value.matrix.b) formOriginal
  have c : form.matrix.c = 0 := congrArg (fun value : Gram Rational => value.matrix.c) formOriginal
  have d : form.matrix.d = 1 := congrArg (fun value : Gram Rational => value.matrix.d) formOriginal
  have actual := frame.map_eq
  have coefficients : Gram.Frame.coordinateMatrix form change axis =
      (⟨axis.x, axis.y, -axis.y, axis.x⟩ : Matrix2 Rational) := by
    apply Matrix2.ext
    · change form.matrix.a * axis.x + form.matrix.c * axis.y = axis.x
      rewrite [a, c]
      ring1
    · change form.matrix.b * axis.x + form.matrix.d * axis.y = axis.y
      rewrite [b, d]
      ring1
    · change -change.factor * axis.y = -axis.y
      rewrite [factorOriginal]
      ring1
    · change change.factor * axis.x = axis.x
      rewrite [factorOriginal]
      ring1
  exact actual.trans coefficients

/-- A supplied actual physical ray frame is the true positive density multiple of its original native frame.

The original admitted physical metric differential and retained native
form, parameter map and ray remain inputs. The conformal coefficient
identity derives the full matrix action; no physical frame is constructed
and no metric constancy or source Jacobian inverse is assumed.
-/
private theorem physical_frame {point : Point Rational} {admitted : metric.Admitted point}
    {form : Gram Rational} {change : Pair.ParameterMap Rational form.determinant 1} {axis : Point Rational}
    (native : Gram.Frame form change axis) (formOriginal : form = Reference.form)
    (factorOriginal : change.factor = 1) (data : Field.Differential metric point admitted)
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) axis) :
    frame.map.matrix = Matrix2.scalarScale (density.eval (Point.environment point)) native.map.matrix := by
  have actual := densityFactor.frame_matrix_axis_conformal data axis frame
  exact actual.trans (congrArg (Matrix2.scalarScale (density.eval (Point.environment point)))
    (native_matrix native formOriginal factorOriginal).symm)

/-- The actual source radial tangent is its same original native source axis at every parameter. -/
private theorem source_velocity_original (index : Fin 8) (time : Rational) :
    (⟨(velocity (sourceCorner index) time).re, (velocity (sourceCorner index) time).im⟩ : Point Rational) =
      sourceAxis index := by
  rewrite [velocity_value _ (radial index).1]
  rfl

/-- The actual oriented image tangent is opposite its retained opposite-target axis before time reflection. -/
private theorem image_velocity_original (index : Fin 8) (time : Rational) :
    (⟨(velocity (imageCorner index) time).re, (velocity (imageCorner index) time).im⟩ : Point Rational) =
      opposite (imageAxis index) := by
  rewrite [velocity_value _ (radial index).2.1]
  apply Point.ext
  · change (referenceEdge (imageCorner index)).x = -(-(referenceEdge (imageCorner index)).x)
    ring1
  · change (referenceEdge (imageCorner index)).y = -(-(referenceEdge (imageCorner index)).y)
    ring1

/-- Read the actual original source radial point in the physical metric's unchanged coordinate carrier. -/
private abbrev sourcePoint (index : Fin 8) (time : Rational) : Point Rational :=
  ⟨((Cells.boundaryCurve boundaries (sourceCorner index)).point time).re,
    ((Cells.boundaryCurve boundaries (sourceCorner index)).point time).im⟩

/-- Read the actual original target radial point before the independent reversal of its parameter. -/
private abbrev imagePoint (index : Fin 8) (time : Rational) : Point Rational :=
  ⟨((Cells.boundaryCurve boundaries (imageCorner index)).point time).re,
    ((Cells.boundaryCurve boundaries (imageCorner index)).point time).im⟩

/-- The actual source and reflected image physical metric points agree through the same original radial incidence. -/
private theorem physical_points (index : Fin 8) (time : Rational) :
    imagePoint index (1 - time) = sourcePoint index time :=
  congrArg (fun point : Canonical => (⟨point.re, point.im⟩ : Point Rational)) (point_incidence index time)

/-- The positive clearing removes precisely the varying physical density and never changes an original frame owner. -/
private theorem clearing_positive (index : Fin 8) (time : Rational) : 0 < (scale index time)⁻¹ :=
  Fraction.Order.Field.inv_pos_direct (scale_positive index time)

/-- The actual physical source-frame velocity is the same positive density times its saved native radial reading. -/
private theorem source_physical_coordinates (index : Fin 8) (time : Rational)
    {admitted : metric.Admitted (sourcePoint index time)}
    (data : Field.Differential metric (sourcePoint index time) admitted)
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (sourceAxis index)) :
    (⟨(transform frame.map.matrix
        (⟨(velocity (sourceCorner index) time).re, (velocity (sourceCorner index) time).im⟩ : Point Rational)).x,
      (transform frame.map.matrix
        (⟨(velocity (sourceCorner index) time).re, (velocity (sourceCorner index) time).im⟩ : Point Rational)).y⟩ :
        Pair Rational 1) = Pair.scale (scale index time) (Path.value sourcePhysical 1 time) := by
  have matrix := physical_frame (seam index).source (input_form _) (reference_factor _) data frame
  rewrite [matrix, source_velocity_original, source_physical index]
  apply Pair.ext
  all_goals dsimp only [Matrix2.scalarScale, transform, Pair.scale, sourceVectorAt, scale, sourcePoint]
  all_goals ring1

/-- The reflected target velocity keeps its same density scale and separate original negative ray. -/
private theorem image_physical_coordinates (index : Fin 8) (time : Rational)
    {admitted : metric.Admitted (imagePoint index (1 - time))}
    (data : Field.Differential metric (imagePoint index (1 - time)) admitted)
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (imageAxis index)) :
    (⟨(transform frame.map.matrix
        (⟨(velocity (imageCorner index) (1 - time)).re,
          (velocity (imageCorner index) (1 - time)).im⟩ : Point Rational)).x,
      (transform frame.map.matrix
        (⟨(velocity (imageCorner index) (1 - time)).re,
          (velocity (imageCorner index) (1 - time)).im⟩ : Point Rational)).y⟩ : Pair Rational 1) =
      Pair.scale (scale index time) (Path.value imagePhysical 1 (1 - time)) := by
  have matrix := physical_frame (seam index).target (input_form _) (reference_factor _) data frame
  have densityOriginal := congrArg (fun point : Point Rational => density.eval (Point.environment point))
    (physical_points index time)
  rewrite [matrix, densityOriginal, image_velocity_original, image_physical index]
  apply Pair.ext
  all_goals dsimp only [Matrix2.scalarScale, transform, Pair.scale, imageVectorAt, opposite, scale, sourcePoint]
  all_goals ring1

/-- The original radial gluing uses precisely the affine reverse parameter on every selected cell. -/
private theorem parameter_original (index : Fin 8) (time : Rational) :
    Cells.seamParameter (cells index) time = 1 - time := by
  dsimp only [Cells.seamParameter]
  exact ite_eq_right (radial index).1

/-- The same original curved sphere occurrence positions meet under their actual radial gluing. -/
private theorem ambient_incidence (index : Fin 8) (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    Cells.boundaryPosition boundaries (sourceCorner index) time =
      Cells.boundaryPosition boundaries (imageCorner index) (1 - time) := by
  have actual := Cells.seam boundaries (cells index) time lower upper
  rewrite [parameter_original] at actual
  exact actual

/-- The paired physical metrics retain the original native identity transition, including at pole endpoints. -/
private theorem physical_isometry (index : Fin 8) (time : Rational) :
    (metric.formAt (imagePoint index (1 - time))).pullback (bank.map (cells index) false).matrix =
      metric.formAt (sourcePoint index time) := by
  rewrite [transition_matrix, physical_points]
  apply Gram.eq_of_matrix_eq
  change Matrix2.mul Matrix2.identity.transpose
    (Matrix2.mul (metric.formAt (sourcePoint index time)).matrix Matrix2.identity) = _
  rewrite [Matrix2.mul_identity]
  change Matrix2.mul Matrix2.identity (metric.formAt (sourcePoint index time)).matrix = _
  exact Matrix2.identity_mul _

/-- The normalized native identity family retains identity at every interpolation parameter. -/
private theorem interpolation_identity (time : Rational) :
    Matrix2.identityInterpolation (matrices time) time = Matrix2.identity := by
  apply Matrix2.ext <;> dsimp only [matrices, Matrix2.identityInterpolation, Matrix2.scalarScale,
    Matrix2.add, Matrix2.identity] <;> ring1

/-- Each actual saved source connector reads the same native positive ray with its own original path orientation. -/
private theorem source_connector (reversed : Bool) (time : Rational) :
    Path.value (path sourceLeaf.val.originalPaths (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)))
      1 time = (⟨sourceVector.x, sourceVector.y⟩ : Pair Rational 1) := by
  have actual := Strip.connector_value (realization sourceVector) sourceLeaf.val sourceLeaf.property rfl rfl
    reversed time
  have identity : Matrix2.identityInterpolation
      (matrices (if reversed then Box.unit.yUpper else Box.unit.yLower))
      (if reversed then 1 - time else time) = Matrix2.identity :=
    interpolation_identity _
  rewrite [identity, Point.Vector.transform_identity] at actual
  exact actual

/-- Each saved image connector retains its negative ray and original lower or descending upper direction. -/
private theorem image_connector (reversed : Bool) (time : Rational) :
    Path.value (path imageLeaf.val.originalPaths (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩)))
      1 time = (⟨imageVector.x, imageVector.y⟩ : Pair Rational 1) := by
  have actual := Strip.connector_value (realization imageVector) imageLeaf.val imageLeaf.property rfl rfl
    reversed time
  have identity : Matrix2.identityInterpolation
      (matrices (if reversed then Box.unit.yUpper else Box.unit.yLower))
      (if reversed then 1 - time else time) = Matrix2.identity :=
    interpolation_identity _
  rewrite [identity, Point.Vector.transform_identity] at actual
  exact actual

end Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform opposite displacement)
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords (frames entry)

/-- The actual checked chord-frame choice retains the original opposite-target sign of its face. -/
@[expose] public def sign (face : Fin 8) : Rational := if (entry face).2 then -1 else 1

/-- Read the actual radial velocity in that face's same retained signed chord frame. -/
@[expose] public def ray (corner : Corner Octahedron.owner) : Point Rational :=
  transform (frames.get corner.face).map.matrix (referenceEdge corner)

/-- Every original radial velocity has its genuine signed non-axis chord-frame coordinates. -/
public theorem ray_value (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    ray corner = (⟨-(sign corner.face),
      sign corner.face * (if corner.position.val = 0 then -1 else 1)⟩ : Point Rational) := by
  have matrix := native_matrix (frames.get corner.face) (input_form _) (reference_factor _)
  dsimp only [ray]
  rewrite [matrix]
  change transform
    (⟨(if (entry corner.face).2 then opposite (referenceEdge ⟨corner.face, 1⟩)
        else referenceEdge ⟨corner.face, 1⟩).x,
      (if (entry corner.face).2 then opposite (referenceEdge ⟨corner.face, 1⟩)
        else referenceEdge ⟨corner.face, 1⟩).y,
      -(if (entry corner.face).2 then opposite (referenceEdge ⟨corner.face, 1⟩)
        else referenceEdge ⟨corner.face, 1⟩).y,
      (if (entry corner.face).2 then opposite (referenceEdge ⟨corner.face, 1⟩)
        else referenceEdge ⟨corner.face, 1⟩).x⟩ : Matrix2 Rational) (referenceEdge corner) = _
  rewrite [reference_edge corner, reference_edge ⟨corner.face, 1⟩]
  exact (by decide : ∀ face : Fin 8, ∀ position : Fin 3, position.val ≠ 1 →
    let corner : Corner Octahedron.owner := ⟨face, position⟩
    transform (⟨
      (if (entry corner.face).2 then opposite (displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
        (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next))
        else displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
          (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next)).x,
      (if (entry corner.face).2 then opposite (displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
        (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next))
        else displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
          (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next)).y,
      -(if (entry corner.face).2 then opposite (displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
        (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next))
        else displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
          (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next)).y,
      (if (entry corner.face).2 then opposite (displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
        (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next))
        else displacement (Cells.cornerPoint ⟨corner.face, 1⟩)
          (Cells.cornerPoint (⟨corner.face, 1⟩ : Corner Octahedron.owner).next)).x⟩ : Matrix2 Rational)
      (displacement (Cells.cornerPoint corner) (Cells.cornerPoint corner.next)) =
        (⟨-(sign corner.face), sign corner.face * (if corner.position.val = 0 then -1 else 1)⟩ : Point Rational))
    corner.face corner.position radial

/-- Every true radial chord-frame ray has squared imaginary coordinate one and squared norm two. -/
private theorem ray_floor (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    (ray corner).y ^ 2 = 1 ∧ (ray corner).x ^ 2 + (ray corner).y ^ 2 = 2 := by
  rewrite [ray_value corner radial]
  have signed : sign corner.face = -1 ∨ sign corner.face = 1 := by
    dsimp only [sign]
    cases (entry corner.face).2 with
    | false => exact Or.inr rfl
    | true => exact Or.inl rfl
  rcases signed with original | original
  all_goals rewrite [original]
  all_goals split <;> decide

/-- Retain the actual same-face native-to-chord multiplier of each source occurrence once. -/
private def sourceFactors : VectorData (Pair Rational 1) 8 := vectorOfFn fun index =>
  Gram.Frame.reexpression (seam index).source (frames.get (sourceCorner index).face)

/-- Retain the separate actual native-to-chord multiplier of each opposite-target occurrence once. -/
private def imageFactors : VectorData (Pair Rational 1) 8 := vectorOfFn fun index =>
  Gram.Frame.reexpression (seam index).target (frames.get (imageCorner index).face)

/-- The actual source multiplier acts on every same original vector through its two retained frame owners. -/
private theorem source_action (index : Fin 8) (vector : Point Rational) :
    (⟨(transform (frames.get (sourceCorner index).face).map.matrix vector).x,
      (transform (frames.get (sourceCorner index).face).map.matrix vector).y⟩ : Pair Rational 1) =
      sourceFactors index *
        ⟨(transform (seam index).source.map.matrix vector).x,
          (transform (seam index).source.map.matrix vector).y⟩ := by
  dsimp only [sourceFactors]
  rewrite [vectorOfFn_apply]
  exact Gram.Frame.reexpression_value (seam index).source (frames.get (sourceCorner index).face) vector

/-- The image multiplier keeps the actual opposite-target native frame and its own common chord-frame sign. -/
private theorem image_action (index : Fin 8) (vector : Point Rational) :
    (⟨(transform (frames.get (imageCorner index).face).map.matrix vector).x,
      (transform (frames.get (imageCorner index).face).map.matrix vector).y⟩ : Pair Rational 1) =
      imageFactors index *
        ⟨(transform (seam index).target.map.matrix vector).x,
          (transform (seam index).target.map.matrix vector).y⟩ := by
  dsimp only [imageFactors]
  rewrite [vectorOfFn_apply]
  exact Gram.Frame.reexpression_value (seam index).target (frames.get (imageCorner index).face) vector

/-- Four actual original radial occurrences retain the four genuinely needed signed chord-coordinate rays. -/
@[expose] public def referenceCorner (index : Fin 4) : Corner Octahedron.owner :=
  ⟨if index.val < 2 then 0 else 4, if index.val % 2 = 0 then 0 else 2⟩

/-- Each selected original reference occurrence is radial in its own retained face. -/
private theorem reference_radial (index : Fin 4) : (referenceCorner index).position.val ≠ 1 :=
  (by decide : ∀ index : Fin 4, (referenceCorner index).position.val ≠ 1) index

/-- Retain the four numeric common rays only after reading their actual original face frames and radial edges. -/
@[expose] public def rays : VectorData (Point Rational) 4 := vectorOfFn fun index => ray (referenceCorner index)

/-- The actual retained chord-frame sign and original radial side select its corresponding shared numeric ray. -/
@[expose] public def rayIndex (corner : Corner Octahedron.owner) : Fin 4 :=
  if (entry corner.face).2 then (if corner.position.val = 0 then 2 else 3)
  else if corner.position.val = 0 then 0 else 1

/-- Every original radial occurrence retains its own geometric owner while reading one derived identical numeric ray. -/
public theorem ray_original (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1) :
    ray corner = rays (rayIndex corner) := by
  dsimp only [rays]
  rewrite [vectorOfFn_apply, ray_value corner radial,
    ray_value _ (reference_radial (rayIndex corner))]
  exact (by decide : ∀ face : Fin 8, ∀ position : Fin 3, position.val ≠ 1 →
    let corner : Corner Octahedron.owner := ⟨face, position⟩
    (⟨-(sign corner.face), sign corner.face * (if corner.position.val = 0 then -1 else 1)⟩ : Point Rational) =
      ⟨-(sign (referenceCorner (rayIndex corner)).face),
        sign (referenceCorner (rayIndex corner)).face *
          (if (referenceCorner (rayIndex corner)).position.val = 0 then -1 else 1)⟩)
    corner.face corner.position radial

/-- The four derived numeric rays have a genuine whole-family imaginary floor and squared norm. -/
public theorem rays_floor (index : Fin 4) :
    (rays index).y ^ 2 = 1 ∧ (rays index).x ^ 2 + (rays index).y ^ 2 = 2 := by
  dsimp only [rays]
  rewrite [vectorOfFn_apply]
  exact ray_floor _ (reference_radial index)

/-- Retain the four genuinely missing interpolation-coordinate pairs before constructing any common-coordinate leaf. -/
public def coordinateBanks : VectorData (VectorData (Sparse Rational 2) 2) 4 :=
  vectorOfFn fun index => RadialStrips.coordinates (rays index)

/-- Each same retained coordinate pair realizes the native identity interpolation on its actual derived common ray. -/
public theorem common_realization (index : Fin 4) :
    Strip.Realization matrices (rays index) (coordinateBanks index) := by
  dsimp only [coordinateBanks]
  rewrite [vectorOfFn_apply]
  exact realization _

/-- Construct the four missing common-coordinate leaves after deriving their whole-strip norm and imaginary floors. -/
@[expose] public def leaves : DependentVector (fun index : Fin 4 =>
    {retained : LeafData (coordinateBanks index 0) (coordinateBanks index 1) Box.unit 2 //
      retained.vertices = vertices Box.unit}) := .ofFn fun index =>
  Strip.prepare Box.unit matrices (rays index) (coordinateBanks index) (common_realization index)
    2 (rays_floor index).2.symm (by decide) rfl (by decide) 0 displacement_zero (by decide)

/-- Read a physical-side path from the same retained common-coordinate leaf. -/
public abbrev physical (index : Fin 4) := path (leaves.get index).val.originalPaths (.boundary ⟨3, by decide⟩)

/-- Retain the four completed common physical-side comparisons as getters from the actual new leaf banks. -/
@[expose] public def comparisons : DependentVector (fun index : Fin 4 =>
    Winding.Comparison (physical index) 1) :=
  .ofFn fun index => comparison (leaves.get index).val.originalComparisons (.boundary ⟨3, by decide⟩)

/-- The common physical path reads its actual derived signed radial ray throughout the whole unit side. -/
public theorem physical_value (index : Fin 4) (time : Rational) :
    Path.value (physical index) 1 time = (⟨(rays index).x, (rays index).y⟩ : Pair Rational 1) := by
  have actual := Strip.physical_value (common_realization index) (leaves.get index).val
    (leaves.get index).property rfl time
  exact actual.trans (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (Point.Vector.transform_identity _))

/-- The common interpolation retains its true signed imaginary and nonzero norm floors everywhere. -/
private theorem coordinate_floors (index : Fin 4) (point : Canonical) :
    (Grid.image (coordinateBanks index 0) (coordinateBanks index 1) point).y ^ 2 = 1 ∧
      (Grid.image (coordinateBanks index 0) (coordinateBanks index 1) point).x ^ 2 +
        (Grid.image (coordinateBanks index 0) (coordinateBanks index 1) point).y ^ 2 = 2 := by
  have actual := common_realization index point
  have identity : Matrix2.identityInterpolation (matrices point.im) point.re = Matrix2.identity :=
    interpolation_identity _
  rewrite [identity, Point.Vector.transform_identity] at actual
  rewrite [actual]
  exact rays_floor index

/-- Select the same completed common physical comparison for one original source radial occurrence. -/
@[expose] public def sourceScan (index : Fin 8) := comparisons.get (rayIndex (sourceCorner index))

/-- Select the same completed common physical comparison for the separate oriented target radial occurrence. -/
@[expose] public def imageScan (index : Fin 8) := comparisons.get (rayIndex (imageCorner index))

/-- Each retained source multiplier is genuinely nonzero by its two original positive frame quadrances. -/
private theorem source_factor_nonzero (index : Fin 8) : sourceFactors index ≠ 0 := by
  dsimp only [sourceFactors]
  rewrite [vectorOfFn_apply]
  exact Gram.Frame.reexpression_nonzero _ _

/-- Each retained target multiplier keeps its actual opposite-frame axis and positive nonzero quadrance. -/
private theorem image_factor_nonzero (index : Fin 8) : imageFactors index ≠ 0 := by
  dsimp only [imageFactors]
  rewrite [vectorOfFn_apply]
  exact Gram.Frame.reexpression_nonzero _ _

/-- The common source physical path is the actual retained multiplier of the same original native path at every time. -/
private theorem source_multiple (index : Fin 8) (time : Rational) :
    Path.value (physical (rayIndex (sourceCorner index))) 1 time =
      sourceFactors index * Path.value sourcePhysical 1 time := by
  rewrite [physical_value, source_physical index]
  have actual := source_action index (sourceAxis index)
  change (⟨(ray (sourceCorner index)).x, (ray (sourceCorner index)).y⟩ : Pair Rational 1) =
    sourceFactors index * ⟨(sourceVectorAt index).x, (sourceVectorAt index).y⟩ at actual
  exact (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (ray_original _ (radial index).1)).symm.trans actual

/-- The common target physical path keeps its actual native negative ray and same retained target-frame multiplier. -/
private theorem image_multiple (index : Fin 8) (time : Rational) :
    Path.value (physical (rayIndex (imageCorner index))) 1 time =
      imageFactors index * Path.value imagePhysical 1 time := by
  rewrite [physical_value, image_physical index]
  have native : transform (seam index).target.map.matrix (referenceEdge (imageCorner index)) =
      imageVectorAt index := by
    apply Point.ext
    all_goals dsimp only [transform, imageVectorAt, imageAxis, opposite]
    all_goals ring1
  have actual := image_action index (referenceEdge (imageCorner index))
  have changed := congrArg (fun point : Point Rational =>
    imageFactors index * (⟨point.x, point.y⟩ : Pair Rational 1)) native
  exact (congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Pair Rational 1))
    (ray_original _ (radial index).2.1)).symm.trans (actual.trans changed)

/-- Both endpoints come from the same new leaf's original canonical unit-side certificate. -/
public theorem physical_unit (index : Fin 4) :
    (comparisons.get index).interval.lower = 0 ∧ (comparisons.get index).interval.upper = 1 :=
  ⟨(comparisons.get index).start_eq.trans ((leaves.get index).val.law.2.1
    (.boundary ⟨3, by decide⟩)).1,
    (comparisons.get index).stop_eq.trans ((leaves.get index).val.law.2.1
      (.boundary ⟨3, by decide⟩)).2⟩

/-- The original saved source scan retains its same canonical unit interval. -/
private theorem source_unit : sourceComparison.interval.lower = 0 ∧ sourceComparison.interval.upper = 1 :=
  ⟨sourceComparison.start_eq.trans (sourceLeaf.val.law.2.1 (.boundary ⟨3, by decide⟩)).1,
    sourceComparison.stop_eq.trans (sourceLeaf.val.law.2.1 (.boundary ⟨3, by decide⟩)).2⟩

/-- The original saved image scan retains its same canonical unit interval and orientation. -/
private theorem image_unit : imageComparison.interval.lower = 0 ∧ imageComparison.interval.upper = 1 :=
  ⟨imageComparison.start_eq.trans (imageLeaf.val.law.2.1 (.boundary ⟨3, by decide⟩)).1,
    imageComparison.stop_eq.trans (imageLeaf.val.law.2.1 (.boundary ⟨3, by decide⟩)).2⟩

/-- Equal supplied endpoint caches identify the complete original nominal interval records. -/
public theorem intervals_eq {first last : Interval.Bounds}
    (lower : first.lower = last.lower) (upper : first.upper = last.upper) : first = last := by
  cases first
  cases last
  cases lower
  cases upper
  rfl

/-- Actual source reexpression transports two independently saved scans with both carries and raw normalization. -/
private theorem source_readings (index : Fin 8) :
    (sourceScan index).traversal.turn = sourceComparison.traversal.turn ∧
      (sourceScan index).traversal.crossings - sourceComparison.traversal.crossings =
        Direction.branchCarry (sourceScan index).traversal.initial.direction
          (sourceScan index).traversal.terminal.direction -
          Direction.branchCarry sourceComparison.traversal.initial.direction
            sourceComparison.traversal.terminal.direction ∧
      (physical (rayIndex (sourceCorner index))).doubledWinding = sourcePhysical.doubledWinding -
        (Sign.Jump.signJump 1 ((physical (rayIndex (sourceCorner index))).imagPart.eval
          sourceComparison.interval.lower *
          ((sourceFactors index).im * sourcePhysical.imagPart.eval sourceComparison.interval.lower)) : Int) +
        Sign.Jump.signJump 1 ((physical (rayIndex (sourceCorner index))).imagPart.eval
          sourceComparison.interval.upper *
          ((sourceFactors index).im * sourcePhysical.imagPart.eval sourceComparison.interval.upper)) := by
  have interval := intervals_eq ((physical_unit (rayIndex (sourceCorner index))).1.trans source_unit.1.symm)
    ((physical_unit (rayIndex (sourceCorner index))).2.trans source_unit.2.symm)
  have proper : sourceComparison.interval.lower < sourceComparison.interval.upper := by
    rewrite [source_unit.1, source_unit.2]
    decide
  exact sourceComparison.similarity_readings (sourceScan index) interval proper
    (sourceFactors index) (source_factor_nonzero index) (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one]
      exact source_multiple index time)

/-- Opposite-target reexpression retains the native image sign, full turn, both endpoint carries and raw terms. -/
private theorem image_readings (index : Fin 8) :
    (imageScan index).traversal.turn = imageComparison.traversal.turn ∧
      (imageScan index).traversal.crossings - imageComparison.traversal.crossings =
        Direction.branchCarry (imageScan index).traversal.initial.direction
          (imageScan index).traversal.terminal.direction -
          Direction.branchCarry imageComparison.traversal.initial.direction
            imageComparison.traversal.terminal.direction ∧
      (physical (rayIndex (imageCorner index))).doubledWinding = imagePhysical.doubledWinding -
        (Sign.Jump.signJump 1 ((physical (rayIndex (imageCorner index))).imagPart.eval
          imageComparison.interval.lower *
          ((imageFactors index).im * imagePhysical.imagPart.eval imageComparison.interval.lower)) : Int) +
        Sign.Jump.signJump 1 ((physical (rayIndex (imageCorner index))).imagPart.eval
          imageComparison.interval.upper *
          ((imageFactors index).im * imagePhysical.imagPart.eval imageComparison.interval.upper)) := by
  have interval := intervals_eq ((physical_unit (rayIndex (imageCorner index))).1.trans image_unit.1.symm)
    ((physical_unit (rayIndex (imageCorner index))).2.trans image_unit.2.symm)
  have proper : imageComparison.interval.lower < imageComparison.interval.upper := by
    rewrite [image_unit.1, image_unit.2]
    decide
  exact imageComparison.similarity_readings (imageScan index) interval proper
    (imageFactors index) (image_factor_nonzero index) (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one]
      exact image_multiple index time)

/-- Every common lower or descending upper connector retains the actual same-slot signed radial ray. -/
public theorem connector_value (index : Fin 4) (reversed : Bool) (time : Rational) :
    Path.value (path (leaves.get index).val.originalPaths
      (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))) 1 time =
      (⟨(rays index).x, (rays index).y⟩ : Pair Rational 1) := by
  have actual := Strip.connector_value (common_realization index) (leaves.get index).val
    (leaves.get index).property rfl rfl reversed time
  have identity : Matrix2.identityInterpolation
      (matrices (if reversed then Box.unit.yUpper else Box.unit.yLower))
      (if reversed then 1 - time else time) = Matrix2.identity := interpolation_identity _
  rewrite [identity, Point.Vector.transform_identity] at actual
  exact actual

/-- Read the exact signed chord axis of the same retained per-face common frame. -/
private abbrev axis (face : Fin 8) : Point Rational :=
  if (entry face).2 then opposite (referenceEdge ⟨face, 1⟩) else referenceEdge ⟨face, 1⟩

/-- Read the original radial curve point without replacing its supplied coordinate or tangent caches. -/
public abbrev point (corner : Corner Octahedron.owner) (time : Rational) : Point Rational :=
  ⟨((Cells.boundaryCurve boundaries corner).point time).re,
    ((Cells.boundaryCurve boundaries corner).point time).im⟩

/-- The actual common physical ray frame has the same positive density clearing and original radial tangent.

The actual retained common chord axis and admitted physical metric cache
remain inputs. Formal velocity comes from the original supplied radial
Differential; the full matrix readback derives its coordinates. This
constructs neither another physical frame nor a source metric inverse.
-/
private theorem physical_coordinates (corner : Corner Octahedron.owner) (radial : corner.position.val ≠ 1)
    (time : Rational) {admitted : metric.Admitted (point corner time)}
    (data : Field.Differential metric (point corner time) admitted)
    (frame : Gram.Frame data.form (densityFactor.parameterMap data) (axis corner.face)) :
    (⟨(transform frame.map.matrix
        (⟨(velocity corner time).re, (velocity corner time).im⟩ : Point Rational)).x,
      (transform frame.map.matrix
        (⟨(velocity corner time).re, (velocity corner time).im⟩ : Point Rational)).y⟩ : Pair Rational 1) =
      Pair.scale (density.eval (Point.environment (point corner time)))
        (Path.value (physical (rayIndex corner)) 1 time) := by
  have matrix := physical_frame (frames.get corner.face) (input_form _) (reference_factor _) data frame
  rewrite [matrix, velocity_value corner radial, physical_value, ← ray_original corner radial]
  apply Pair.ext
  all_goals dsimp only [coordinate, ray, Matrix2.scalarScale, transform, Pair.scale]
  all_goals ring1

/-- The same actual density clearing is positive on the whole original radial parameter domain, including the poles. -/
private theorem physical_clearing (corner : Corner Octahedron.owner) (time : Rational) :
    0 < (density.eval (Point.environment (point corner time)))⁻¹ :=
  Fraction.Order.Field.inv_pos_direct (density_positive _)

end Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords (frames entry)

/-- Each original signed chord axis retains its actual squared native length two. -/
private theorem axis_norm (face : Fin 8) : (axis face).x ^ 2 + (axis face).y ^ 2 = 2 := by
  dsimp only [axis]
  rewrite [reference_edge ⟨face, 1⟩]
  exact (by decide : ∀ face : Fin 8,
    (if (entry face).2 then opposite
        (Point.Vector.displacement (Cells.cornerPoint ⟨face, 1⟩)
          (Cells.cornerPoint (⟨face, 1⟩ : Corner Octahedron.owner).next))
      else Point.Vector.displacement (Cells.cornerPoint ⟨face, 1⟩)
        (Cells.cornerPoint (⟨face, 1⟩ : Corner Octahedron.owner).next)).x ^ 2 +
    (if (entry face).2 then opposite
        (Point.Vector.displacement (Cells.cornerPoint ⟨face, 1⟩)
          (Cells.cornerPoint (⟨face, 1⟩ : Corner Octahedron.owner).next))
      else Point.Vector.displacement (Cells.cornerPoint ⟨face, 1⟩)
        (Cells.cornerPoint (⟨face, 1⟩ : Corner Octahedron.owner).next)).y ^ 2 = 2) face

/-- The same actual cached common frame retains quadrance two at each original face owner. -/
private theorem common_quadrance (face : Fin 8) : (frames.get face).quadrance = 2 := by
  have actual := (frames.get face).quadrance_eq
  have original := congrArg (fun form : Gram Rational => form.quadrance (axis face)) (input_form face)
  have unit : Reference.form.quadrance (axis face) = (axis face).x ^ 2 + (axis face).y ^ 2 := by
    dsimp only [Reference.form, Gram.quadrance, Gram.pairing, Gram.ofCoefficients, Gram.ofMatrix]
    ring1
  exact actual.trans (original.trans (unit.trans (axis_norm face)))

/-- The true paired common-frame quadrances have ratio one without identifying their distinct coordinate matrices. -/
private theorem quadrance_ratio (index : Fin 8) :
    (frames.get (imageCorner index).face).quadrance / (frames.get (sourceCorner index).face).quadrance = 1 := by
  rewrite [common_quadrance, common_quadrance]
  decide

/-- The saved source multiplier retains the actual common-to-native quadrance ratio two. -/
private theorem source_norm (index : Fin 8) : (sourceFactors index).norm = 2 := by
  dsimp only [sourceFactors]
  rewrite [vectorOfFn_apply]
  have actual := Gram.Frame.reexpression_norm (seam index).source (frames.get (sourceCorner index).face)
  rewrite [common_quadrance, source_quadrance] at actual
  have normalized : (2 : Rational) / 1 = 2 := by decide
  exact (show (Gram.Frame.reexpression (seam index).source (frames.get (sourceCorner index).face)).norm =
    (Gram.Frame.reexpression (seam index).source (frames.get (sourceCorner index).face)).re ^ 2 +
      1 * (Gram.Frame.reexpression (seam index).source (frames.get (sourceCorner index).face)).im ^ 2 by
        dsimp only [Pair.norm]; ring1).trans (actual.trans normalized)

/-- The saved opposite-target multiplier has its same genuine common-to-native quadrance ratio. -/
private theorem image_norm (index : Fin 8) : (imageFactors index).norm = 2 := by
  dsimp only [imageFactors]
  rewrite [vectorOfFn_apply]
  have actual := Gram.Frame.reexpression_norm (seam index).target (frames.get (imageCorner index).face)
  have target : (seam index).target.quadrance = 1 :=
    (seam index).transition.quadrance_eq.symm.trans (source_quadrance index)
  rewrite [common_quadrance, target] at actual
  have normalized : (2 : Rational) / 1 = 2 := by decide
  exact (show (Gram.Frame.reexpression (seam index).target (frames.get (imageCorner index).face)).norm =
    (Gram.Frame.reexpression (seam index).target (frames.get (imageCorner index).face)).re ^ 2 +
      1 * (Gram.Frame.reexpression (seam index).target (frames.get (imageCorner index).face)).im ^ 2 by
        dsimp only [Pair.norm]; ring1).trans (actual.trans normalized)

/-- Retain only each missing constant common-frame multiplier and its matrix, using the saved original two factors. -/
public def transitions : VectorData (Pair Rational 1 × Matrix2 Rational) 8 := vectorOfFn fun index =>
  let phase := imageFactors index * (sourceFactors index).inverse
  ⟨phase, ⟨phase.re, -phase.im, phase.im, phase.re⟩⟩

/-- Read the same once-retained constant phase of an original radial internal pair. -/
public abbrev phase (index : Fin 8) : Pair Rational 1 := (transitions index).1

/-- Read the same retained matrix between the distinct original common face frames. -/
public abbrev transition (index : Fin 8) : Matrix2 Rational := (transitions index).2

/-- The actual phase uses the saved image factor and explicit scalar inverse of the saved source factor. -/
private theorem phase_original (index : Fin 8) :
    phase index = imageFactors index * (sourceFactors index).inverse := by
  dsimp only [phase, transitions]
  rewrite [vectorOfFn_apply]
  rfl

/-- The retained transition matrix is the full quadratic action of that same actual phase. -/
private theorem transition_original (index : Fin 8) :
    transition index =
      (⟨(phase index).re, -(phase index).im, (phase index).im, (phase index).re⟩ : Matrix2 Rational) := by
  dsimp only [transition, phase, transitions]
  rewrite [vectorOfFn_apply]
  rfl

/-- The derived common-frame phase has unit norm from the actual paired frame quadrances. -/
public theorem phase_norm (index : Fin 8) : (phase index).norm = 1 := by
  rewrite [phase_original, Pair.norm_mul]
  dsimp only [Pair.inverse]
  rewrite [Pair.norm_scale, Pair.norm_conjugate, source_norm, image_norm]
  decide

/-- The same actual unit-norm common-frame phase is nonzero. -/
private theorem phase_nonzero (index : Fin 8) : phase index ≠ 0 := by
  intro zero
  have actual := phase_norm index
  rewrite [zero] at actual
  exact (by decide : (0 : Rational) ≠ 1) actual

/-- The common coordinate transition has its true positive unit determinant rather than an assumed identity matrix. -/
private theorem transition_determinant (index : Fin 8) : (transition index).determinant = 1 := by
  rewrite [transition_original]
  have actual := phase_norm index
  exact (show (⟨(phase index).re, -(phase index).im, (phase index).im,
    (phase index).re⟩ : Matrix2 Rational).determinant = (phase index).norm by
      dsimp only [Matrix2.determinant, Pair.norm]; ring1).trans actual

/-- The original native identity and saved frame factors derive the common-coordinate action on every vector. -/
private theorem frame_action (index : Fin 8) (vector : Point Rational) :
    (⟨(transform (frames.get (imageCorner index).face).map.matrix vector).x,
      (transform (frames.get (imageCorner index).face).map.matrix vector).y⟩ : Pair Rational 1) =
      phase index *
        ⟨(transform (frames.get (sourceCorner index).face).map.matrix vector).x,
          (transform (frames.get (sourceCorner index).face).map.matrix vector).y⟩ := by
  have source := source_action index vector
  have image := image_action index vector
  have native := congrArg (fun map : Matrix2.Invertible Rational => transform map.matrix vector) (frame_same index)
  rewrite [← native] at image
  rewrite [source, phase_original]
  have inverse := Pair.inverse_mul (sourceFactors index) (by rewrite [source_norm]; decide)
  calc
    _ = imageFactors index *
        (⟨(transform (seam index).source.map.matrix vector).x,
          (transform (seam index).source.map.matrix vector).y⟩ : Pair Rational 1) := image
    _ = imageFactors index *
        (((sourceFactors index).inverse * sourceFactors index) *
          (⟨(transform (seam index).source.map.matrix vector).x,
            (transform (seam index).source.map.matrix vector).y⟩ : Pair Rational 1)) := by
      rewrite [inverse]
      apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im, Pair.one_re, Pair.one_im] <;> ring1
    _ = _ := by apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im] <;> ring1

/-- The retained transition matrix reads the same full quadratic multiplication on every supplied vector. -/
public theorem transition_value (index : Fin 8) (vector : Point Rational) :
    (⟨(transform (transition index) vector).x, (transform (transition index) vector).y⟩ : Pair Rational 1) =
      phase index * ⟨vector.x, vector.y⟩ := by
  rewrite [transition_original]
  apply Pair.ext <;> dsimp only [transform, Pair.mul_re, Pair.mul_im] <;> ring1

/-- The constant transition transports coordinates between the two distinct original common face frames. -/
private theorem transition_action (index : Fin 8) (vector : Point Rational) :
    transform (transition index) (transform (frames.get (sourceCorner index).face).map.matrix vector) =
      transform (frames.get (imageCorner index).face).map.matrix vector := by
  have actual := (transition_value index
    (transform (frames.get (sourceCorner index).face).map.matrix vector)).trans (frame_action index vector).symm
  exact Point.ext (congrArg Pair.re actual) (congrArg Pair.im actual)

/-- The original opposite target velocity gives genuine negative vector incidence in the two common frames. -/
private theorem ray_incidence (index : Fin 8) :
    ray (imageCorner index) = opposite (transform (transition index) (ray (sourceCorner index))) := by
  have edge : referenceEdge (imageCorner index) = opposite (sourceAxis index) := by
    rewrite [(axes index).1]
    apply Point.ext
    all_goals dsimp only [imageAxis, opposite]
    all_goals ring1
  have actual := (congrArg (transform (frames.get (imageCorner index).face).map.matrix) edge).trans
    (Point.Vector.transform_opposite _ _)
  have mapped := transition_action index (sourceAxis index)
  exact actual.trans (congrArg opposite mapped.symm)

/-- The same original formal tangents retain their negative incidence at the true reflected radial parameter. -/
private theorem velocity_incidence (index : Fin 8) (time : Rational) :
    transform (frames.get (imageCorner index).face).map.matrix
        (⟨(velocity (imageCorner index) (1 - time)).re,
          (velocity (imageCorner index) (1 - time)).im⟩ : Point Rational) =
      opposite (transform (transition index) (transform (frames.get (sourceCorner index).face).map.matrix
        (⟨(velocity (sourceCorner index) time).re, (velocity (sourceCorner index) time).im⟩ : Point Rational))) := by
  rewrite [velocity_value _ (radial index).1, velocity_value _ (radial index).2.1]
  exact ray_incidence index

/-- The same cached common leaf vectors satisfy the derived signed incidence of their actual original radial pair. -/
public theorem vector_incidence (index : Fin 8) :
    rays (rayIndex (imageCorner index)) =
      opposite (transform (transition index) (rays (rayIndex (sourceCorner index)))) :=
  (ray_original _ (radial index).2.1).symm.trans ((ray_incidence index).trans
    (congrArg (fun vector : Point Rational => opposite (transform (transition index) vector))
      (ray_original _ (radial index).1)))

/-- The retained common identity interpolation families intertwine through the genuine nonidentity pair transition. -/
private theorem intertwining (index : Fin 8) (time : Rational) :
    Matrix2.mul (matrices time) (transition index) = Matrix2.mul (transition index) (matrices (1 - time)) := by
  dsimp only [matrices]
  exact (Matrix2.identity_mul _).trans (Matrix2.mul_identity _).symm

/-- The actual paired common scans retain inverse full lift, both endpoint carries and signed raw reflected terms.

The original radial incidence and independently retained common scan
owners remain inputs to the existing strip theorem. Its phase comes from
the saved two native-to-common factors and has its derived unit norm;
no extra phase scan, desired count relation or zero phase is supplied.
-/
public theorem readings (index : Fin 8) :
    (imageScan index).traversal.turn = (sourceScan index).traversal.turn.inverse ∧
      (imageScan index).traversal.crossings + (sourceScan index).traversal.crossings =
        Direction.branchCarry (imageScan index).traversal.initial.direction
          (imageScan index).traversal.terminal.direction +
          Direction.branchCarry (sourceScan index).traversal.initial.direction
            (sourceScan index).traversal.terminal.direction -
            Direction.branchCarry (sourceScan index).traversal.turn.direction Direction.one ∧
      (physical (rayIndex (imageCorner index))).doubledWinding =
        -(physical (rayIndex (sourceCorner index))).doubledWinding -
          (Sign.Jump.signJump 1
            ((physical (rayIndex (imageCorner index))).imagPart.eval (imageScan index).interval.lower *
              ((-(phase index)).im *
                (physical (rayIndex (sourceCorner index))).imagPart.eval (sourceScan index).interval.upper)) : Int) +
          Sign.Jump.signJump 1
            ((physical (rayIndex (imageCorner index))).imagPart.eval (imageScan index).interval.upper *
              ((-(phase index)).im *
                (physical (rayIndex (sourceCorner index))).imagPart.eval (sourceScan index).interval.lower)) := by
  have original : transition index =
      (⟨(phase index).re, -(1 : Rational) * (phase index).im,
        (phase index).im, (phase index).re⟩ : Matrix2 Rational) := by
    exact (transition_original index).trans (by
      apply Matrix2.ext
      all_goals dsimp only
      ring1)
  exact Strip.physical_readings_of_transition
    (common_realization (rayIndex (sourceCorner index))) (common_realization (rayIndex (imageCorner index)))
    (leaves.get (rayIndex (sourceCorner index))).val (leaves.get (rayIndex (imageCorner index))).val
    (leaves.get (rayIndex (sourceCorner index))).property (leaves.get (rayIndex (imageCorner index))).property
    rfl rfl (sourceScan index) (imageScan index) (transition index) (phase index) (phase_nonzero index) original
    1 (by decide) (by decide) (intertwining index) (vector_incidence index)

/-- The constant pair transition preserves the full common quadratic metric by its derived unit frame ratio. -/
private theorem transition_isometry (index : Fin 8) :
    Matrix2.mul (transition index).transpose (transition index) = Matrix2.identity := by
  rewrite [transition_original]
  apply Matrix2.ext
  · change (phase index).re * (phase index).re + (phase index).im * (phase index).im = 1
    exact (show (phase index).re * (phase index).re + (phase index).im * (phase index).im =
      (phase index).norm by dsimp only [Pair.norm]; ring1).trans (phase_norm index)
  · change (phase index).re * -(phase index).im + (phase index).im * (phase index).re = 0
    ring1
  · change -(phase index).im * (phase index).re + (phase index).re * (phase index).im = 0
    ring1
  · change (-(phase index).im) * (-(phase index).im) + (phase index).re * (phase index).re = 1
    exact (show (-(phase index).im) * (-(phase index).im) + (phase index).re * (phase index).re =
      (phase index).norm by dsimp only [Pair.norm]; ring1).trans (phase_norm index)

/-- The same derived pair phase composes the two saved original native-to-common frame factors exactly. -/
private theorem factor_cocycle (index : Fin 8) : phase index * sourceFactors index = imageFactors index := by
  rewrite [phase_original]
  have inverse := Pair.inverse_mul (sourceFactors index) (by rewrite [source_norm]; decide)
  calc
    _ = imageFactors index * ((sourceFactors index).inverse * sourceFactors index) := by
      apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im] <;> ring1
    _ = _ := by
      rewrite [inverse]
      apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im, Pair.one_re, Pair.one_im] <;> ring1

end Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips.Chords.Pairs

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.EquatorialStrips.Orientation

open Purelib.Data
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Geometry.Surfaces.Triangulation.Turning (Seam CommonParameter)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Geometry.Rational (Box)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Examples.Geometry.Sphere renaming preparations → arcPreparations

/-- Select the same original source connector at its actual retained boundary occurrence. -/
public abbrev sourceSide (quarter : Quadrant) (side : Fin 4) :=
  path (sourceLeaves.get quarter).originalPaths (.boundary side)

/-- Read its independently retained source scan without constructing another path or normalization. -/
private abbrev sourceScan (quarter : Quadrant) (side : Fin 4) :=
  comparison (sourceLeaves.get quarter).originalComparisons (.boundary side)

/-- The native equatorial source and paired target are their true original middle face occurrences. -/
private theorem occurrences (quarter : Quadrant) :
    Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false =
      ⟨Cells.primaryFace quarter, 1⟩ ∧
    Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false =
      ⟨Cells.oppositeFace (Quadrant.reflected quarter), 1⟩ :=
  ⟨source_corner quarter, target_corner quarter⟩

/-- The original reflected source is read at native time after a genuine descending interval change. -/
private theorem source_forward_value (quarter : Quadrant) (time : Rational) :
    Path.value (sourcePhysical quarter).reverse 1 (1 - time) =
      sourceMultipliers quarter * Path.value (Ordinary.Scans.views quarter).edge 1 time := by
  have actual := source_multiple quarter (1 - time)
  have involution : (1 : Rational) - (1 - time) = time := by ring1
  rewrite [involution] at actual
  exact actual

/-- The upper original source connector is the native initial connector with its actual endpoint matrix. -/
private theorem source_initial_value (quarter : Quadrant) (time : Rational) :
    Path.value (sourceSide quarter 0).reverse 1 (1 - time) =
      (let actual := transform (Matrix.identityInterpolation (sourceMatrices quarter 1) time) (sourceVector quarter)
       (⟨actual.x, actual.y⟩ : Pair Rational 1)) := by
  have actual := Strip.connector_value (source_realization quarter) (sourceLeaves.get quarter)
    (source_leaf_original quarter).1 rfl rfl true (1 - time)
  have involution : (1 : Rational) - (1 - time) = time := by ring1
  change Path.value (sourceSide quarter 0) 1 (1 - time) =
    (let actual := transform (Matrix.identityInterpolation (sourceMatrices quarter 1) (1 - (1 - time)))
      (sourceVector quarter)
     (⟨actual.x, actual.y⟩ : Pair Rational 1)) at actual
  rewrite [involution] at actual
  exact actual

/-- The lower original source connector is the native terminal connector at the opposite true endpoint. -/
private theorem source_terminal_value (quarter : Quadrant) (time : Rational) :
    Path.value (sourceSide quarter 2).reverse 1 (1 - time) =
      (let actual := transform (Matrix.identityInterpolation (sourceMatrices quarter 0) (1 - time))
        (sourceVector quarter)
       (⟨actual.x, actual.y⟩ : Pair Rational 1)) :=
  Strip.connector_value (source_realization quarter) (sourceLeaves.get quarter)
    (source_leaf_original quarter).1 rfl rfl false (1 - time)

/-- Native outgoing target coordinates have the opposite sign of the old incoming strip reference in the SAME frame. -/
private theorem image_native_reference (quarter : Quadrant) :
    transform (seam quarter).target.map.matrix
      ((Reference.realization.face (Seam.targetCorner (surface := Octahedron.surface)
        (equatorialCell quarter) false).face).triangle.edgeVectorAt
          (Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false).position) =
      opposite (imageVector quarter) := by
  have cached : imageVector quarter = transform (seam quarter).target.map.matrix (imageAxis quarter) := by
    dsimp only [imageVector, imageReferenceVectors]
    exact vectorOfFn_apply _ _
  rewrite [cached]
  apply Point.ext <;> dsimp only [imageAxis, opposite, transform] <;> ring1

/-- The native target reference is the genuine negative real ray, never a relabeling of the positive old reference. -/
private theorem image_native_reference_value (quarter : Quadrant) :
    opposite (imageVector quarter) = (⟨-2, 0⟩ : Point Rational) := by
  rewrite [(vectors quarter).2]
  rfl

/-- Retain the source edge under its actual reversed unit parameter. -/
public def sourceForwardEdges := vectorOfFn fun quarter : Quadrant =>
  (sourceEdges quarter).affine 1 (-1) 0 1

/-- The reflected source edge reads its original edge at the reversed time. -/
private theorem source_forward_edge_value (quarter : Quadrant) (time : Rational) :
    Path.value (sourceForwardEdges quarter) 1 time = Path.value (sourceEdges quarter) 1 (1 - time) := by
  dsimp only [sourceForwardEdges]
  rewrite [vectorOfFn_apply, Winding.affine_value, show (1 : Rational) + -1 * time = 1 - time by ring1]
  rfl

/-- Construct the vertically reflected source interpolation from its retained reversed edge. -/
public def sourceCoordinatesForward := vectorOfFn fun quarter : Quadrant =>
  coefficients (sourceForwardEdges quarter) (sourceVector quarter)

/-- Negate both original coordinate tables while retaining their ordered parameter endpoints. -/
private def negativeEdge (edge : PolynomialEdge) : PolynomialEdge :=
  ⟨-edge.realPart, -edge.imagPart, edge.start, edge.stop⟩

/-- Retain the signed, reversed target edge in its original opposite frame. -/
public def imageForwardEdges := vectorOfFn fun quarter : Quadrant =>
  negativeEdge ((imageEdges quarter).affine 1 (-1) 0 1)

/-- The native target edge reads the negative original edge at the reversed time. -/
private theorem image_forward_edge_value (quarter : Quadrant) (time : Rational) :
    Path.value (imageForwardEdges quarter) 1 time = -Path.value (imageEdges quarter) 1 (1 - time) := by
  dsimp only [imageForwardEdges]
  rewrite [vectorOfFn_apply]
  apply Pair.ext
  · dsimp only [negativeEdge, Path.value, Pair.neg_re]
    rewrite [DensePolynomial.eval_neg, PolynomialEdge.affine_real,
      show (1 : Rational) + -1 * time = 1 - time by ring1]
    rfl
  · dsimp only [negativeEdge, Path.value, Pair.neg_im]
    rewrite [DensePolynomial.eval_neg, PolynomialEdge.affine_imaginary,
      show (1 : Rational) + -1 * time = 1 - time by ring1]
    rfl

/-- Construct the native target interpolation from its signed, reversed edge. -/
public def imageCoordinatesForward := vectorOfFn fun quarter : Quadrant =>
  coefficients (imageForwardEdges quarter) (opposite (imageVector quarter))

/-- Each new source coefficient view retains the exact old image evaluated at vertical reflection. -/
private theorem source_coordinates_value (quarter : Quadrant) (point : Canonical) :
    Grid.image (sourceCoordinatesForward quarter 0) (sourceCoordinatesForward quarter 1) point =
      Grid.image (sourceCoordinates quarter 0) (sourceCoordinates quarter 1) ⟨point.re, 1 - point.im⟩ := by
  have real := congrArg Pair.re (source_forward_edge_value quarter point.im)
  have imaginary := congrArg Pair.im (source_forward_edge_value quarter point.im)
  change (sourceForwardEdges quarter).realPart.eval point.im =
    (sourceEdges quarter).realPart.eval (1 - point.im) at real
  change (sourceForwardEdges quarter).imagPart.eval point.im =
    (sourceEdges quarter).imagPart.eval (1 - point.im) at imaginary
  dsimp only [sourceCoordinatesForward, sourceCoordinates]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, coefficients_value, coefficients_value]
  apply Point.ext
  · exact congrArg (fun value : Rational => (1 - point.re) * (sourceVector quarter).x + point.re * value) real
  · exact congrArg (fun value : Rational => (1 - point.re) * (sourceVector quarter).y + point.re * value) imaginary

/-- Every new target image is the actual spatial negative of its old vertically reflected image. -/
private theorem image_coordinates_value (quarter : Quadrant) (point : Canonical) :
    Grid.image (imageCoordinatesForward quarter 0) (imageCoordinatesForward quarter 1) point =
      opposite (Grid.image (imageCoordinates quarter 0) (imageCoordinates quarter 1) ⟨point.re, 1 - point.im⟩) := by
  have real := congrArg Pair.re (image_forward_edge_value quarter point.im)
  have imaginary := congrArg Pair.im (image_forward_edge_value quarter point.im)
  change (imageForwardEdges quarter).realPart.eval point.im =
    -(imageEdges quarter).realPart.eval (1 - point.im) at real
  change (imageForwardEdges quarter).imagPart.eval point.im =
    -(imageEdges quarter).imagPart.eval (1 - point.im) at imaginary
  dsimp only [imageCoordinatesForward, imageCoordinates]
  rewrite [vectorOfFn_apply, vectorOfFn_apply, coefficients_value, coefficients_value]
  apply Point.ext
  · dsimp only [opposite]
    rewrite [real]
    ring1
  · dsimp only [opposite]
    rewrite [imaginary]
    ring1

/-- Vertical reflection retains the genuine original unit box, including both endpoint axes. -/
private theorem reflected_inside (point : Canonical) (inside : Box.unit.Contains point) :
    Box.unit.Contains (⟨point.re, 1 - point.im⟩ : Canonical) := by
  change 0 ≤ point.re ∧ point.re ≤ 1 ∧ 0 ≤ point.im ∧ point.im ≤ 1 at inside
  change 0 ≤ point.re ∧ point.re ≤ 1 ∧ 0 ≤ 1 - point.im ∧ 1 - point.im ≤ 1
  exact ⟨inside.1, inside.2.1, Arithmetic.sub_nonneg_direct inside.2.2.2,
    (Arithmetic.sub_le_sub_left_direct inside.2.2.1 1).trans_eq (by ring1)⟩

/-- The source view keeps its true positive real floor throughout the entire reflected box. -/
public theorem source_forward_lower (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (1 / 2 : Rational) ≤ (Grid.image
      (sourceCoordinatesForward quarter 0) (sourceCoordinatesForward quarter 1) point).x := by
  rewrite [source_coordinates_value]
  exact source_lower quarter _ (reflected_inside point inside)

/-- The native target view has a true strictly negative real floor in its retained opposite frame. -/
public theorem image_forward_upper (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    (Grid.image (imageCoordinatesForward quarter 0) (imageCoordinatesForward quarter 1) point).x ≤
      -(1 / 2 : Rational) := by
  rewrite [image_coordinates_value]
  exact Arithmetic.neg_le_neg_direct (image_lower quarter _ (reflected_inside point inside))

/-- The reflected source and signed target retain actual constant reference images at their lower-left vertices. -/
public theorem reference_values (quarter : Quadrant) :
    Grid.image (sourceCoordinatesForward quarter 0) (sourceCoordinatesForward quarter 1) (Grid.vertices Box.unit 0) =
      (⟨2, 0⟩ : Point Rational) ∧
    Grid.image (imageCoordinatesForward quarter 0) (imageCoordinatesForward quarter 1) (Grid.vertices Box.unit 0) =
      (⟨-2, 0⟩ : Point Rational) := by
  have source := source_realization quarter (⟨0, 1⟩ : Canonical)
  have image := image_realization quarter (⟨0, 1⟩ : Canonical)
  rewrite [Matrix.identityInterpolation_zero] at source image
  have origin : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  constructor
  · rewrite [origin, source_coordinates_value]
    exact source.trans (by
      rewrite [(vectors quarter).1]
      apply Point.ext <;> dsimp only [transform, Matrix.identity] <;> ring1)
  · rewrite [origin, image_coordinates_value]
    change opposite (Grid.image (imageCoordinates quarter 0) (imageCoordinates quarter 1) ⟨0, 1⟩) = _
    rewrite [image, (vectors quarter).2]
    apply Point.ext <;> dsimp only [transform, Matrix.identity, opposite] <;> ring1

/-- A true nonzero horizontal coordinate has the real selected pivot, with either sign. -/
public theorem real_pivot (value : Point Rational)
    (norm : value.x ^ 2 + value.y ^ 2 = 4) (imaginary : value.y = 0) :
    Point.Vector.Pivot.axis value = false := by
  have bounded := Point.Vector.Pivot.normSq_le_twice_selected value
  cases actual : Point.Vector.Pivot.axis value with
  | false => rfl
  | true =>
    rewrite [actual] at bounded
    change value.x ^ 2 + value.y ^ 2 ≤ 2 * value.y ^ 2 at bounded
    rewrite [norm, imaginary] at bounded
    exact False.elim ((by decide : ¬ ((4 : Rational) ≤ 2 * 0 ^ 2)) bounded)

/-- The reflected source coefficients and compact source interpolation have the same actual image. -/
public theorem source_forward_compact_image (quarter : Quadrant) (point : Canonical) :
    Grid.image (coefficients (sourceForwardEdges quarter) (sourceVector quarter) 0)
      (coefficients (sourceForwardEdges quarter) (sourceVector quarter) 1) point =
        Grid.image (sourceCoordinatesForward quarter 0) (sourceCoordinatesForward quarter 1) point := by
  dsimp only [sourceCoordinatesForward]
  rewrite [vectorOfFn_apply]
  rfl

/-- The signed target coefficients and compact target interpolation have the same actual image. -/
public theorem image_forward_compact_image (quarter : Quadrant) (point : Canonical) :
    Grid.image (coefficients (imageForwardEdges quarter) (opposite (imageVector quarter)) 0)
      (coefficients (imageForwardEdges quarter) (opposite (imageVector quarter)) 1) point =
        Grid.image (imageCoordinatesForward quarter 0) (imageCoordinatesForward quarter 1) point := by
  dsimp only [imageCoordinatesForward]
  rewrite [vectorOfFn_apply]
  rfl

/-- Construct the forward source leaf using its original reflected edge and compact paths. -/
@[expose] public def sourceLeavesForward := DependentVector.ofFn fun quarter : Quadrant =>
  Grid.ofCoordinateLowerFrom (sourceCoordinatesForward quarter 0) (sourceCoordinatesForward quarter 1)
    Box.unit false (1 / 2) (by decide)
    (by rewrite [(reference_values quarter).1]; exact real_pivot _ (by decide) rfl) (source_forward_lower quarter)
    (interpolationPaths (sourceForwardEdges quarter) (sourceVector quarter)) (interpolation_paths_unit _ _)
    (interpolation_paths_realized_from _ _ _ _ (source_forward_compact_image quarter))
    (interpolation_paths_endpoints_from _ _ _ _ (source_forward_compact_image quarter))
    (interpolation_paths_opposite _ _)

/-- Construct the native forward target leaf from its signed, reflected edge and negative floor. -/
@[expose] public def imageLeavesForward := DependentVector.ofFn fun quarter : Quadrant =>
  Grid.ofCoordinateUpperFrom (imageCoordinatesForward quarter 0) (imageCoordinatesForward quarter 1)
    Box.unit false (1 / 2) (by decide)
    (by rewrite [(reference_values quarter).2]; exact real_pivot _ (by decide) rfl) (image_forward_upper quarter)
    (interpolationPaths (imageForwardEdges quarter) (opposite (imageVector quarter)))
    (interpolation_paths_unit _ _)
    (interpolation_paths_realized_from _ _ _ _ (image_forward_compact_image quarter))
    (interpolation_paths_endpoints_from _ _ _ _ (image_forward_compact_image quarter))
    (interpolation_paths_opposite _ _)

/-- Each forward source leaf retains its original vertices and its reflected compact path bank. -/
public theorem source_leaf_forward_original (quarter : Quadrant) :
    (sourceLeavesForward.get quarter).vertices = Grid.vertices Box.unit ∧
    (sourceLeavesForward.get quarter).originalPaths =
      interpolationPaths (sourceForwardEdges quarter) (sourceVector quarter) := by
  dsimp only [sourceLeavesForward]
  rewrite [DependentVector.ofFn_get]
  exact ⟨Grid.ofCoordinateLowerFrom_vertices .., Grid.ofCoordinateLowerFrom_paths ..⟩

/-- Each forward target leaf retains its vertices and its signed reflected compact path bank. -/
public theorem image_leaf_forward_original (quarter : Quadrant) :
    (imageLeavesForward.get quarter).vertices = Grid.vertices Box.unit ∧
    (imageLeavesForward.get quarter).originalPaths =
      interpolationPaths (imageForwardEdges quarter) (opposite (imageVector quarter)) := by
  dsimp only [imageLeavesForward]
  rewrite [DependentVector.ofFn_get]
  exact ⟨Grid.ofCoordinateUpperFrom_vertices .., Grid.ofCoordinateUpperFrom_paths ..⟩

/-- The forward source paths preserve the original coordinate restrictions' point, tangent and winding. -/
public theorem source_forward_path_agreement (quarter : Quadrant) (slot : Slot Quadrilateral.disk) :
    let retained := path (sourceLeavesForward.get quarter).originalPaths slot
    let original := path (Grid.paths (sourceCoordinatesForward quarter 0) (sourceCoordinatesForward quarter 1)
      (Grid.vertices Box.unit)) slot
    (∀ time, Path.value retained 1 time = Path.value original 1 time) ∧
      (∀ time, PolynomialEdge.tangent retained.derivatives 1 time =
        PolynomialEdge.tangent original.derivatives 1 time) ∧
      retained.doubledWinding = original.doubledWinding := by
  dsimp only
  repeat first | rewrite [(source_leaf_forward_original quarter).2]
  exact grid_path_agreement _ _ _ (interpolation_paths_unit _ _)
    (interpolation_paths_realized_from _ _ _ _ (source_forward_compact_image quarter)) slot

/-- The signed forward target paths preserve the original restrictions' point, tangent and winding. -/
public theorem image_forward_path_agreement (quarter : Quadrant) (slot : Slot Quadrilateral.disk) :
    let retained := path (imageLeavesForward.get quarter).originalPaths slot
    let original := path (Grid.paths (imageCoordinatesForward quarter 0) (imageCoordinatesForward quarter 1)
      (Grid.vertices Box.unit)) slot
    (∀ time, Path.value retained 1 time = Path.value original 1 time) ∧
      (∀ time, PolynomialEdge.tangent retained.derivatives 1 time =
        PolynomialEdge.tangent original.derivatives 1 time) ∧
      retained.doubledWinding = original.doubledWinding := by
  dsimp only
  repeat first | rewrite [(image_leaf_forward_original quarter).2]
  exact grid_path_agreement _ _ _ (interpolation_paths_unit _ _)
    (interpolation_paths_realized_from _ _ _ _ (image_forward_compact_image quarter)) slot

/-- Cache the four genuinely missing negative target reference vectors once. -/
@[expose] public def imageReferencesForward := vectorOfFn fun quarter : Quadrant => opposite (imageVector quarter)

/-- The source view realizes the genuine reflected family while preserving its original reference vector. -/
public theorem source_realization_forward (quarter : Quadrant) :
    Strip.Realization (fun time => sourceMatrices quarter (1 - time)) (sourceVector quarter)
      (sourceCoordinatesForward quarter) := by
  intro point
  exact (source_coordinates_value quarter point).trans (source_realization quarter ⟨point.re, 1 - point.im⟩)

/-- The native target realizes the original reflected family on its actual negative reference vector. -/
public theorem image_realization_forward (quarter : Quadrant) :
    Strip.Realization (fun time => imageMatrices quarter (1 - time)) (imageReferencesForward quarter)
      (imageCoordinatesForward quarter) := by
  intro point
  have old := image_realization quarter (⟨point.re, 1 - point.im⟩ : Canonical)
  apply (image_coordinates_value quarter point).trans
  rewrite [old]
  dsimp only [imageReferencesForward]
  rewrite [vectorOfFn_apply, Point.Vector.transform_opposite]
  rfl

/-- Read a unit source view edge from its exact native-forward leaf occurrence. -/
public abbrev sourceSideForward (quarter : Quadrant) (side : Fin 4) :=
  path (sourceLeavesForward.get quarter).originalPaths (.boundary side)

/-- Read the same independently computed unit source scan from the new leaf. -/
public abbrev sourceScanForward (quarter : Quadrant) (side : Fin 4) :=
  comparison (sourceLeavesForward.get quarter).originalComparisons (.boundary side)

/-- Read a unit target view edge from its exact signed native-forward occurrence. -/
public abbrev imageSideForward (quarter : Quadrant) (side : Fin 4) :=
  path (imageLeavesForward.get quarter).originalPaths (.boundary side)

/-- Read its own independent unit comparison without replacing any old target scan. -/
public abbrev imageScanForward (quarter : Quadrant) (side : Fin 4) :=
  comparison (imageLeavesForward.get quarter).originalComparisons (.boundary side)

/-- The true native-forward source physical side is the original source side under actual time reflection. -/
public theorem source_physical_forward (quarter : Quadrant) (time : Rational) :
    Path.value (sourceSideForward quarter 3) 1 time = Path.value (sourcePhysical quarter) 1 (1 - time) := by
  have new := Strip.physical_value (source_realization_forward quarter) (sourceLeavesForward.get quarter)
    (source_leaf_forward_original quarter).1 rfl time
  have old := Strip.physical_value (source_realization quarter) (sourceLeaves.get quarter)
    (source_leaf_original quarter).1 rfl (1 - time)
  change Path.value (sourceSideForward quarter 3) 1 time =
    (let actual := transform (sourceMatrices quarter (1 - (0 + time * (1 - 0)))) (sourceVector quarter)
     (⟨actual.x, actual.y⟩ : Pair Rational 1)) at new
  have same : (0 : Rational) + time * (1 - 0) = time := by ring1
  have reflected : (0 : Rational) + (1 - time) * (1 - 0) = 1 - time := by ring1
  rewrite [same] at new
  change Path.value (sourcePhysical quarter) 1 (1 - time) =
    (let actual := transform (sourceMatrices quarter (0 + (1 - time) * (1 - 0))) (sourceVector quarter)
     (⟨actual.x, actual.y⟩ : Pair Rational 1)) at old
  rewrite [reflected] at old
  exact new.trans old.symm

/-- The native target physical side has the true spatial negative and time reflection of its old opposite-frame side. -/
public theorem image_physical_forward (quarter : Quadrant) (time : Rational) :
    Path.value (imageSideForward quarter 3) 1 time = -Path.value (imagePhysical quarter) 1 (1 - time) := by
  have new := Strip.physical_value (image_realization_forward quarter) (imageLeavesForward.get quarter)
    (image_leaf_forward_original quarter).1 rfl time
  have old := Strip.physical_value (image_realization quarter) (imageLeaves.get quarter)
    (image_leaf_original quarter).1 rfl (1 - time)
  have same : (0 : Rational) + time * (1 - 0) = time := by ring1
  have reflected : (0 : Rational) + (1 - time) * (1 - 0) = 1 - time := by ring1
  change Path.value (imageSideForward quarter 3) 1 time =
    (let actual := transform (imageMatrices quarter (1 - (0 + time * (1 - 0)))) (imageReferencesForward quarter)
     (⟨actual.x, actual.y⟩ : Pair Rational 1)) at new
  rewrite [same] at new
  change Path.value (imagePhysical quarter) 1 (1 - time) =
    (let actual := transform (imageMatrices quarter (0 + (1 - time) * (1 - 0))) (imageVector quarter)
     (⟨actual.x, actual.y⟩ : Pair Rational 1)) at old
  rewrite [reflected] at old
  apply new.trans
  rewrite [old]
  dsimp only [imageReferencesForward]
  rewrite [vectorOfFn_apply, Point.Vector.transform_opposite]
  apply Pair.ext <;> rfl

/-- Native source connectors are exact unit views of the old upper and lower connectors in reversed order. -/
public theorem source_connector_forward (quarter : Quadrant) (reversed : Bool) (time : Rational) :
    Path.value (sourceSideForward quarter (if reversed then 0 else 2)) 1 time =
      Path.value (sourceSide quarter (if reversed then 2 else 0)) 1 (1 - time) := by
  have actual := Strip.connector_value (source_realization_forward quarter) (sourceLeavesForward.get quarter)
    (source_leaf_forward_original quarter).1 rfl rfl reversed time
  cases reversed with
  | false => exact actual.trans (source_initial_value quarter time).symm
  | true => exact actual.trans (source_terminal_value quarter time).symm

/-- Read an original target side at its retained old leaf occurrence. -/
private abbrev imageSideOriginal (quarter : Quadrant) (side : Fin 4) :=
  path (imageLeaves.get quarter).originalPaths (.boundary side)

/-- Read the independent original target comparison beside its new native view. -/
private abbrev imageScanOriginal (quarter : Quadrant) (side : Fin 4) :=
  comparison (imageLeaves.get quarter).originalComparisons (.boundary side)

/-- Native target connectors keep the genuine spatial negative as they exchange their original endpoints. -/
private theorem image_connector_forward (quarter : Quadrant) (reversed : Bool) (time : Rational) :
    Path.value (imageSideForward quarter (if reversed then 0 else 2)) 1 time =
      -Path.value (imageSideOriginal quarter (if reversed then 2 else 0)) 1 (1 - time) := by
  have new := Strip.connector_value (image_realization_forward quarter) (imageLeavesForward.get quarter)
    (image_leaf_forward_original quarter).1 rfl rfl reversed time
  have old := Strip.connector_value (image_realization quarter) (imageLeaves.get quarter)
    (image_leaf_original quarter).1 rfl rfl (!reversed) (1 - time)
  cases reversed with
  | false =>
      change Path.value (imageSideForward quarter 2) 1 time =
        -Path.value (imageSideOriginal quarter 0) 1 (1 - time)
      change Path.value (imageSideForward quarter 2) 1 time =
        (let actual := transform (Matrix.identityInterpolation (imageMatrices quarter 1) time)
          (imageReferencesForward quarter)
         (⟨actual.x, actual.y⟩ : Pair Rational 1)) at new
      change Path.value (imageSideOriginal quarter 0) 1 (1 - time) =
        (let actual := transform (Matrix.identityInterpolation (imageMatrices quarter 1) (1 - (1 - time)))
          (imageVector quarter)
         (⟨actual.x, actual.y⟩ : Pair Rational 1)) at old
      have involution : (1 : Rational) - (1 - time) = time := by ring1
      rewrite [involution] at old
      apply new.trans
      rewrite [old]
      dsimp only [imageReferencesForward]
      rewrite [vectorOfFn_apply, Point.Vector.transform_opposite]
      apply Pair.ext <;> rfl
  | true =>
      change Path.value (imageSideForward quarter 0) 1 time =
        -Path.value (imageSideOriginal quarter 2) 1 (1 - time)
      change Path.value (imageSideForward quarter 0) 1 time =
        (let actual := transform (Matrix.identityInterpolation (imageMatrices quarter 0) (1 - time))
          (imageReferencesForward quarter)
         (⟨actual.x, actual.y⟩ : Pair Rational 1)) at new
      change Path.value (imageSideOriginal quarter 2) 1 (1 - time) =
        (let actual := transform (Matrix.identityInterpolation (imageMatrices quarter 0) (1 - time))
          (imageVector quarter)
         (⟨actual.x, actual.y⟩ : Pair Rational 1)) at old
      apply new.trans
      rewrite [old]
      dsimp only [imageReferencesForward]
      rewrite [vectorOfFn_apply, Point.Vector.transform_opposite]
      apply Pair.ext <;> rfl

/-- Retain the full inverse lift, both cut carries and exact raw correction of two actual reflected scans. -/
@[expose] public def ScanReflection {sourceEdge imageEdge : PolynomialEdge}
    (source : Comparison sourceEdge (1 : Rational)) (image : Comparison imageEdge (1 : Rational))
    (phase : Pair Rational 1) : Prop :=
  image.traversal.turn = source.traversal.turn.inverse ∧
    image.traversal.crossings + source.traversal.crossings =
      Direction.branchCarry image.traversal.initial.direction image.traversal.terminal.direction +
        Direction.branchCarry source.traversal.initial.direction source.traversal.terminal.direction -
          Direction.branchCarry source.traversal.turn.direction Direction.one ∧
    imageEdge.doubledWinding = -sourceEdge.doubledWinding -
      (Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.lower *
        (phase.im * sourceEdge.imagPart.eval source.interval.upper)) : Int) +
      Sign.Jump.signJump 1 (imageEdge.imagPart.eval image.interval.upper *
        (phase.im * sourceEdge.imagPart.eval source.interval.lower))

/-- Original unit endpoints and an actual reflected coefficient relation derive all scan readbacks together. -/
private theorem reflection_of_units {sourceEdge imageEdge : PolynomialEdge}
    (source : Comparison sourceEdge (1 : Rational)) (image : Comparison imageEdge (1 : Rational))
    (sourceUnits : sourceEdge.start = 0 ∧ sourceEdge.stop = 1)
    (imageUnits : imageEdge.start = 0 ∧ imageEdge.stop = 1)
    (phase : Pair Rational 1) (nonzero : phase ≠ 0)
    (actual : ∀ time, Path.value imageEdge 1 time = phase * Path.value sourceEdge 1 (1 - time)) :
    ScanReflection source image phase := by
  have sourceFirst := source.start_eq.trans sourceUnits.1
  have sourceLast := source.stop_eq.trans sourceUnits.2
  have imageFirst := image.start_eq.trans imageUnits.1
  have imageLast := image.stop_eq.trans imageUnits.2
  have proper : image.interval.lower < image.interval.upper := by
    rewrite [imageFirst, imageLast]
    decide
  have initial : 1 - image.interval.lower = source.interval.upper := by
    rewrite [imageFirst, sourceLast]
    decide
  have terminal : 1 - image.interval.upper = source.interval.lower := by
    rewrite [imageLast, sourceFirst]
    decide
  exact source.reflected_similarity_readings image proper 1 initial terminal phase nonzero
    (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one]
      exact actual time)

/-- The new source unit physical comparison preserves its old full lifted correction and raw normalization. -/
public theorem source_physical_reading_forward (quarter : Quadrant) :
    ScanReflection (sourceComparison quarter) (sourceScanForward quarter 3) 1 :=
  reflection_of_units _ _ ⟨(physical_units quarter).1, (physical_units quarter).2.1⟩
    ((sourceLeavesForward.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)) 1
    (by intro impossible; have scalar := congrArg Pair.re impossible; change (1 : Rational) = 0 at scalar
        exact (by decide : (1 : Rational) ≠ 0) scalar)
    (by intro time; rewrite [_root_.one_mul]; exact source_physical_forward quarter time)

/-- Every exchanged source connector keeps the independent old and new scan owners and both endpoint cuts. -/
private theorem source_connector_reading_forward (quarter : Quadrant) (reversed : Bool) :
    ScanReflection (sourceScan quarter (if reversed then 2 else 0))
      (sourceScanForward quarter (if reversed then 0 else 2)) 1 :=
  reflection_of_units _ _
    ((sourceLeaves.get quarter).law.2.1 (.boundary (if reversed then ⟨2, by decide⟩ else ⟨0, by decide⟩)))
    ((sourceLeavesForward.get quarter).law.2.1
      (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))) 1
    (by intro impossible; have scalar := congrArg Pair.re impossible; change (1 : Rational) = 0 at scalar
        exact (by decide : (1 : Rational) ≠ 0) scalar)
    (by intro time; rewrite [_root_.one_mul]; exact source_connector_forward quarter reversed time)

/-- The native target physical comparison retains the negative similarity's complete cut and raw corrections. -/
public theorem image_physical_reading_forward (quarter : Quadrant) :
    ScanReflection (imageComparison quarter) (imageScanForward quarter 3) (-1) :=
  reflection_of_units _ _ ⟨(physical_units quarter).2.2.1, (physical_units quarter).2.2.2⟩
    ((imageLeavesForward.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)) (-1)
    (by intro impossible; have scalar := congrArg Pair.re impossible; change (-1 : Rational) = 0 at scalar
        exact (by decide : (-1 : Rational) ≠ 0) scalar)
    (by
      intro time
      have actual := image_physical_forward quarter time
      apply actual.trans
      apply Pair.ext
      all_goals
        dsimp only [Pair.mul_re, Pair.mul_im, Pair.neg_re, Pair.neg_im, Pair.one_re, Pair.one_im]
        ring1)

/-- Both target connector comparisons retain the spatial sign and all original endpoint branch corrections. -/
private theorem image_connector_reading_forward (quarter : Quadrant) (reversed : Bool) :
    ScanReflection (imageScanOriginal quarter (if reversed then 2 else 0))
      (imageScanForward quarter (if reversed then 0 else 2)) (-1) :=
  reflection_of_units _ _
    ((imageLeaves.get quarter).law.2.1 (.boundary (if reversed then ⟨2, by decide⟩ else ⟨0, by decide⟩)))
    ((imageLeavesForward.get quarter).law.2.1
      (.boundary (if reversed then ⟨0, by decide⟩ else ⟨2, by decide⟩))) (-1)
    (by intro impossible; have scalar := congrArg Pair.re impossible; change (-1 : Rational) = 0 at scalar
        exact (by decide : (-1 : Rational) ≠ 0) scalar)
    (by
      intro time
      have actual := image_connector_forward quarter reversed time
      apply actual.trans
      change -Path.value (imageSideOriginal quarter (if reversed then 2 else 0)) 1 (1 - time) =
        (-1 : Pair Rational 1) *
          Path.value (imageSideOriginal quarter (if reversed then 2 else 0)) 1 (1 - time)
      apply Pair.ext
      all_goals
        dsimp only [Pair.mul_re, Pair.mul_im, Pair.neg_re, Pair.neg_im, Pair.one_re, Pair.one_im]
        ring1)

/-- The actual new source filling derives its native connector telescope and raw boundary cancellation. -/
private theorem source_filling_forward (quarter : Quadrant) :
    Lifted.compose (sourceScanForward quarter 2).traversal.turn (sourceScanForward quarter 3).traversal.turn =
      (sourceScanForward quarter 0).traversal.turn.inverse ∧
      boundaryCrossings (sourceLeavesForward.get quarter).originalComparisons = 0 ∧
      sumFin (fun index => (sourceSideForward quarter index).doubledWinding) = 0 :=
  Strip.connector_readings_of_comparisons (source_realization_forward quarter)
    (sourceLeavesForward.get quarter) (source_leaf_forward_original quarter).1 rfl
    (by decide : (0 : Rational) < 1) (sourceLeavesForward.get quarter).originalComparisons

/-- The true negative-reference target filling keeps its own native connector and raw boundary laws. -/
private theorem image_filling_forward (quarter : Quadrant) :
    Lifted.compose (imageScanForward quarter 2).traversal.turn (imageScanForward quarter 3).traversal.turn =
      (imageScanForward quarter 0).traversal.turn.inverse ∧
      boundaryCrossings (imageLeavesForward.get quarter).originalComparisons = 0 ∧
      sumFin (fun index => (imageSideForward quarter index).doubledWinding) = 0 :=
  Strip.connector_readings_of_comparisons (image_realization_forward quarter)
    (imageLeavesForward.get quarter) (image_leaf_forward_original quarter).1 rfl
    (by decide : (0 : Rational) < 1) (imageLeavesForward.get quarter).originalComparisons

/-- The new source physical side is the same original Ordinary curve at its genuine native forward time. -/
public theorem source_native_velocity (quarter : Quadrant) (time : Rational) :
    Path.value (sourceSideForward quarter 3) 1 time =
      sourceMultipliers quarter * Path.value (Ordinary.Scans.views quarter).edge 1 time :=
  (source_physical_forward quarter time).trans (source_forward_value quarter time)

/-- The new target keeps the original nonlinear common-time path, with its native outgoing sign and time reflection. -/
public theorem image_native_velocity (quarter : Quadrant) (time : Rational) :
    Path.value (imageSideForward quarter 3) 1 time =
      -(imageMultipliers quarter * Path.value (CommonTime.preparations.get quarter).edge 1 (1 - time)) :=
  (image_physical_forward quarter time).trans (congrArg Neg.neg (image_multiple quarter (1 - time)))

/-- Retain the genuine signed time reflection of one original equatorial phase polynomial.

Only the missing coefficient tables are constructed. The original phase
preparation, chart data, denominator and scanner remain separate owners.
-/
@[expose] public def phaseEdgeForward (quarter : Quadrant) : PolynomialEdge :=
  let reflected := (phasePreparations.get quarter).edge.affine 1 (-1) 0 1
  ⟨-reflected.realPart, -reflected.imagPart, 0, 1⟩

/-- Store the four missing native-forward phase coefficient pairs once. -/
@[expose] public def phaseEdgesForward := vectorOfFn phaseEdgeForward

/-- Reading a saved phase edge recovers its exact signed reflected construction. -/
public theorem phase_forward_edge (quarter : Quadrant) :
    phaseEdgesForward quarter = phaseEdgeForward quarter := by
  dsimp only [phaseEdgesForward]
  rewrite [vectorOfFn_apply]
  rfl

/-- Each native-forward phase uses its actual proper unit interval. -/
public theorem phase_forward_units (quarter : Quadrant) :
    (phaseEdgesForward quarter).start = 0 ∧ (phaseEdgesForward quarter).stop = 1 := by
  rewrite [phase_forward_edge]
  exact ⟨rfl, rfl⟩

/-- The saved native phase is the spatial negative of the original phase at reflected time. -/
private theorem phase_forward_value (quarter : Quadrant) (time : Rational) :
    Path.value (phaseEdgesForward quarter) 1 time =
      -Path.value (phasePreparations.get quarter).edge 1 (1 - time) := by
  rewrite [phase_forward_edge]
  apply Pair.ext
  all_goals
    dsimp only [phaseEdgeForward, Path.value, Pair.neg_re, Pair.neg_im]
    rewrite [DensePolynomial.eval_neg]
  · rewrite [PolynomialEdge.affine_real]
    exact congrArg (fun value : Rational => -value)
      (congrArg (phasePreparations.get quarter).edge.realPart.eval (by ring1 : 1 + -1 * time = 1 - time))
  · rewrite [PolynomialEdge.affine_imaginary]
    exact congrArg (fun value : Rational => -value)
      (congrArg (phasePreparations.get quarter).edge.imagPart.eval (by ring1 : 1 + -1 * time = 1 - time))

/-- Transport the old whole-path clearance to the signed reflected coefficient pair.

The positive numerical bound is the old stored bound. Interval inclusion
and exact affine substitution certify every new point, including both axes.
-/
public def phaseClearanceForward (quarter : Quadrant) :
    Certificate
      (phaseEdgeForward quarter).realPart (phaseEdgeForward quarter).imagPart
      ⟨0, 1, by decide⟩ :=
  let original := phaseClearances.get quarter
  let reflected := original.affine 1 (-1) (interval := ⟨0, 1, by decide⟩) (by
    intro time inside
    change 0 ≤ time ∧ time ≤ 1 at inside
    change (phasePreparations.get quarter).edge.start ≤ 1 + -1 * time ∧
      1 + -1 * time ≤ (phasePreparations.get quarter).edge.stop
    rewrite [(phasePreparations.get quarter).edge_start, (phasePreparations.get quarter).edge_stop]
    have value : (1 : Rational) + -1 * time = 1 - time := by ring1
    rewrite [value]
    exact ⟨Arithmetic.sub_nonneg_direct inside.2,
      (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩)
  reflected.negBoth

/-- The signed reflected clearance retains the exact original positive bound. -/
private theorem phase_forward_bound (quarter : Quadrant) :
    (phaseClearanceForward quarter).bound = (phaseClearances.get quarter).bound := by
  dsimp only [phaseClearanceForward]
  rewrite [Certificate.negBoth_bound,
    Certificate.affine_bound]
  rfl

/-- Materialize the four transported clearances once before scanning their saved phase edges. -/
public def phaseClearancesForward := DependentVector.ofFn phaseClearanceForward

/-- Independently scan each genuinely missing native-forward phase using its saved old-bound clearance. -/
@[expose] public def phaseComparisonsForward :
    DependentVector fun quarter : Quadrant => Comparison (phaseEdgesForward quarter) 1 :=
  DependentVector.ofFn fun quarter : Quadrant => by
    let edge := phaseEdgesForward quarter
    have proper : edge.start < edge.stop := by
      rewrite [(phase_forward_units quarter).1, (phase_forward_units quarter).2]
      decide
    have retained : ∀ (original : PolynomialEdge), original = phaseEdgeForward quarter →
        ∀ proper : original.start < original.stop,
        Certificate original.realPart original.imagPart
          ⟨original.start, original.stop, proper.le⟩ := by
      intro original same proper
      cases same
      exact phaseClearancesForward.get quarter
    exact Comparison.scan edge (by decide : (0 : Rational) < 1) proper
      (retained edge (phase_forward_edge quarter) proper)

/-- Native phase reflection retains the full old/new lift, both endpoint carries and raw winding normalization. -/
private theorem phase_readings_forward (quarter : Quadrant) :
    ScanReflection (phaseComparisons.get quarter) (phaseComparisonsForward.get quarter) (-1) :=
  reflection_of_units _ _
    ⟨(phasePreparations.get quarter).edge_start, (phasePreparations.get quarter).edge_stop⟩
    (phase_forward_units quarter) (-1)
    (by intro zero; have real := congrArg Pair.re zero
        change (-1 : Rational) = 0 at real
        exact (by decide : (-1 : Rational) ≠ 0) real)
    (by
      intro time
      apply (phase_forward_value quarter time).trans
      apply Pair.ext
      all_goals
        dsimp only [Pair.mul_re, Pair.mul_im, Pair.neg_re, Pair.neg_im, Pair.one_re, Pair.one_im]
        ring1)

/-- The actual native-forward phase has the positive half turn derived from its old opposite orientation. -/
private theorem phase_turn_forward (quarter : Quadrant) :
    (phaseComparisonsForward.get quarter).traversal.turn =
      Lifted.halfTurn (by decide : (0 : Rational) < 1) :=
  (phase_readings_forward quarter).1.trans
    ((congrArg Lifted.inverse (phase_turn quarter)).trans (Lifted.inverse_inverse _))

/-- The ordered four native phase readings retain two full turns, independently of any source normalization. -/
public theorem phase_fold_forward :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun quarter => (phaseComparisonsForward.get quarter).traversal.turn)
      (List.ofFn (fun quarter : Quadrant => quarter)) =
        Lifted.integerTurns (by decide : (0 : Rational) < 1) 2 := by
  have each := Lifted.sum_congr (by decide : (0 : Rational) < 1)
    (List.ofFn (fun quarter : Quadrant => quarter))
    (fun quarter => (phaseComparisonsForward.get quarter).traversal.turn)
    (fun _ => Lifted.halfTurn (by decide : (0 : Rational) < 1))
    (fun quarter _ => phase_turn_forward quarter)
  apply each.trans
  apply (Lifted.sum_constant (Lifted.halfTurn (by decide : (0 : Rational) < 1))
    (List.ofFn (fun quarter : Quadrant => quarter))).trans
  change Lifted.naturalMultiple (Lifted.halfTurn (by decide : (0 : Rational) < 1)) 4 = _
  have twice : Lifted.naturalMultiple (Lifted.halfTurn (by decide : (0 : Rational) < 1)) 2 =
      Lifted.fullTurn (by decide : (0 : Rational) < 1) := by
    change Lifted.compose (Lifted.compose (Lifted.zero (by decide : (0 : Rational) < 1))
      (Lifted.halfTurn (by decide : (0 : Rational) < 1)))
        (Lifted.halfTurn (by decide : (0 : Rational) < 1)) = _
    rewrite [Lifted.zero_compose]
    exact Lifted.halfTurn_compose _
  exact (Lifted.naturalMultiple_add (Lifted.halfTurn (by decide : (0 : Rational) < 1)) 2 2).trans
    ((congrArg₂ Lifted.compose twice twice).trans
      (Lifted.integerTurns_compose (by decide : (0 : Rational) < 1) 1 1))

/-- Reflection preserves the actual closed unit parameter domain. -/
private theorem reflected_time (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
  ⟨Arithmetic.sub_nonneg_direct inside.2,
    (Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq (by ring1)⟩

/-- The native-forward source velocity retains the old actual velocity at the genuine reflected time. -/
private abbrev sourceVectorsForward (quarter : Quadrant) (time : Rational) : Point Rational :=
  sourceVectors quarter (1 - time)

/-- The native-forward image is the negative old velocity, separately from differentiating a reflected curve. -/
private abbrev imageVectorsForward (quarter : Quadrant) (time : Rational) : Point Rational :=
  opposite (imageVectors quarter (1 - time))

/-- The original chart Jacobian and signed traversal derive the native-forward velocity incidence. -/
private theorem mapped_velocity_forward (quarter : Quadrant) (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    imageVectorsForward quarter time = Point.Vector.scale (-CommonTime.speed (1 - time))
      (transform (QuotientTrace.data quarter (1 - time)).jacobian (sourceVectorsForward quarter (1 - time))) := by
  dsimp only [imageVectorsForward, sourceVectorsForward]
  rewrite [mapped_velocity quarter (1 - time) (reflected_time time inside)]
  apply Point.ext <;> dsimp only [opposite, Point.Vector.scale] <;> ring1

/-- The original positive phase clearing and actual negative speed read the saved native-forward phase path. -/
private theorem phase_frame_reading_forward (quarter : Quadrant) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    Path.value (phaseEdgesForward quarter) 1 time =
      Pair.scale (phaseFrameClearing quarter (1 - time)) (Pair.scale (-CommonTime.speed (1 - time))
        (Pair.scale (seam quarter).source.quadrance⁻¹
          (⟨(transform (seam quarter).target.map.matrix
              (transform (QuotientTrace.data quarter (1 - time)).jacobian (sourceAxis quarter))).x,
            (transform (seam quarter).target.map.matrix
              (transform (QuotientTrace.data quarter (1 - time)).jacobian (sourceAxis quarter))).y⟩ :
            Pair Rational 1))) := by
  rewrite [phase_forward_value, phase_frame_reading quarter (1 - time) (reflected_time time inside)]
  apply Pair.ext <;> dsimp only [Pair.scale, Pair.neg_re, Pair.neg_im] <;> ring1

/-- The reflected source matrix retains the actual old frame and its genuine positive denominator clearing. -/
private theorem source_frame_value_forward (quarter : Quadrant) (time : Rational) :
    transform (sourceMatrices quarter (1 - (1 - time))) (sourceVector quarter) =
      Point.Vector.scale (CommonTime.sourceScale quarter (1 - time))
        (transform (seam quarter).source.map.matrix (sourceVectorsForward quarter (1 - time))) :=
  source_frame_value quarter (1 - time)

/-- The image matrix acts on the saved negative native ray with the actual negative target velocity. -/
private theorem image_frame_value_forward (quarter : Quadrant) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    transform (imageMatrices quarter (1 - time)) (imageReferencesForward quarter) =
      Point.Vector.scale (CommonTime.imageScale quarter (1 - time))
        (transform (seam quarter).target.map.matrix (imageVectorsForward quarter time)) := by
  dsimp only [imageReferencesForward, imageVectorsForward]
  rewrite [vectorOfFn_apply, Point.Vector.transform_opposite,
    image_frame_value quarter (1 - time) (reflected_time time inside), Point.Vector.transform_opposite]
  apply Point.ext <;> dsimp only [opposite, Point.Vector.scale] <;> ring1

/-- The same saved native-forward phase and target physical scan have exactly the same original unit interval. -/
private theorem phase_interval_forward (quarter : Quadrant) :
    (phaseComparisonsForward.get quarter).interval = (imageScanForward quarter 3).interval := by
  have phaseFirst := (phaseComparisonsForward.get quarter).start_eq.trans (phase_forward_units quarter).1
  have phaseLast := (phaseComparisonsForward.get quarter).stop_eq.trans (phase_forward_units quarter).2
  have imageUnits := (imageLeavesForward.get quarter).law.2.1 (.boundary ⟨3, by decide⟩)
  have imageFirst := (imageScanForward quarter 3).start_eq.trans imageUnits.1
  have imageLast := (imageScanForward quarter 3).stop_eq.trans imageUnits.2
  have equal (left right : Interval.Bounds) (initial : left.lower = right.lower)
      (terminal : left.upper = right.upper) : left = right := by
    cases left
    cases right
    dsimp only at initial terminal
    cases initial
    cases terminal
    rfl
  exact equal _ _ (phaseFirst.trans imageFirst.symm) (phaseLast.trans imageLast.symm)

/-- Actual native-forward geometry derives all three original scans' phase, lift, carries and raw corrections.

The chart isometry and its Jacobian are evaluated at reflected time. The
image velocity and phase both retain the true negative traversal sign;
the original positive clearings and all completed scan owners are unchanged.
-/
public theorem frame_readings_forward (quarter : Quadrant) :
    let source := sourceScanForward quarter 3
    let image := imageScanForward quarter 3
    let phase := phaseComparisonsForward.get quarter
    image.traversal.turn = Lifted.compose phase.traversal.turn source.traversal.turn.inverse ∧
      image.traversal.crossings = phase.traversal.crossings - source.traversal.crossings +
        Direction.carry (by decide : (0 : Rational) < 1)
          phase.traversal.terminal.direction source.traversal.initial.direction -
        Direction.carry (by decide : (0 : Rational) < 1)
          phase.traversal.initial.direction source.traversal.terminal.direction ∧
      (imageSideForward quarter 3).doubledWinding = (phaseEdgesForward quarter).doubledWinding -
        (sourceSideForward quarter 3).doubledWinding -
        (Sign.Jump.signJump 1 ((imageSideForward quarter 3).imagPart.eval image.interval.lower *
          ((phaseEdgesForward quarter).imagPart.eval image.interval.lower *
            (sourceSideForward quarter 3).imagPart.eval source.interval.upper)) : Int) +
        Sign.Jump.signJump 1 ((imageSideForward quarter 3).imagPart.eval image.interval.upper *
          ((phaseEdgesForward quarter).imagPart.eval image.interval.upper *
            (sourceSideForward quarter 3).imagPart.eval source.interval.lower)) := by
  dsimp only [sourceScanForward, imageScanForward, sourceSideForward, imageSideForward]
  apply Strip.physical_readings_of_frames (source_realization_forward quarter) (image_realization_forward quarter)
    (sourceLeavesForward.get quarter) (imageLeavesForward.get quarter)
    (source_leaf_forward_original quarter).1 (image_leaf_forward_original quarter).1 rfl rfl
    (by decide : (0 : Rational) < 1)
    (sourceLeavesForward.get quarter).originalComparisons (imageLeavesForward.get quarter).originalComparisons
    (phaseComparisonsForward.get quarter) (phase_interval_forward quarter)
    (fun _ _ => sourceForm quarter) (fun _ _ => imageForm quarter)
    (fun _ _ => Reference.common.maps.get
      (Seam.sourceCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face)
    (fun _ _ => Reference.common.maps.get
      (Seam.targetCorner (surface := Octahedron.surface) (equatorialCell quarter) false).face)
    (fun _ => sourceAxis quarter) (fun _ => imageAxis quarter)
    (fun _ _ => (seam quarter).source) (fun _ _ => (seam quarter).target)
    (fun time _ => (QuotientTrace.data quarter (1 - time)).invertible)
    (fun time _ => chartIsometries quarter (1 - time))
    (fun time _ => by
      rewrite [reference_factor, reference_factor]
      change (1 : Rational) = 1 * 1
      decide)
    (sourceVectorsForward quarter) (imageVectorsForward quarter) (fun time => -CommonTime.speed (1 - time))
    (mapped_velocity_forward quarter)
    (fun time => phaseFrameClearing quarter (1 - time))
    (fun time => CommonTime.sourceScale quarter (1 - time))
    (fun time => CommonTime.imageScale quarter (1 - time))
    (fun time inside => phase_frame_positive quarter (1 - time) (reflected_time time inside))
    (fun time _ => CommonTime.sourceScale_positive quarter (1 - time))
    (fun time inside => (by decide : (0 : Rational) < 1).trans_le
      (CommonTime.denominator_lower quarter (1 - time) (reflected_time time inside).1))
    (phase_frame_reading_forward quarter)
  · intro time _
    have scalar : (0 : Rational) + (1 - time) * (1 - 0) = 1 - time := by ring1
    change transform (sourceMatrices quarter (1 - (0 + (1 - time) * (1 - 0)))) (sourceVector quarter) = _
    rewrite [scalar]
    exact source_frame_value_forward quarter time
  · intro time inside
    have scalar : (0 : Rational) + time * (1 - 0) = time := by ring1
    change transform (imageMatrices quarter (1 - (0 + time * (1 - 0)))) (imageReferencesForward quarter) = _
    rewrite [scalar]
    exact image_frame_value_forward quarter time inside

open Purelib.Geometry.Plane (Quadrant)
open Purelib.Polynomial.Dense.Rational.Substitution

/-- The native-forward real table has the actual original real derivative at the reflected time. -/
private theorem phase_real_derivative_forward (quarter : Quadrant) (time : Rational) :
    (Derivative.derivative (phaseEdgesForward quarter).realPart).eval time =
      (Derivative.derivative (phasePreparations.get quarter).edge.realPart).eval (1 - time) := by
  rewrite [phase_forward_edge]
  change (Derivative.derivative
    (-(Affine.subst (phasePreparations.get quarter).edge.realPart 1 (-1)))).eval time = _
  rewrite [Derivative.eval_derivative_neg, Affine.derivative_eval]
  have reflected : (1 : Rational) + -1 * time = 1 - time := by ring1
  rewrite [reflected]
  ring1

/-- The native-forward imaginary table retains the same double sign in its true formal derivative. -/
private theorem phase_imaginary_derivative_forward (quarter : Quadrant) (time : Rational) :
    (Derivative.derivative (phaseEdgesForward quarter).imagPart).eval time =
      (Derivative.derivative (phasePreparations.get quarter).edge.imagPart).eval (1 - time) := by
  rewrite [phase_forward_edge]
  change (Derivative.derivative
    (-(Affine.subst (phasePreparations.get quarter).edge.imagPart 1 (-1)))).eval time = _
  rewrite [Derivative.eval_derivative_neg, Affine.derivative_eval]
  have reflected : (1 : Rational) + -1 * time = 1 - time := by ring1
  rewrite [reflected]
  ring1

/-- The two supplied actual derivative banks identify the true reflected phase tangent. -/
private theorem phase_tangent_forward (quarter : Quadrant)
    (original forward : VectorData (DensePolynomial Rational) 2)
    (originalSame : original = (phasePreparations.get quarter).edge.derivatives)
    (forwardSame : forward = (phaseEdgesForward quarter).derivatives) (time : Rational) :
    PolynomialEdge.tangent forward 1 time = PolynomialEdge.tangent original 1 (1 - time) := by
  rewrite [PolynomialEdge.tangent_readback _ _ forwardSame,
    PolynomialEdge.tangent_readback _ _ originalSame,
    phase_real_derivative_forward, phase_imaginary_derivative_forward]
  rfl

/-- Negating only the true position reverses the actual turning coefficient. -/
private theorem eta_opposite_position (position tangent : Pair Rational 1) :
    Differential.eta (-position) tangent = -Differential.eta position tangent := by
  dsimp only [Differential.eta]
  have norm : (-position).norm = position.norm := by
    dsimp only [Pair.norm]
    simp only [-eq_self, -iff_self, Pair.neg_re, Pair.neg_im]
    ring1
  rewrite [norm]
  simp only [-eq_self, -iff_self, Pair.neg_re, Pair.neg_im, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Signed parameter reflection reverses the actual phase turning form on the same original polynomial tables.

The supplied derivative banks belong to the old phase and its retained
native-forward image. The formal affine substitution chain rule supplies
both tangent coordinates; the original whole value law supplies the position.
Neither scan nor its endpoint or winding reading enters this coefficient law.
-/
private theorem phase_turning_forward (quarter : Quadrant)
    (original forward : VectorData (DensePolynomial Rational) 2)
    (originalSame : original = (phasePreparations.get quarter).edge.derivatives)
    (forwardSame : forward = (phaseEdgesForward quarter).derivatives) (time : Rational) :
    Path.turning (phaseEdgesForward quarter) forward 1 time =
      -Path.turning (phasePreparations.get quarter).edge original 1 (1 - time) := by
  dsimp only [Path.turning]
  rewrite [phase_forward_value, phase_tangent_forward quarter original forward originalSame forwardSame]
  exact eta_opposite_position _ _

open Purelib.Data.Vector.Basic (vectorOfFn_apply)

/-- The actual transformed phase position is nonzero by its original quotient and inverse-frame quadrances. -/
private theorem phase_position_nonzero (quarter : Quadrant) (time : Rational) :
    (phasePreparations.get quarter).position 1 time ≠ 0 := by
  intro zero
  have point : (phaseCurves quarter).point time = 0 := by
    apply Purelib.Data.Gaussian.Basic.ext
    · exact congrArg Pair.re zero
    · exact congrArg Pair.im zero
  have norm := phase_point_norm quarter time
  rewrite [point, Canonical.normSq_zero] at norm
  exact (by decide : ¬ ((0 : Rational) = 1)) norm

/-- The same nonzero constant inverse-frame factor preserves the old quotient's genuine angular source coefficient. -/
private theorem phase_coefficient (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (phasePreparations.get quarter).turningCoefficient 1 time =
      QuotientTrace.Windows.coefficient quarter time := by
  let source := (QuotientTrace.traces.get quarter).output.outputPrepared
  let target := phasePreparations.get quarter
  have same : phaseCurves quarter = _ := vectorOfFn_apply _ quarter
  let adopted := target.cast same
  have point : adopted.position 1 time =
      (⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) * source.position 1 time := by
    have actual := (QuotientTrace.traces.get quarter).output.outputCurve.scale_point (phaseFactors quarter) time
    apply Pair.ext
    · change (((QuotientTrace.traces.get quarter).output.outputCurve.scale (phaseFactors quarter)).point time).re = _
      rewrite [actual]
      change (phaseFactors quarter).re * _ - (phaseFactors quarter).im * _ =
        (phaseFactors quarter).re * _ - 1 * (phaseFactors quarter).im * _
      dsimp only [Prepared.position, Prepared.tangent]
      ring1
    · exact congrArg Canonical.im actual
  have tangent : adopted.tangent 1 time =
      (⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) * source.tangent 1 time := by
    have actual := source.differential.tangent_scale (phaseFactors quarter) adopted.differential time
    apply Pair.ext
    · change (adopted.differential.tangent time).re = _
      rewrite [actual]
      change (phaseFactors quarter).re * _ - (phaseFactors quarter).im * _ =
        (phaseFactors quarter).re * _ - 1 * (phaseFactors quarter).im * _
      dsimp only [Prepared.position, Prepared.tangent]
      ring1
    · exact congrArg Canonical.im actual
  have unit : (0 : Rational) + (1 - 0) * time = time := by ring1
  have span : (1 : Rational) - 0 = 1 := by decide
  have positionOriginal : adopted.position 1 (0 + (1 - 0) * time) =
      Pair.scale 1 ((⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) *
        source.position 1 (0 + (1 - 0) * time)) := by
    rewrite [unit, Pair.scale_one]
    exact point
  have tangentOriginal : Pair.scale (1 - 0) (adopted.tangent 1 (0 + (1 - 0) * time)) =
      Pair.scale 1 ((⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) *
        Pair.scale ((1 - 0) * 1) (source.tangent 1 (0 + (1 - 0) * time))) +
      Pair.scale 0 ((⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) *
        source.position 1 (0 + (1 - 0) * time)) := by
    have zero : Pair.scale 0 ((⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1) *
        source.position 1 time) = 0 := by
      apply Pair.ext <;> change (0 : Rational) * _ = 0 <;> exact Fraction.Field.zero_mul_direct _
    rewrite [unit, span, Fraction.Field.mul_one_direct, Pair.scale_one, Pair.scale_one,
      Pair.scale_one, zero]
    apply tangent.trans
    apply Pair.ext <;> change _ = _ + 0 <;> ring1
  have nonzero : source.position 1 (0 + (1 - 0) * time) ≠ 0 := by
    rewrite [unit]
    exact QuotientTrace.Windows.position_nonzero quarter time lower upper
  have actual := source.turningCoefficient_pullback_of_scaled_tangent adopted (by decide)
    (⟨(phaseFactors quarter).re, (phaseFactors quarter).im⟩ : Pair Rational 1)
    (phase_factor_nonzero quarter) time time 1 1 0 (by decide) nonzero positionOriginal tangentOriginal
  change adopted.turningCoefficient 1 time = source.turningCoefficient 1 time * 1 at actual
  rewrite [Purelib.Data.Gaussian.Basic.mul_one] at actual
  exact (target.turningCoefficient_congr adopted same rfl rfl 1 time).trans actual

/-- The retained native-forward phase reads the negative old physical frame coefficient at the reflected time.

The actual signed-reflected coordinate tables and their supplied formal
derivatives determine the left side. The old quotient preparation, constant
frame factor, genuine denominator domain and original whole angular source
coefficient determine the right side. No output or winding equality is input.
-/
private theorem phase_coefficient_forward (quarter : Quadrant)
    (forward : VectorData (DensePolynomial Rational) 2)
    (forwardSame : forward = (phaseEdgesForward quarter).derivatives) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    (⟨Path.turning (phaseEdgesForward quarter) forward 1 time, 0⟩ : Canonical) =
      -QuotientTrace.Windows.coefficient quarter (1 - time) := by
  have complementLower := Fraction.Order.Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - time ≤ 1 :=
    (Fraction.Order.Arithmetic.sub_le_sub_left_direct lower 1).trans_eq (by ring1)
  have old := (phasePreparations.get quarter).edge_turning
    (phasePreparations.get quarter).edge.derivatives rfl (1 - time)
    (phase_defined quarter (1 - time)) (phase_position_nonzero quarter (1 - time))
  have coefficient := ((phasePreparations.get quarter).turningCoefficient_unit 1 (1 - time)).symm.trans
    (phase_coefficient quarter (1 - time) complementLower complementUpper)
  have forwardValue := phase_turning_forward quarter
    (phasePreparations.get quarter).edge.derivatives forward rfl forwardSame time
  rewrite [forwardValue, old]
  exact (show (⟨-Differential.eta ((phasePreparations.get quarter).position 1 (1 - time))
      ((phasePreparations.get quarter).tangent 1 (1 - time)), 0⟩ : Canonical) =
        -(⟨Differential.eta ((phasePreparations.get quarter).position 1 (1 - time))
          ((phasePreparations.get quarter).tangent 1 (1 - time)), 0⟩ : Canonical) by
      apply Purelib.Data.Gaussian.Basic.ext
      · rfl
      · change (0 : Rational) = -0
        decide).trans (congrArg Neg.neg coefficient)

namespace Source

open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Coherent.Additive.Multiple
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Arithmetic
open Purelib.Examples.Geometry.Sphere.QuotientTrace

/-- Cache only the missing true coordinate derivatives of the four retained native-forward phase tables. -/
public def partials := DependentVector.ofFn fun quarter : Quadrant => (phaseEdgesForward quarter).derivatives

/-- Read the same missing derivative cache through its original coefficient-table equation. -/
public theorem partials_original (quarter : Quadrant) :
    partials.get quarter = (phaseEdgesForward quarter).derivatives := DependentVector.ofFn_get _ quarter

/-- Read the genuine native-forward phase turning coefficient using those retained original derivative tables. -/
@[expose] public def coefficient (quarter : Quadrant) (time : Rational) : Canonical :=
  ⟨Path.turning (phaseEdgesForward quarter) (partials.get quarter) 1 time, 0⟩

/-- The same actual phase coefficient is the negative retained frame coefficient under true parameter reflection. -/
private theorem coefficient_original (quarter : Quadrant) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    coefficient quarter time = -Windows.coefficient quarter (1 - time) :=
  phase_coefficient_forward quarter (partials.get quarter) (partials_original quarter) time lower upper

/-- Construct only the missing reversed whole programmes from the four retained original frame-source programmes. -/
@[expose] public def programs : VectorData RefinementProgram 4 := vectorOfFn fun quarter : Quadrant =>
  (Windows.Observations.source quarter).reverseParameter

/-- Each missing source programme keeps its exact original parameter-reversal parent. -/
private theorem program_original (quarter : Quadrant) :
    programs.get quarter = (Windows.Observations.source quarter).reverseParameter := vectorOfFn_apply _ quarter

/-- The actual reversed whole programme admits the signed-reflected polynomial phase coefficient. -/
public theorem admitted (quarter : Quadrant) : (programs.get quarter).Admits (coefficient quarter) := by
  rewrite [program_original]
  exact (Sources.whole_admitted quarter).reverseParameter.congr
    (fun time lower upper => (coefficient_original quarter time lower upper).symm)

/-- Complete each genuinely missing reversed-programme head once, preserving every old frame-source head. -/
@[expose] public def heads : VectorData CoherentNamed 4 :=
  vectorOfFn fun quarter : Quadrant => (programs.get quarter).output

/-- Every new source head retains its same reversed programme pointer. -/
public theorem head_original (quarter : Quadrant) : heads.get quarter = (programs.get quarter).output :=
  vectorOfFn_apply _ quarter

/-- Retain the genuinely missing four reversed-programme geometric observations once. -/
private def geometries : VectorData GeometricApproximation 4 := vectorOfFn fun quarter : Quadrant =>
  (programs.get quarter).geometric

/-- Each comparison keeps the original saved source head and its distinct new reversed-programme head. -/
private def Meaning (quarter : Quadrant) : Type := NamedEquivalent (heads.get quarter).name
  (CoherentNamed.neg (Sources.banks.get quarter).output).name

/-- Genuine coefficient reversal derives each original/new head comparison from the supplied observations. -/
private def prepare (quarter : Quadrant) : Meaning quarter :=
  equivalent_neg_of_add_zero (Sources.banks.get quarter).output (heads.get quarter)
    (RefinementProgram.Admits.reverse_output_zero_ofObservations
      (source := Windows.Observations.source quarter) (Sources.whole_admitted quarter) (admitted quarter)
      (coefficient_original quarter) (Sources.banks.get quarter).output (heads.get quarter)
      (Windows.Observations.sourceGeometries.get quarter) (geometries.get quarter)
      (Sources.banks.get quarter).output_original (head_original quarter)
      (vectorOfFn_apply _ quarter) (vectorOfFn_apply _ quarter))

/-- Retain all four actual coefficient-derived reversal controllers outside the whole-fold comparison. -/
private def meanings : DependentVector Meaning := .ofFn prepare

/-- Fold only the four new retained heads in the original native-quarter order. -/
@[expose] public def output : CoherentNamed := Sum.sumList (Windows.Observations.quarters.map heads.get)

/-- The original whole source fold reads its same saved heads in that exact native-quarter order. -/
private theorem old_output : Windows.Observations.output = Sum.sumList
    (Windows.Observations.quarters.map fun quarter => (Sources.banks.get quarter).output) :=
  congrArg Sum.sumList
    (Purelib.Data.List.OfFn.Basic.map_ofFn
      (function := fun quarter : Quadrant => quarter)
      (transform := fun quarter => (Sources.banks.get quarter).output)).symm

/-- The actual reflected phase source is the operational negative of the same old whole frame-source output.

The existing finite observed-fold engine consumes the four saved reversal
controllers, both retained whole folds and the original chronological word.
The old nonlinear three-window controllers and all twelve old heads remain
separate inputs through the retained old whole-source output.
-/
public def output_reading : NamedEquivalent output.name
    (CoherentNamed.neg Windows.Observations.output).name :=
  (Sum.scaled_ofObservations (fun quarter => (Sources.banks.get quarter).output) heads.get
    (CoherentNamed.Coherence.exact (-1))
    (fun quarter => (meanings.get quarter).trans
      (Mul.coherentMul_minus_one_left (Sources.banks.get quarter).output).symm)
    Windows.Observations.quarters Windows.Observations.output output old_output rfl).trans
      (Mul.coherentMul_minus_one_left Windows.Observations.output)

/-- Coefficient-derived phase source reversal consumes the original nonlinear window comparison and saved period. -/
public def period_reading : NamedEquivalent output.name
    (intMultiple 2 Links.Frame.period).name := by
  have old := Windows.Observations.source_meaning.trans Links.Frame.frame_period
  have reflected := output_reading.trans (coherentNeg_respects _ _ old)
  exact reflected.trans (coherent_doubleNeg (intMultiple 2 Links.Frame.period)).symm

/-- The source period coefficient is the winding of the same independently scanned native-forward phase word.

The programme admission and true reflected coefficient establish the source
interpretation first. The retained four phase comparisons then supply the
integer through their original complete lifted sum; no integer is inferred
from the programme output, a projected rotation or an exponential kernel.
-/
private def scanned_period_reading : NamedEquivalent output.name
    (intMultiple (Lifted.sum (by decide : (0 : Rational) < 1)
      (fun quarter => (phaseComparisonsForward.get quarter).traversal.turn)
      Windows.Observations.quarters).winding Links.Frame.period).name := by
  have winding := congrArg Lifted.winding phase_fold_forward
  change (Lifted.sum (by decide : (0 : Rational) < 1)
    (fun quarter => (phaseComparisonsForward.get quarter).traversal.turn)
    Windows.Observations.quarters).winding = 2 at winding
  exact Eq.ndrec (motive := fun count : Int => NamedEquivalent output.name
    (intMultiple count Links.Frame.period).name) period_reading winding.symm

end Source

end Purelib.Examples.Geometry.Sphere.Reference.Seams.EquatorialStrips.Orientation

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding
open Purelib.Data.Rat
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Topology.Surface.Triangulation
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

/-- The old source lower endpoint retains its actual cleared vector at the native edge finish. -/
public theorem source_lower (quadrant : Quadrant) :
    Path.value (EquatorialStrips.sourceEdges quadrant) 1 0 = (⟨16, 16⟩ : Pair Rational 1) := by
  dsimp only [EquatorialStrips.sourceEdges]
  rewrite [vectorOfFn_apply, EquatorialStrips.frame_edge_value, affine_value]
  have time : (1 : Rational) + -1 * 0 = 1 := by decide
  rewrite [time, Ordinary.Scans.value, EquatorialStrips.source_matrix,
    EquatorialStrips.source_axis, Curved.chord_tangent]
  revert quadrant
  decide

/-- The old source upper endpoint is the genuine cleared initial tangent of its native oriented edge. -/
public theorem source_upper (quadrant : Quadrant) :
    Path.value (EquatorialStrips.sourceEdges quadrant) 1 1 = (⟨2, -2⟩ : Pair Rational 1) := by
  dsimp only [EquatorialStrips.sourceEdges]
  rewrite [vectorOfFn_apply, EquatorialStrips.frame_edge_value, affine_value]
  have time : (1 : Rational) + -1 * 1 = 0 := by decide
  rewrite [time, Ordinary.Scans.value, EquatorialStrips.source_matrix,
    EquatorialStrips.source_axis, Curved.chord_tangent]
  revert quadrant
  decide

/-- Original whole scan clearing gives the complete actual image vector in its supplied opposite-target frame. -/
private theorem image_clearing (quadrant : Quadrant) (time : Rational) (lower : 0 ≤ time) :
    Path.value (EquatorialStrips.imageEdges quadrant) 1 time =
      let original := Path.value (Ordinary.Scans.views quadrant).edge 1 time
      let conjugate : Point Rational := ⟨original.re, -original.im⟩
      let mapped := transform (EquatorialStrips.seam quadrant).target.map.matrix conjugate
      Pair.scale (CommonTime.clearing quadrant time) (⟨mapped.x, mapped.y⟩ : Pair Rational 1) := by
  dsimp only [EquatorialStrips.imageEdges]
  rewrite [vectorOfFn_apply, EquatorialStrips.frame_edge_value, EquatorialStrips.frame_edge_value,
    CommonTime.cleared_values quadrant time lower]
  apply Pair.ext
  all_goals
    dsimp only [transform, Purelib.LinearAlgebra.Coordinates2.Matrix.scalarScale,
      Purelib.LinearAlgebra.Coordinates2.Matrix.identity, Pair.scale]
    simp only [Pair.mul_re, Pair.mul_im]
    dsimp only [Pair.conjugate]
    ring1

/-- Each saved image coefficient endpoint retains its true opposite-frame conjugate vector. -/
private theorem image_endpoint_vector (quadrant : Quadrant) (terminal : Bool) :
    (let time : Rational := if terminal then 1 else 0
     let original := Path.value (Ordinary.Scans.views quadrant).edge 1 time
     let conjugate : Point Rational := ⟨original.re, -original.im⟩
     let mapped := transform (EquatorialStrips.seam quadrant).target.map.matrix conjugate
     (⟨mapped.x, mapped.y⟩ : Pair Rational 1)) =
      if terminal then ⟨16, -16⟩ else ⟨2, 2⟩ := by
  cases terminal
  all_goals
    dsimp only
    rewrite [Ordinary.Scans.value, EquatorialStrips.image_matrix,
      EquatorialStrips.image_axis, Curved.chord_tangent]
    revert quadrant
    decide

/-- The image lower endpoint retains its own original strict positive clearing. -/
public theorem image_lower (quadrant : Quadrant) :
    Path.value (EquatorialStrips.imageEdges quadrant) 1 0 =
      Pair.scale (CommonTime.clearing quadrant 0) (⟨2, 2⟩ : Pair Rational 1) :=
  (image_clearing quadrant 0 (by decide)).trans
    (congrArg (Pair.scale (CommonTime.clearing quadrant 0)) (image_endpoint_vector quadrant false))

/-- The image upper endpoint keeps the independent original common-time clearing scale. -/
public theorem image_upper (quadrant : Quadrant) :
    Path.value (EquatorialStrips.imageEdges quadrant) 1 1 =
      Pair.scale (CommonTime.clearing quadrant 1) (⟨16, -16⟩ : Pair Rational 1) :=
  (image_clearing quadrant 1 (by decide)).trans
    (congrArg (Pair.scale (CommonTime.clearing quadrant 1)) (image_endpoint_vector quadrant true))

/-- Every old source lower matrix reads the same genuine cleared endpoint without evaluating its factory. -/
public theorem source_lower_matrix (quadrant : Quadrant) :
    EquatorialStrips.sourceMatrices quadrant 0 = (⟨8, -8, 8, 8⟩ : Matrix Rational) := by
  have real := congrArg Pair.re (source_lower quadrant)
  have imaginary := congrArg Pair.im (source_lower quadrant)
  dsimp only [Path.value] at real imaginary
  dsimp only [EquatorialStrips.sourceMatrices, EquatorialStrips.coefficientMatrix]
  rewrite [real, imaginary]
  decide

/-- Every old source upper matrix retains its true native-start tangent and actual half coefficient. -/
public theorem source_upper_matrix (quadrant : Quadrant) :
    EquatorialStrips.sourceMatrices quadrant 1 = (⟨1, 1, -1, 1⟩ : Matrix Rational) := by
  have real := congrArg Pair.re (source_upper quadrant)
  have imaginary := congrArg Pair.im (source_upper quadrant)
  dsimp only [Path.value] at real imaginary
  dsimp only [EquatorialStrips.sourceMatrices, EquatorialStrips.coefficientMatrix]
  rewrite [real, imaginary]
  decide

namespace First

/-- Retain the actual first equatorial corner's two native rays in its same cached face chord frame. -/
@[expose] public def rays : Point Rational × Point Rational :=
  let corner : Corner Octahedron.owner := ⟨sourceFace 0, 1⟩
  let matrix := (Chords.frames.get corner.face).map.matrix
  ⟨transform matrix ((realization.face corner.face).triangle.edgeVectorAt corner.position),
    transform matrix ((realization.face corner.face).triangle.rightVectorAt corner.position)⟩

/-- The retained native rays read their genuine noncollinear common-frame coordinates. -/
private theorem rays_value : rays = ((⟨2, 0⟩ : Point Rational), (⟨1, 1⟩ : Point Rational)) := by
  have left : (realization.face (sourceFace 0)).triangle.edgeVectorAt 1 = EquatorialStrips.sourceAxis 0 := rfl
  have right := (Curved.Corners.reference_pair (⟨sourceFace 0, 1⟩ : Corner Octahedron.owner)).2
  dsimp only [Curved.Corners.referenceRight] at right
  have rightPoint : (realization.face (sourceFace 0)).triangle.rightVectorAt 1 =
      (⟨-1, 0⟩ : Point Rational) := by
    apply Point.ext
    · exact (congrArg Canonical.re right).trans (by decide)
    · exact (congrArg Canonical.im right).trans (by decide)
  have axis : EquatorialStrips.sourceAxis 0 = (⟨-1, 1⟩ : Point Rational) := by
    rewrite [EquatorialStrips.source_axis, Curved.chord_tangent]
    decide
  dsimp only [rays]
  rewrite [Chords.source_matrix]
  change (transform (EquatorialStrips.seam 0).source.map.matrix _,
    transform (EquatorialStrips.seam 0).source.map.matrix _) = _
  rewrite [EquatorialStrips.source_matrix, left, rightPoint, axis]
  decide

/-- The missing corner matrix uses the same actual cleared equatorial start action and retained radial ray. -/
@[expose] public def matrix : Matrix Rational :=
  let mapped := transform (EquatorialStrips.sourceMatrices 0 1) rays.1
  let column : Point Rational := ⟨mapped.x / 2, mapped.y / 2⟩
  ⟨column.x, rays.2.x - column.x, column.y, rays.2.y - column.y⟩

/-- The retained endpoint matrix and real native rays derive the full corner matrix. -/
public theorem matrix_value : matrix = (⟨1, 0, -1, 2⟩ : Matrix Rational) := by
  dsimp only [matrix]
  rewrite [rays_value, source_upper_matrix]
  decide

/-- Retain the same actual corner matrix as constant polynomial coefficients. -/
@[expose] public def matrixTables : Matrix (Sparse Rational 2) := Matrix.map Sparse.constant matrix

/-- Construct the actual affine chord of the two retained original native rays once. -/
@[expose] public def rayTables : Point (Sparse Rational 2) :=
  let time := Sparse.atom (1 : Fin 2)
  let complement := Sparse.sub (Sparse.constant 1) time
  ⟨Sparse.add (Sparse.mul complement (Sparse.constant rays.1.x)) (Sparse.mul time (Sparse.constant rays.2.x)),
    Sparse.add (Sparse.mul complement (Sparse.constant rays.1.y)) (Sparse.mul time (Sparse.constant rays.2.y))⟩

/-- The original matrix-coefficient constructor builds only the missing two-parameter corner homotopy. -/
@[expose] public def coordinates := Grid.Matrix.coefficients matrixTables rayTables

/-- Actual matrix and ray coefficient readbacks give the complete same-parent corner interpolation. -/
private theorem realized : Grid.Matrix.Corner.Realization matrix rays.1 rays.2 coordinates := by
  intro point
  have actual := Grid.Matrix.coefficients_value matrixTables rayTables point
  dsimp only [matrixTables, rayTables, Matrix.map] at actual
  repeat first
    | rewrite [Sparse.eval_constant] at actual
    | rewrite [Sparse.eval_add] at actual
    | rewrite [Sparse.eval_mul] at actual
    | rewrite [Sparse.eval_sub] at actual
    | rewrite [Sparse.eval_atom] at actual
  rewrite [Point.environment_one] at actual
  apply actual.trans
  apply congrArg (transform (Matrix.identityInterpolation matrix point.re))
  apply Point.ext <;> dsimp only [Point.Affine.affineCombination]

/-- The first corner's original image has horizontal coordinate `2 - v`. -/
public theorem horizontal_value (point : Canonical) :
    (Grid.image (coordinates 0) (coordinates 1) point).x = 2 - point.im := by
  have actual := congrArg Point.x (realized point)
  rewrite [matrix_value, rays_value] at actual
  apply actual.trans
  dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
    Matrix.identity, Point.Affine.affineCombination]
  ring1

/-- The first corner's horizontal coordinate is at least one on its original unit box. -/
public theorem horizontal_lower (point : Canonical) (inside : Box.unit.Contains point) :
    (1 : Rational) ≤ (Grid.image (coordinates 0) (coordinates 1) point).x := by
  change 0 ≤ point.re ∧ point.re ≤ 1 ∧ 0 ≤ point.im ∧ point.im ≤ 1 at inside
  rewrite [horizontal_value]
  exact (show (1 : Rational) = 2 - 1 by decide).trans_le
    (Fraction.Order.Arithmetic.sub_le_sub_left_direct inside.2.2.2 2)

/-- The retained corner image selects its horizontal coordinate at the lower-left vertex. -/
private theorem horizontal_pivot :
    Point.Vector.Pivot.axis (Grid.image (coordinates 0) (coordinates 1) (Grid.vertices Box.unit 0)) = false := by
  have origin : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have value : Grid.image (coordinates 0) (coordinates 1) (⟨0, 0⟩ : Canonical) =
      (⟨2, 0⟩ : Point Rational) := by
    have actual := realized (⟨0, 0⟩ : Canonical)
    rewrite [matrix_value, rays_value] at actual
    exact actual.trans (by decide)
  rewrite [origin, value]
  exact EquatorialStrips.Orientation.real_pivot _ (by decide) rfl

/-- Construct a unit-box leaf from the original corner coordinates and their horizontal floor. -/
private def horizontalLeaf : Grid.LeafData (coordinates 0) (coordinates 1) Box.unit (1 ^ 2) :=
  Grid.ofCoordinateLower (coordinates 0) (coordinates 1) Box.unit false 1 (by decide)
    horizontal_pivot horizontal_lower

/-- The original affine-ray floor is no larger than the direct horizontal square floor. -/
private theorem original_floor_le : Point.Vector.affineNormSqFloor rays.1 rays.2 / 8 ≤ (1 : Rational) ^ 2 := by
  have bound := Point.Vector.affine_normSq_lower rays.1 rays.2 0
  have readback : ((1 - (0 : Rational)) * rays.1.x + 0 * rays.2.x) ^ 2 +
      ((1 - (0 : Rational)) * rays.1.y + 0 * rays.2.y) ^ 2 = 4 := by
    rewrite [rays_value]
    decide
  apply (Fraction.Order.Field.div_le_iff_pos (by decide : (0 : Rational) < 8)).mpr
  exact (bound.trans_eq readback).trans (by decide)

/-- Construct one unit-box leaf from the original corner coefficient pair and its positive horizontal floor.

The leaf retains the canonical vertices and polynomial restrictions built from
the same coordinates. Its floor index is the separately prepared grid's original
affine-ray floor; the construction asserts no refinement depth for that grid.
-/
public def leaf : Grid.LeafData (coordinates 0) (coordinates 1) Box.unit
    (Point.Vector.affineNormSqFloor rays.1 rays.2 / 8) := by
  let original := horizontalLeaf
  refine ⟨original.vertices, original.originalPaths, original.originalComparisons, original.centers, ?_⟩
  obtain ⟨inside, unit, realization, endpoints, opposite, centers, floor, products⟩ := original.law
  exact ⟨inside, unit, realization, endpoints, opposite, centers,
    fun face => original_floor_le.trans (floor face), products⟩

/-- The direct leaf retains the original unit-box vertices. -/
public theorem leaf_vertices : leaf.vertices = Grid.vertices Box.unit := by
  change horizontalLeaf.vertices = Grid.vertices Box.unit
  exact Grid.ofCoordinateLower_vertices (coordinates 0) (coordinates 1) Box.unit false 1
    (by decide) horizontal_pivot horizontal_lower

/-- The complete bottom curve is the actual reversed upper connector of the saved equatorial leaf. -/
public theorem bottom (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 1) =
      Path.value (path (EquatorialStrips.sourceLeaves.get 0).originalPaths (.boundary ⟨0, by decide⟩))
        1 (1 - time) := by
  have actual := Grid.Matrix.Corner.bottom realized time
  have original := Strip.connector_value (EquatorialStrips.source_realization 0)
    (EquatorialStrips.sourceLeaves.get 0) (EquatorialStrips.source_leaf_original 0).1 rfl rfl true (1 - time)
  apply (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
  dsimp only at original
  change Path.value (path (EquatorialStrips.sourceLeaves.get 0).originalPaths (.boundary ⟨0, by decide⟩)) 1 (1 - time) =
    (⟨(transform (Matrix.identityInterpolation (EquatorialStrips.sourceMatrices 0 1) (1 - (1 - time)))
      (EquatorialStrips.sourceVector 0)).x,
      (transform (Matrix.identityInterpolation (EquatorialStrips.sourceMatrices 0 1) (1 - (1 - time)))
      (EquatorialStrips.sourceVector 0)).y⟩ : Pair Rational 1) at original
  refine Eq.trans ?_ original.symm
  have complement : (1 : Rational) - (1 - time) = time := by ring1
  rewrite [complement, matrix_value, rays_value, source_upper_matrix, (EquatorialStrips.vectors 0).1]
  apply Pair.ext <;> dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
    Matrix.identity] <;> ring1

/-- The same original radial occurrence retains its actual outgoing native axis. -/
private theorem radial_axis : RadialStrips.sourceAxis 0 = (⟨1, 0⟩ : Point Rational) := by
  dsimp only [RadialStrips.sourceAxis]
  rewrite [RadialStrips.reference_edge]
  decide

/-- The original radial source axis has its true nonzero image in the selected chord frame. -/
private theorem radial_ray :
    transform (Chords.frames.get (sourceFace 0)).map.matrix (RadialStrips.sourceAxis 0) =
      (⟨-1, -1⟩ : Point Rational) := by
  rewrite [Chords.source_matrix]
  change transform (EquatorialStrips.seam 0).source.map.matrix (RadialStrips.sourceAxis 0) = _
  rewrite [EquatorialStrips.source_matrix, radial_axis]
  decide

/-- Reexpression reads the same original radial frame and its retained coordinate ray. -/
private theorem radial_action :
    Gram.Frame.reexpression (RadialStrips.seam 0).source (Chords.frames.get (sourceFace 0)) *
      (⟨RadialStrips.sourceVector.x, RadialStrips.sourceVector.y⟩ : Pair Rational 1) =
        (⟨-1, -1⟩ : Pair Rational 1) := by
  have original := Gram.Frame.reexpression_value (RadialStrips.seam 0).source
    (Chords.frames.get (sourceFace 0)) (RadialStrips.sourceAxis 0)
  change (⟨(transform (Chords.frames.get (sourceFace 0)).map.matrix (RadialStrips.sourceAxis 0)).x,
    (transform (Chords.frames.get (sourceFace 0)).map.matrix (RadialStrips.sourceAxis 0)).y⟩ : Pair Rational 1) =
    Gram.Frame.reexpression (RadialStrips.seam 0).source (Chords.frames.get (sourceFace 0)) *
      (⟨RadialStrips.sourceVector.x, RadialStrips.sourceVector.y⟩ : Pair Rational 1) at original
  exact original.symm.trans (congrArg (fun vector : Point Rational =>
    (⟨vector.x, vector.y⟩ : Pair Rational 1)) radial_ray)

/-- The complete top is the negative same-frame reexpression of the retained radial upper connector. -/
private theorem negative_top (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) =
      -(Gram.Frame.reexpression (RadialStrips.seam 0).source (Chords.frames.get (sourceFace 0)) *
        Path.value (path RadialStrips.sourceLeaf.val.originalPaths (.boundary ⟨0, by decide⟩)) 1 time) := by
  have actual := Grid.Matrix.Corner.top realized time
  have fixed : transform (Matrix.identityInterpolation matrix (1 - time)) rays.2 = rays.2 := by
    rewrite [matrix_value, rays_value]
    apply Point.ext <;> dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
      Matrix.identity] <;> ring1
  have first := (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
    (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) fixed)
  have endpoint : (⟨rays.2.x, rays.2.y⟩ : Pair Rational 1) = - (⟨-1, -1⟩ : Pair Rational 1) := by
    rewrite [rays_value]
    decide
  have negative := congrArg (fun value : Pair Rational 1 => -value) radial_action
  have original := RadialStrips.source_connector true time
  exact first.trans (endpoint.trans (negative.symm.trans
    (congrArg (fun value : Pair Rational 1 =>
      -(Gram.Frame.reexpression (RadialStrips.seam 0).source (Chords.frames.get (sourceFace 0)) * value))
      original.symm)))

/-- The actual common-coordinate radial controller keeps the same retained ray, without a new source factor. -/
public theorem negative_top_common (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) =
      -Path.value (path (RadialStrips.Chords.leaves.get 0).val.originalPaths (.boundary ⟨0, by decide⟩)) 1 time := by
  have actual := Grid.Matrix.Corner.top realized time
  have fixed : transform matrix rays.2 = rays.2 := by
    rewrite [matrix_value, rays_value]
    decide
  have first := (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
    (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (Matrix.identityInterpolation_fixed matrix rays.2 (1 - time) fixed))
  have retained := RadialStrips.Chords.connector_value 0 true time
  have original : RadialStrips.Chords.rays 0 = transform (Chords.frames.get (sourceFace 0)).map.matrix
      (RadialStrips.sourceAxis 0) := by
    dsimp only [RadialStrips.Chords.rays]
    rewrite [vectorOfFn_apply]
    rfl
  have ray := original.trans radial_ray
  have endpoint : (⟨rays.2.x, rays.2.y⟩ : Pair Rational 1) = - (⟨-1, -1⟩ : Pair Rational 1) := by
    rewrite [rays_value]
    decide
  exact first.trans (endpoint.trans
    ((congrArg (fun vector : Point Rational => -(⟨vector.x, vector.y⟩ : Pair Rational 1)) ray.symm).trans
      (congrArg (fun value : Pair Rational 1 => -value) retained.symm)))

/-- The true fixed radial ray derives a uniform floor for the entire original corner homotopy. -/
private theorem image_floor : Grid.ImageFloor (coordinates 0) (coordinates 1) Box.unit
    (Point.Vector.affineNormSqFloor rays.1 rays.2 / 8) := by
  intro point inside
  let chord := Point.Affine.affineCombination (1 - point.im) rays.1 point.im rays.2
  have fixed : transform matrix rays.2 = rays.2 := by
    rewrite [matrix_value, rays_value]
    decide
  have noncollinear : rays.1.x * rays.2.y - rays.1.y * rays.2.x ≠ 0 := by
    rewrite [rays_value]
    decide
  have positive := Point.Vector.affineNormSqFloor_pos rays.1 rays.2 noncollinear
  have fixedPositive : (0 : Rational) < rays.2.x ^ 2 + rays.2.y ^ 2 := by
    rewrite [rays_value]
    decide
  have determinant : (1 : Rational) ≤ matrix.determinant := by
    rewrite [matrix_value]
    decide
  have bounded : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ (6 : Rational) := by
    rewrite [matrix_value]
    decide
  have vectorLower := Point.Vector.affine_normSq_lower rays.1 rays.2 point.im
  have paid := Matrix.identityInterpolation_normSq_lower_of_fixed matrix rays.2 chord point.re 1
    (Point.Vector.affineNormSqFloor rays.1 rays.2) 6 fixedPositive fixed
    ⟨inside.1, inside.2.1⟩ (by decide) (by decide) determinant positive.le vectorLower bounded
  have scalar : (1 : Rational) ^ 2 *
      Point.Vector.affineNormSqFloor rays.1 rays.2 / (2 + 6) =
      Point.Vector.affineNormSqFloor rays.1 rays.2 / 8 := by
    rewrite [show (1 : Rational) ^ 2 = 1 by decide, show (2 + 6 : Rational) = 8 by decide]
    exact congrArg (fun lower : Rational => lower / 8) (one_mul _)
  have actual := congrArg (fun vector : Point Rational => vector.x ^ 2 + vector.y ^ 2) (realized point)
  exact scalar.symm.trans_le (paid.trans_eq actual.symm)

/-- Retain both actual coefficient-bound caches before the original corner-grid constructor runs. -/
@[expose] public def coefficientBounds :=
  (Sparse.Bounds.bounds (coordinates 0) Box.unit.normSqBound,
    Sparse.Bounds.bounds (coordinates 1) Box.unit.normSqBound)

/-- The same fixed-ray floor is strictly positive for the genuine original noncollinear corner rays. -/
private theorem floor_positive :
    (0 : Rational) < Point.Vector.affineNormSqFloor rays.1 rays.2 / 8 := by
  have noncollinear : rays.1.x * rays.2.y - rays.1.y * rays.2.x ≠ 0 := by
    rewrite [rays_value]
    decide
  exact Fraction.Order.Field.div_pos_direct
    (Point.Vector.affineNormSqFloor_pos rays.1 rays.2 noncollinear) (by decide)

/-- Adopt the original corner leaf and coefficient caches as a single-cell grid. -/
public def prepared : Grid.Prepared Box.unit (coordinates 0) (coordinates 1)
    coefficientBounds.1 coefficientBounds.2
    (Point.Vector.affineNormSqFloor rays.1 rays.2 / 8) :=
  Grid.ofSingleLeaf Box.unit (coordinates 0) (coordinates 1)
    coefficientBounds.1 coefficientBounds.2 (Point.Vector.affineNormSqFloor rays.1 rays.2 / 8) leaf

/-- The retained corner grid has exactly the original canonical leaf vertices. -/
public theorem canonical : Grid.CanonicalVertices prepared :=
  Grid.ofSingleLeaf_vertices Box.unit (coordinates 0) (coordinates 1)
    coefficientBounds.1 coefficientBounds.2 (Point.Vector.affineNormSqFloor rays.1 rays.2 / 8) leaf leaf_vertices

/-- Construct the actual corner filling once from its same original retained preparation. -/
public def filled : Grid.Filled prepared := Grid.fill prepared ⟨by decide, by decide⟩

end First

namespace Last

/-- Retain the same source face's final native corner rays in its original cached chord frame. -/
@[expose] public def rays : Point Rational × Point Rational :=
  let corner : Corner Octahedron.owner := ⟨sourceFace 0, 2⟩
  let frame := (Chords.frames.get corner.face).map.matrix
  ⟨transform frame ((realization.face corner.face).triangle.edgeVectorAt corner.position),
    transform frame ((realization.face corner.face).triangle.rightVectorAt corner.position)⟩

/-- Both original final-corner rays derive their genuine noncollinear common-frame values. -/
private theorem rays_value : rays = ((⟨-1, 1⟩ : Point Rational), (⟨-2, 0⟩ : Point Rational)) := by
  have original := Curved.Corners.reference_pair (⟨sourceFace 0, 2⟩ : Corner Octahedron.owner)
  have left : (realization.face (sourceFace 0)).triangle.edgeVectorAt 2 = (⟨0, -1⟩ : Point Rational) := by
    apply Point.ext
    · exact (congrArg Canonical.re original.1).trans (by decide)
    · exact (congrArg Canonical.im original.1).trans (by decide)
  have right : (realization.face (sourceFace 0)).triangle.rightVectorAt 2 = (⟨1, -1⟩ : Point Rational) := by
    apply Point.ext
    · exact (congrArg Canonical.re original.2).trans (by decide)
    · exact (congrArg Canonical.im original.2).trans (by decide)
  dsimp only [rays]
  rewrite [Chords.source_matrix]
  change (transform (EquatorialStrips.seam 0).source.map.matrix _,
    transform (EquatorialStrips.seam 0).source.map.matrix _) = _
  rewrite [EquatorialStrips.source_matrix, left, right]
  decide

/-- The actual cleared equatorial terminal action and fixed radial ray determine the same final-corner matrix. -/
@[expose] public def matrix : Matrix Rational :=
  let mapped := transform (EquatorialStrips.sourceMatrices 0 0) rays.2
  let column : Point Rational := ⟨-mapped.x / 2, -mapped.y / 2⟩
  ⟨column.x, column.x - 1, column.y, column.y + 1⟩

/-- The original retained terminal coefficients derive the full matrix, including its positive off-diagonal product. -/
public theorem matrix_value : matrix = (⟨8, 7, 8, 9⟩ : Matrix Rational) := by
  dsimp only [matrix]
  rewrite [source_lower_matrix, rays_value]
  decide

/-- Store the actual final-corner matrix as constant polynomial coefficients. -/
@[expose] public def matrixTables : Matrix (Sparse Rational 2) := Matrix.map Sparse.constant matrix

/-- Build only the same two genuine native rays' affine chord coefficients. -/
@[expose] public def rayTables : Point (Sparse Rational 2) :=
  let time := Sparse.atom (1 : Fin 2)
  let complement := Sparse.sub (Sparse.constant 1) time
  ⟨Sparse.add (Sparse.mul complement (Sparse.constant rays.1.x)) (Sparse.mul time (Sparse.constant rays.2.x)),
    Sparse.add (Sparse.mul complement (Sparse.constant rays.1.y)) (Sparse.mul time (Sparse.constant rays.2.y))⟩

/-- Construct the missing final-corner homotopy with the original retained matrix-coefficient operation. -/
@[expose] public def coordinates := Grid.Matrix.coefficients matrixTables rayTables

/-- The actual supplied coefficient tables realize the complete two-parameter final-corner homotopy. -/
private theorem realized : Grid.Matrix.Corner.Realization matrix rays.1 rays.2 coordinates := by
  intro point
  have actual := Grid.Matrix.coefficients_value matrixTables rayTables point
  dsimp only [matrixTables, rayTables, Matrix.map] at actual
  repeat first
    | rewrite [Sparse.eval_constant] at actual
    | rewrite [Sparse.eval_add] at actual
    | rewrite [Sparse.eval_mul] at actual
    | rewrite [Sparse.eval_sub] at actual
    | rewrite [Sparse.eval_atom] at actual
  rewrite [Point.environment_one] at actual
  apply actual.trans
  apply congrArg (transform (Matrix.identityInterpolation matrix point.re))
  apply Point.ext <;> dsimp only [Point.Affine.affineCombination]

/-- The entire bottom agrees with the same retained common radial lower connector. -/
public theorem bottom (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 1) =
      Path.value (path (RadialStrips.Chords.leaves.get 1).val.originalPaths (.boundary ⟨2, by decide⟩)) 1 time := by
  have actual := Grid.Matrix.Corner.bottom realized time
  have fixed : transform matrix rays.1 = rays.1 := by
    rewrite [matrix_value, rays_value]
    decide
  have first := (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
    (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (Matrix.identityInterpolation_fixed matrix rays.1 time fixed))
  have original : RadialStrips.Chords.rays 1 = rays.1 := by
    dsimp only [RadialStrips.Chords.rays]
    rewrite [vectorOfFn_apply]
    rfl
  exact first.trans ((congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    original.symm).trans (RadialStrips.Chords.connector_value 1 false time).symm)

/-- The entire top is the negative reflected terminal connector of the actual saved equatorial leaf. -/
public theorem negative_top (time : Rational) :
    (⟨(Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates 0) (coordinates 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) =
      -Path.value (path (EquatorialStrips.sourceLeaves.get 0).originalPaths (.boundary ⟨2, by decide⟩))
        1 (1 - time) := by
  have actual := Grid.Matrix.Corner.top realized time
  have original := Strip.connector_value (EquatorialStrips.source_realization 0)
    (EquatorialStrips.sourceLeaves.get 0) (EquatorialStrips.source_leaf_original 0).1 rfl rfl false (1 - time)
  change Path.value (path (EquatorialStrips.sourceLeaves.get 0).originalPaths (.boundary ⟨2, by decide⟩)) 1 (1 - time) =
    (⟨(transform (Matrix.identityInterpolation (EquatorialStrips.sourceMatrices 0 0) (1 - time))
      (EquatorialStrips.sourceVector 0)).x,
      (transform (Matrix.identityInterpolation (EquatorialStrips.sourceMatrices 0 0) (1 - time))
      (EquatorialStrips.sourceVector 0)).y⟩ : Pair Rational 1) at original
  apply (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) actual).trans
  apply Eq.trans _ (congrArg (fun value : Pair Rational 1 => -value) original.symm)
  rewrite [matrix_value, rays_value, source_lower_matrix, (EquatorialStrips.vectors 0).1]
  apply Pair.ext <;> dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
    Matrix.identity, Pair.neg_re, Pair.neg_im] <;> ring1

/-- A genuine fixed radial ray gives a whole-box floor despite the actual positive off-diagonal product. -/
private theorem image_floor : Grid.ImageFloor (coordinates 0) (coordinates 1) Box.unit
    (Point.Vector.affineNormSqFloor rays.1 rays.2 / 260) := by
  intro point inside
  let chord := Point.Affine.affineCombination (1 - point.im) rays.1 point.im rays.2
  have fixed : transform matrix rays.1 = rays.1 := by
    rewrite [matrix_value, rays_value]
    decide
  have noncollinear : rays.1.x * rays.2.y - rays.1.y * rays.2.x ≠ 0 := by
    rewrite [rays_value]
    decide
  have positive := Point.Vector.affineNormSqFloor_pos rays.1 rays.2 noncollinear
  have fixedPositive : (0 : Rational) < rays.1.x ^ 2 + rays.1.y ^ 2 := by
    rewrite [rays_value]
    decide
  have determinant : (1 : Rational) ≤ matrix.determinant := by
    rewrite [matrix_value]
    decide
  have bounded : matrix.a ^ 2 + matrix.b ^ 2 + matrix.c ^ 2 + matrix.d ^ 2 ≤ (258 : Rational) := by
    rewrite [matrix_value, show (258 : Rational) = Fraction.Cast.fromInt 258 from
      Fraction.Cast.natCast_eq_fromInt 258]
    decide
  have vectorLower := Point.Vector.affine_normSq_lower rays.1 rays.2 point.im
  have paid := Matrix.identityInterpolation_normSq_lower_of_fixed matrix rays.1 chord point.re 1
    (Point.Vector.affineNormSqFloor rays.1 rays.2) 258 fixedPositive fixed
    ⟨inside.1, inside.2.1⟩ (by decide) (by decide) determinant positive.le vectorLower bounded
  have scalar : (1 : Rational) ^ 2 * Point.Vector.affineNormSqFloor rays.1 rays.2 / (2 + 258) =
      Point.Vector.affineNormSqFloor rays.1 rays.2 / 260 := by
    rewrite [show (1 : Rational) ^ 2 = 1 by decide, show (2 + 258 : Rational) = 260 by
      rewrite [show (258 : Rational) = Fraction.Cast.fromInt 258 from Fraction.Cast.natCast_eq_fromInt 258,
        show (260 : Rational) = Fraction.Cast.fromInt 260 from Fraction.Cast.natCast_eq_fromInt 260]
      decide]
    exact congrArg (fun lower : Rational => lower / 260) (one_mul _)
  have actual := congrArg (fun vector : Point Rational => vector.x ^ 2 + vector.y ^ 2) (realized point)
  exact scalar.symm.trans_le (paid.trans_eq actual.symm)

end Last

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs
