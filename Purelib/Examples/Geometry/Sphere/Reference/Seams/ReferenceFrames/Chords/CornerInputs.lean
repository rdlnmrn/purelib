module

import Purelib.Polynomial.Dense.Rational.Pair.Path.Basic
import Purelib.Algebra.Field.ExplicitField
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Algebra.Quadratic.Pair.Parameter
import Purelib.Algebra.Quadratic.Pair.Scale
import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Geometry.Triangles.Metric

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial
import Purelib.Topology.Surface.Triangulation.Corners
import Purelib.LinearAlgebra.Coordinates2.Matrix
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Affine

import Purelib.Geometry.Surfaces.Triangulation.Turning.Expression
import Purelib.Data.Rat.Sign.Jump
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Geometry.Rectangle.Partition.Program
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Plane.Point.Vector.Pivot
import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.LinearAlgebra.Coordinates2.Invertible
import Purelib.Data.Int.Arithmetic
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Polynomial.Clearance.Pair.Operations
import Purelib.Algebra.Quadratic.Pair.Norm
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.RationalFunctions.Curve.Turning
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Bounds.Horner
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Geometry.Rational.Polygon.Turning.Realization.Source
import Purelib.RationalFunctions.Curve.Canonical.Line.Segment
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.RationalFunctions.Curve.Turning.Restriction
import Purelib.Geometry.Space.Sphere.Stereographic.Cells
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Gaussian.Basic
import Purelib.Integration.Program.Gaussian.Admission
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Segment
import Purelib.RationalFunctions.Curve.Canonical.Line.Program
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Data.Rat.Interval.ConvexCombination
import Purelib.Geometry.Projective.Homography.Parameter
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Data.Rat.Fraction.Arithmetic

import Purelib.Topology.Surface.Triangulation.Octahedron
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Geometry.Plane.Metric.Frame
import Purelib.Geometry.Plane.Metric.Gram
import Purelib.Polynomial.Dense.Evaluation
import Purelib.LinearAlgebra.Coordinates2.Matrix.Interpolation
import Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.Path
import Purelib.Topology.Surface.Triangulation.Incidence
import Purelib.Integration.Program.Gaussian.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.RationalFunctions.Ascending.Rational.Evaluation

public import Purelib.Examples.Geometry.Sphere.Reference.Seams.Occurrences

/-!
# Reference Seams ReferenceFrames Chords CornerInputs on the original stereographic sphere

The original maps, curves, source programmes and retained caches remain
parents of these constructions and their exact geometric/source readbacks.
-/

open Purelib.Data.Rat.Fraction.Cast.Order (natCast_pos_direct)

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (transform opposite scale displacement transform_scale transform_displacement)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Data.Rat
open Purelib.Examples.Geometry.Sphere.Reference.Seams.RadialStrips (native_matrix input_form reference_factor)

/-- Read the constant quadratic action of the same saved common chord-frame matrix. -/
public def framePair (face : Fin 8) : Pair Rational 1 :=
  ⟨(frames.get face).map.matrix.a, (frames.get face).map.matrix.c⟩

/-- The same retained unit-metric frame acts through its actual quadratic coefficient pair. -/
private theorem frame_pair (face : Fin 8) (vector : Point Rational) :
    let actual := transform (frames.get face).map.matrix vector
    (⟨actual.x, actual.y⟩ : Pair Rational 1) = framePair face * ⟨vector.x, vector.y⟩ := by
  have original := native_matrix (frames.get face) (input_form _) (reference_factor _)
  dsimp only [framePair]
  rewrite [original]
  apply Pair.ext <;> dsimp only [transform, Pair.mul_re, Pair.mul_im] <;> ring1

/-- Invertibility of the original same-face frame excludes a zero multiplier. -/
private theorem frame_nonzero (face : Fin 8) : framePair face ≠ 0 := by
  have original := native_matrix (frames.get face) (input_form _) (reference_factor _)
  have positive := (frames.get face).oriented
  rewrite [original] at positive
  intro zero
  have real := congrArg Pair.re zero
  have imaginary := congrArg Pair.im zero
  dsimp only [framePair] at real imaginary
  rewrite [original] at real imaginary
  change _ = 0 at real imaginary
  change 0 < _ * _ - _ * _ at positive
  rewrite [real, imaginary] at positive
  exact (by decide : ¬(0 : Rational) < 0) (positive.trans_eq (by ring1))

/-- The old physical corner endpoints have their actual six same-frame coordinate pairs.

The original formal tangent cache and original native reference pair
supply the two scalar linear identities. Applying the same retained
frame and its genuine native-ray readbacks derives every signed pair;
no endpoint clearing or scan is reconstructed here.
-/
private theorem frame_actual_values (corner : Corner Octahedron.owner) :
    (transform (frames.get corner.face).map.matrix
        (⟨((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational),
      transform (frames.get corner.face).map.matrix
        (⟨((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational)) =
      if (entry corner.face).2 then
        if corner.position.val = 0 then ((⟨1, 1⟩ : Point Rational), (⟨-1, 1⟩ : Point Rational))
        else if corner.position.val = 1 then (⟨-2, 2⟩, ⟨-1, -1⟩) else (⟨1, -1⟩, ⟨1, 1⟩)
      else if corner.position.val = 0 then (⟨-1, -1⟩, ⟨1, -1⟩)
        else if corner.position.val = 1 then (⟨2, -2⟩, ⟨1, 1⟩) else (⟨-1, 1⟩, ⟨-1, -1⟩) := by
  have original :
      ((⟨((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational),
        (⟨((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational)) =
      (if corner.position.val = 1 then scale 2
          (displacement ⟨(Curved.Corners.referenceRight corner).re, (Curved.Corners.referenceRight corner).im⟩
            ⟨(Curved.Corners.referenceLeft corner).re, (Curved.Corners.referenceLeft corner).im⟩)
        else ⟨(Curved.Corners.referenceLeft corner).re, (Curved.Corners.referenceLeft corner).im⟩,
      if corner.position.val = 2 then
          displacement ⟨(Curved.Corners.referenceLeft corner).re, (Curved.Corners.referenceLeft corner).im⟩
            ⟨(Curved.Corners.referenceRight corner).re, (Curved.Corners.referenceRight corner).im⟩
        else ⟨(Curved.Corners.referenceRight corner).re, (Curved.Corners.referenceRight corner).im⟩) := by
    have actual := Curved.Corners.actual_pair (Cells.quadrant corner.face) corner.position
    have reference := Curved.Corners.reference_pair corner
    rewrite [actual.1, actual.2, reference.1, reference.2]
    have finite : ∀ (quarter : Quadrant) (position : Fin 3),
        let first := Sector.base quarter *
          (if position.val = 0 then (⟨1, 0⟩ : Canonical)
            else if position.val = 1 then ⟨0, 2⟩ else ⟨0, -1⟩)
        let last := Sector.base quarter *
          (if position.val = 0 then (⟨0, 1⟩ : Canonical)
            else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, 0⟩)
        let referenceFirst := Sector.base quarter *
          (if position.val = 0 then (⟨1, 0⟩ : Canonical)
            else if position.val = 1 then ⟨-1, 1⟩ else ⟨0, -1⟩)
        let referenceLast := Sector.base quarter *
          (if position.val = 0 then (⟨0, 1⟩ : Canonical)
            else if position.val = 1 then ⟨-1, 0⟩ else ⟨1, -1⟩)
        ((⟨first.re, first.im⟩ : Point Rational), (⟨last.re, last.im⟩ : Point Rational)) =
          (if position.val = 1 then scale 2
            (displacement ⟨referenceLast.re, referenceLast.im⟩ ⟨referenceFirst.re, referenceFirst.im⟩)
          else ⟨referenceFirst.re, referenceFirst.im⟩,
          if position.val = 2 then
            displacement ⟨referenceFirst.re, referenceFirst.im⟩ ⟨referenceLast.re, referenceLast.im⟩
          else ⟨referenceLast.re, referenceLast.im⟩) := by decide
    exact finite (Cells.quadrant corner.face) corner.position
  have action := congrArg (fun pair : Point Rational × Point Rational =>
    (transform (frames.get corner.face).map.matrix pair.1,
      transform (frames.get corner.face).map.matrix pair.2)) original
  have select (condition : Prop) [Decidable condition] (first last : Point Rational) :
      transform (frames.get corner.face).map.matrix (if condition then first else last) =
        if condition then transform (frames.get corner.face).map.matrix first
          else transform (frames.get corner.face).map.matrix last := by
    by_cases selected : condition
    · rewrite [ite_eq_left selected, ite_eq_left selected]
      rfl
    · rewrite [ite_eq_right selected, ite_eq_right selected]
      rfl
  rewrite [select, select] at action
  have first := congrArg Prod.fst (native_reference corner)
  have last := congrArg Prod.snd (native_reference corner)
  change (nativeRays corner).1 = transform (frames.get corner.face).map.matrix
    (⟨(Curved.Corners.referenceLeft corner).re, (Curved.Corners.referenceLeft corner).im⟩ : Point Rational) at first
  change (nativeRays corner).2 = transform (frames.get corner.face).map.matrix
    (⟨(Curved.Corners.referenceRight corner).re, (Curved.Corners.referenceRight corner).im⟩ : Point Rational) at last
  simp only [-eq_self, -iff_self, transform_scale, ← transform_displacement, ← first, ← last] at action
  apply action.trans
  rewrite [native_values]
  generalize bitOriginal : (entry corner.face).2 = reversed
  generalize positionOriginal : corner.position = position
  clear bitOriginal positionOriginal corner original action first last select
  revert reversed position
  decide

/-- The actual corner images retain both independently derived positive native tangent clearings.

The adjacent retained endpoint matrices determine the physical vectors.
Their exact six-row readbacks and the original formal tangent cache fix
the two positive factors separately; no relation between scans or turns
is assumed by this endpoint calculation.
-/
private theorem physical_scales (corner : Corner Octahedron.owner) :
    physical corner =
      (scale (initialWeight corner) (transform (frames.get corner.face).map.matrix
        (⟨((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational)),
      scale (terminalWeight corner) (transform (frames.get corner.face).map.matrix
        (⟨((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational))) := by
  let matrix := (frames.get corner.face).map.matrix
  have actual := congrArg (fun pair : Point Rational × Point Rational =>
    (scale (initialWeight corner) pair.1, scale (terminalWeight corner) pair.2)) (frame_actual_values corner)
  change (scale (initialWeight corner) (transform matrix
      (⟨((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).re,
        ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational)),
    scale (terminalWeight corner) (transform matrix
      (⟨((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).re,
        ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational))) = _ at actual
  rewrite [native_side] at actual
  apply (physical_value corner).trans
  refine Eq.trans ?_ actual.symm
  cases corner with
  | mk face position =>
    have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
      (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
    rcases positions with rfl | rfl | rfl
    all_goals
      dsimp only [initialWeight, terminalWeight]
      repeat first
      | rewrite [ite_eq_left (show ((0 : Fin 3).val = 0) from by decide)]
      | rewrite [ite_eq_right (show ¬((0 : Fin 3).val = 1) from by decide)]
      | rewrite [ite_eq_right (show ¬((0 : Fin 3).val = 2) from by decide)]
      | rewrite [ite_eq_right (show ¬((1 : Fin 3).val = 0) from by decide)]
      | rewrite [ite_eq_left (show ((1 : Fin 3).val = 1) from by decide)]
      | rewrite [ite_eq_right (show ¬((1 : Fin 3).val = 2) from by decide)]
      | rewrite [ite_eq_right (show ¬((2 : Fin 3).val = 0) from by decide)]
      | rewrite [ite_eq_right (show ¬((2 : Fin 3).val = 1) from by decide)]
      | rewrite [ite_eq_left (show ((2 : Fin 3).val = 2) from by decide)]
      by_cases primary : face.val < 4
      · repeat rewrite [ite_eq_left primary]
        repeat rewrite [ite_eq_right (show ¬(false = true) from by decide)]
        apply Prod.ext <;> apply Point.ext <;> dsimp only [scale] <;> ring1
      · repeat rewrite [ite_eq_right primary]
        repeat rewrite [ite_eq_left (show true = true from rfl)]
        apply Prod.ext <;> apply Point.ext <;> dsimp only [scale] <;> ring1

/-- Both true physical endpoint actions retain the actual quadratic frame multiplier and positive scales. -/
public theorem physical_pair_scales (corner : Corner Octahedron.owner) :
    (⟨(physical corner).1.x, (physical corner).1.y⟩ : Pair Rational 1) =
      Pair.scale (initialWeight corner) (framePair corner.face *
        ⟨((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).im⟩) ∧
    (⟨(physical corner).2.x, (physical corner).2.y⟩ : Pair Rational 1) =
      Pair.scale (terminalWeight corner) (framePair corner.face *
        ⟨((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).re,
          ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).im⟩) := by
  have original := physical_scales corner
  constructor
  · have actual := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (congrArg Prod.fst original)
    change (⟨(physical corner).1.x, (physical corner).1.y⟩ : Pair Rational 1) =
      Pair.scale (initialWeight corner)
        (let vector := transform (frames.get corner.face).map.matrix
          (⟨((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).re,
            ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational)
         (⟨vector.x, vector.y⟩ : Pair Rational 1)) at actual
    exact actual.trans (congrArg (Pair.scale (initialWeight corner)) (frame_pair corner.face _))
  · have actual := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
      (congrArg Prod.snd original)
    change (⟨(physical corner).2.x, (physical corner).2.y⟩ : Pair Rational 1) =
      Pair.scale (terminalWeight corner)
        (let vector := transform (frames.get corner.face).map.matrix
          (⟨((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).re,
            ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position).im⟩ : Point Rational)
         (⟨vector.x, vector.y⟩ : Pair Rational 1)) at actual
    exact actual.trans (congrArg (Pair.scale (terminalWeight corner)) (frame_pair corner.face _))

/-- The true positive endpoint clearings and original frame orientation make every physical affine pair noncollinear. -/
private theorem physical_orientation (corner : Corner Octahedron.owner) :
    0 < (physical corner).1.x * (physical corner).2.y - (physical corner).1.y * (physical corner).2.x := by
  have original := physical_pair_scales corner
  have firstReal := congrArg Pair.re original.1
  have firstImaginary := congrArg Pair.im original.1
  have lastReal := congrArg Pair.re original.2
  have lastImaginary := congrArg Pair.im original.2
  let first := (Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position
  let last := (Curved.Corners.rights (Cells.quadrant corner.face)) corner.position
  let factor := framePair corner.face
  have determinant : (physical corner).1.x * (physical corner).2.y -
      (physical corner).1.y * (physical corner).2.x =
      ((initialWeight corner * terminalWeight corner) * factor.norm) *
        (first.re * last.im - first.im * last.re) := by
    change (physical corner).1.x = initialWeight corner *
      (factor.re * first.re - 1 * factor.im * first.im) at firstReal
    change (physical corner).1.y = initialWeight corner *
      (factor.re * first.im + factor.im * first.re) at firstImaginary
    change (physical corner).2.x = terminalWeight corner *
      (factor.re * last.re - 1 * factor.im * last.im) at lastReal
    change (physical corner).2.y = terminalWeight corner *
      (factor.re * last.im + factor.im * last.re) at lastImaginary
    rewrite [firstReal, firstImaginary, lastReal, lastImaginary]
    dsimp only [Pair.norm]
    ring1
  have scales := Fraction.Order.Arithmetic.mul_pos_direct
    (initialWeight_positive corner) (terminalWeight_positive corner)
  have factorPositive := Pair.norm_pos common.positive (framePair corner.face) (frame_nonzero corner.face)
  exact (Fraction.Order.Arithmetic.mul_pos_direct
    (Fraction.Order.Arithmetic.mul_pos_direct scales factorPositive)
    (Curved.Corners.Scans.determinant (Cells.quadrant corner.face) corner.position)).trans_eq determinant.symm

/-- Retain the genuinely missing six common-frame reference endpoint pairs from their original face rays. -/
private def rawRays :=
  (vectorOfFn (fun position : Fin 3 => nativeRays ⟨sourceFace 0, position⟩),
    vectorOfFn (fun position : Fin 3 => nativeRays ⟨imageFace 0, position⟩))

/-- Select one retained same-frame endpoint pair through the actual original source or opposite-target index. -/
public def rawRay (reversed : Bool) (position : Fin 3) : Point Rational × Point Rational :=
  match reversed with
  | false => rawRays.1 position
  | true => rawRays.2 position

/-- Every selected reference pair retains the actual original triangle's strict orientation. -/
private theorem raw_orientation (reversed : Bool) (position : Fin 3) :
    0 < (rawRay reversed position).1.x * (rawRay reversed position).2.y -
      (rawRay reversed position).1.y * (rawRay reversed position).2.x := by
  cases reversed with
  | false =>
      dsimp only [rawRay, rawRays]
      rewrite [vectorOfFn_apply]
      exact (native_orientation ⟨sourceFace 0, position⟩).trans_eq (by
        dsimp only [Point.Determinant.positionDeterminant]
        ring1)
  | true =>
      dsimp only [rawRay, rawRays]
      rewrite [vectorOfFn_apply]
      exact (native_orientation ⟨imageFace 0, position⟩).trans_eq (by
        dsimp only [Point.Determinant.positionDeterminant]
        ring1)

/-- Cache the six missing original affine coordinate paths once from those same retained reference rays. -/
public def rawEdges :=
  (vectorOfFn (fun position : Fin 3 => Gaussian.Path.Segment.segment coordinatePolynomial
      ⟨(rawRay false position).1.x, (rawRay false position).1.y⟩
      ⟨(rawRay false position).2.x, (rawRay false position).2.y⟩),
    vectorOfFn (fun position : Fin 3 => Gaussian.Path.Segment.segment coordinatePolynomial
      ⟨(rawRay true position).1.x, (rawRay true position).1.y⟩
      ⟨(rawRay true position).2.x, (rawRay true position).2.y⟩))

/-- Read the same saved affine path in the original signed common-frame branch. -/
@[expose] public def rawEdge (reversed : Bool) (position : Fin 3) : PolynomialEdge :=
  match reversed with
  | false => rawEdges.1 position
  | true => rawEdges.2 position

/-- The saved coefficient paths have their exact original endpoint factory equations. -/
private theorem raw_edge_original (reversed : Bool) (position : Fin 3) :
    rawEdge reversed position = Gaussian.Path.Segment.segment coordinatePolynomial
      ⟨(rawRay reversed position).1.x, (rawRay reversed position).1.y⟩
      ⟨(rawRay reversed position).2.x, (rawRay reversed position).2.y⟩ := by
  cases reversed
  all_goals
    dsimp only [rawEdge, rawEdges]
    exact vectorOfFn_apply _ _

/-- Retain six independent affine comparison controllers, adopting the same saved coefficient paths. -/
public def rawComparisons :
    DependentVector (fun position : Fin 3 => Comparison (rawEdge false position) 1) ×
      DependentVector (fun position : Fin 3 => Comparison (rawEdge true position) 1) :=
  ⟨.ofFn (fun position => Comparison.ofSegmentEdge (by decide) (rawEdge false position)
      ⟨(rawRay false position).1.x, (rawRay false position).1.y⟩
      ⟨(rawRay false position).2.x, (rawRay false position).2.y⟩
      (raw_edge_original false position) (raw_orientation false position).ne'),
    .ofFn (fun position => Comparison.ofSegmentEdge (by decide) (rawEdge true position)
      ⟨(rawRay true position).1.x, (rawRay true position).1.y⟩
      ⟨(rawRay true position).2.x, (rawRay true position).2.y⟩
      (raw_edge_original true position) (raw_orientation true position).ne')⟩

/-- Select the same completed raw comparison without rebuilding its clearance or scan. -/
@[expose] public def rawComparison (reversed : Bool) (position : Fin 3) : Comparison (rawEdge reversed position) 1 :=
  match reversed with
  | false => rawComparisons.1.get position
  | true => rawComparisons.2.get position

/-- The actual original frame bit identifies each of the six shared reference pairs exactly. -/
private theorem raw_values (reversed : Bool) (position : Fin 3) :
    rawRay reversed position =
      if reversed then
        if position.val = 0 then ((⟨1, 1⟩ : Point Rational), (⟨-1, 1⟩ : Point Rational))
        else if position.val = 1 then (⟨-2, 0⟩, ⟨-1, -1⟩) else (⟨1, -1⟩, ⟨2, 0⟩)
      else if position.val = 0 then (⟨-1, -1⟩, ⟨1, -1⟩)
        else if position.val = 1 then (⟨2, 0⟩, ⟨1, 1⟩) else (⟨-1, 1⟩, ⟨-2, 0⟩) := by
  cases reversed with
  | false =>
      dsimp only [rawRay, rawRays]
      rewrite [vectorOfFn_apply, native_values, congrArg Prod.snd (source_entry 0)]
      rfl
  | true =>
      dsimp only [rawRay, rawRays]
      rewrite [vectorOfFn_apply, native_values, congrArg Prod.snd (image_entry 0)]
      rfl

/-- Every original corner occurrence selects its actual retained common-frame reference pair. -/
public theorem raw_ray_original (corner : Corner Octahedron.owner) :
    rawRay (entry corner.face).2 corner.position = nativeRays corner := by
  rewrite [raw_values, native_values]
  rfl

/-- The shared affine reference endpoints retain their actual nonzero conjugate product. -/
private theorem raw_product_value (reversed : Bool) (position : Fin 3) :
    (⟨(rawRay reversed position).1.x, (rawRay reversed position).1.y⟩ : Pair Rational 1).conjugate *
      ⟨(rawRay reversed position).2.x, (rawRay reversed position).2.y⟩ =
        ⟨if position.val = 0 then 0 else 2, 2⟩ := by
  cases reversed
  all_goals
    rewrite [raw_values]
    revert position
    decide

/-- The same two retained affine endpoints have a genuine nonzero relative coefficient. -/
private theorem raw_product_nonzero (reversed : Bool) (position : Fin 3) :
    (⟨(rawRay reversed position).1.x, (rawRay reversed position).1.y⟩ : Pair Rational 1).conjugate *
      ⟨(rawRay reversed position).2.x, (rawRay reversed position).2.y⟩ ≠ 0 := by
  rewrite [raw_product_value]
  exact (by decide : ∀ position : Fin 3,
    (⟨if position.val = 0 then 0 else 2, 2⟩ : Pair Rational 1) ≠ 0) position

/-- The six actual raw products normalize to the original native corner directions. -/
private theorem raw_product_direction (reversed : Bool) (position : Fin 3) :
    Direction.ofPair
      ((⟨(rawRay reversed position).1.x, (rawRay reversed position).1.y⟩ : Pair Rational 1).conjugate *
        ⟨(rawRay reversed position).2.x, (rawRay reversed position).2.y⟩)
      (raw_product_nonzero reversed position) = Links.Integers.cornerPhase position := by
  apply Direction.ext
  change Direction.normalizedPair _ = _
  rewrite [raw_product_value]
  exact (by decide : ∀ position : Fin 3,
    Direction.normalizedPair (⟨if position.val = 0 then 0 else 2, 2⟩ : Pair Rational 1) =
      (Links.Integers.cornerPhase position).value) position

/-- Actual affine-sector geometry gives every shared raw scan its original native corner lift.

The saved same-coefficient comparison is transported only along its exact
edge-constructor equation. Its original endpoint normalization and cover
supply the relative direction and strict sector, independently of the
original native corner cache used as the resulting readback.
-/
private theorem raw_turn (corner : Corner Octahedron.owner) :
    (rawComparison (entry corner.face).2 corner.position).traversal.turn = common.corner corner := by
  let reversed := (entry corner.face).2
  let position := corner.position
  let retained := (rawComparison reversed position).cast (raw_edge_original reversed position)
  have sector := Comparison.turn_of_segment
    (⟨(rawRay reversed position).1.x, (rawRay reversed position).1.y⟩ : Canonical)
    (⟨(rawRay reversed position).2.x, (rawRay reversed position).2.y⟩ : Canonical)
    retained (raw_orientation reversed position)
  have direction := Comparison.relative_direction_of_segment
    (⟨(rawRay reversed position).1.x, (rawRay reversed position).1.y⟩ : Canonical)
    (⟨(rawRay reversed position).2.x, (rawRay reversed position).2.y⟩ : Canonical)
    retained (raw_product_nonzero reversed position)
  have actual := direction.trans (raw_product_direction reversed position)
  have turn := sector.trans (congrArg (Lifted.positiveTurn common.positive) actual)
  exact (Comparison.cast_turn (raw_edge_original reversed position)
    (rawComparison reversed position)).symm.trans (turn.trans (Links.Integers.corner_turn corner).symm)

/-- Every raw affine comparison keeps its actual cut count and factor-four endpoint normalization. -/
private theorem raw_readings (corner : Corner Octahedron.owner) :
    let actual := rawComparison (entry corner.face).2 corner.position
    actual.traversal.turn = common.corner corner ∧
      actual.traversal.crossings =
        Direction.branchCarry actual.traversal.initial.direction actual.traversal.terminal.direction ∧
      (rawEdge (entry corner.face).2 corner.position).doubledWinding =
        Winding.quarterPhase (rawEdge (entry corner.face).2 corner.position)
            (rawEdge (entry corner.face).2 corner.position).stop -
          Winding.quarterPhase (rawEdge (entry corner.face).2 corner.position)
            (rawEdge (entry corner.face).2 corner.position).start +
          4 * Direction.branchCarry actual.traversal.initial.direction actual.traversal.terminal.direction := by
  dsimp only
  have counted := (rawComparison (entry corner.face).2 corner.position).crossings_eq_winding_add_cut
  rewrite [raw_turn, Links.Integers.corner_turn] at counted
  change _ = 0 + _ at counted
  rewrite [Purelib.Data.Int.Arithmetic.zero_add] at counted
  have raw := (rawComparison (entry corner.face).2 corner.position).raw_eq
  rewrite [counted] at raw
  exact ⟨raw_turn corner, counted, raw⟩

/-- Cache only the two missing primary and eight independently cleared opposite physical endpoint pairs. -/
public def physicalRays :=
  (vectorOfFn (fun index : Fin 2 => physical ⟨sourceFace 0, index.succ⟩),
    vectorOfFn (fun quarter : Quadrant =>
      vectorOfFn (fun index : Fin 2 => physical ⟨imageFace quarter, index.succ⟩)))

/-- Read the same stored physical endpoint row in its original signed face branch. -/
@[expose] public def physicalRay (reversed : Bool) (quarter : Quadrant) (index : Fin 2) :
    Point Rational × Point Rational :=
  match reversed with
  | false => physicalRays.1 index
  | true => (physicalRays.2 quarter) index

/-- The primary cache contains the actual same retained representative occurrence's endpoint actions. -/
private theorem physical_source_original (quarter : Quadrant) (index : Fin 2) :
    physicalRay false quarter index = physical ⟨sourceFace 0, index.succ⟩ := by
  dsimp only [physicalRay, physicalRays]
  exact vectorOfFn_apply _ _

/-- Each opposite row keeps its own original quadrant and independent endpoint clearing actions. -/
private theorem physical_image_original (quarter : Quadrant) (index : Fin 2) :
    physicalRay true quarter index = physical ⟨imageFace quarter, index.succ⟩ := by
  dsimp only [physicalRay, physicalRays]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Both retained physical row families have strict original signed determinant before scanning. -/
private theorem physical_ray_orientation (reversed : Bool) (quarter : Quadrant) (index : Fin 2) :
    0 < (physicalRay reversed quarter index).1.x * (physicalRay reversed quarter index).2.y -
      (physicalRay reversed quarter index).1.y * (physicalRay reversed quarter index).2.x := by
  cases reversed with
  | false =>
      rewrite [physical_source_original]
      exact physical_orientation ⟨sourceFace 0, index.succ⟩
  | true =>
      rewrite [physical_image_original]
      exact physical_orientation ⟨imageFace quarter, index.succ⟩

/-- Build the genuinely missing affine coefficient paths once from those same actual endpoint action caches. -/
public def physicalEdges :=
  (vectorOfFn (fun index : Fin 2 => Gaussian.Path.Segment.segment coordinatePolynomial
      ⟨(physicalRay false 0 index).1.x, (physicalRay false 0 index).1.y⟩
      ⟨(physicalRay false 0 index).2.x, (physicalRay false 0 index).2.y⟩),
    vectorOfFn (fun quarter : Quadrant => vectorOfFn (fun index : Fin 2 =>
      Gaussian.Path.Segment.segment coordinatePolynomial
        ⟨(physicalRay true quarter index).1.x, (physicalRay true quarter index).1.y⟩
        ⟨(physicalRay true quarter index).2.x, (physicalRay true quarter index).2.y⟩)))

/-- Read an original saved physical affine coefficient path, retaining its signed occurrence row. -/
@[expose] public def innerPhysicalEdge (reversed : Bool) (quarter : Quadrant) (index : Fin 2) : PolynomialEdge :=
  match reversed with
  | false => physicalEdges.1 index
  | true => (physicalEdges.2 quarter) index

/-- Every stored physical edge has its genuine original segment-factory equation. -/
private theorem physical_edge_original (reversed : Bool) (quarter : Quadrant) (index : Fin 2) :
    innerPhysicalEdge reversed quarter index = Gaussian.Path.Segment.segment coordinatePolynomial
      ⟨(physicalRay reversed quarter index).1.x, (physicalRay reversed quarter index).1.y⟩
      ⟨(physicalRay reversed quarter index).2.x, (physicalRay reversed quarter index).2.y⟩ := by
  cases reversed with
  | false =>
      dsimp only [innerPhysicalEdge, physicalEdges]
      exact vectorOfFn_apply _ _
  | true =>
      dsimp only [innerPhysicalEdge, physicalEdges]
      rewrite [vectorOfFn_apply, vectorOfFn_apply]
      rfl

/-- Scan the ten genuinely missing physical affine rows once, adopting the same saved coefficient operands. -/
public def physicalComparisons :
    DependentVector (fun index : Fin 2 => Comparison (innerPhysicalEdge false 0 index) 1) ×
      DependentVector (fun quarter : Quadrant =>
        DependentVector (fun index : Fin 2 => Comparison (innerPhysicalEdge true quarter index) 1)) :=
  ⟨.ofFn (fun index => Comparison.ofSegmentEdge (by decide) (innerPhysicalEdge false 0 index)
      ⟨(physicalRay false 0 index).1.x, (physicalRay false 0 index).1.y⟩
      ⟨(physicalRay false 0 index).2.x, (physicalRay false 0 index).2.y⟩
      (physical_edge_original false 0 index) (physical_ray_orientation false 0 index).ne'),
    .ofFn (fun quarter => .ofFn (fun index => Comparison.ofSegmentEdge (by decide)
      (innerPhysicalEdge true quarter index)
      ⟨(physicalRay true quarter index).1.x, (physicalRay true quarter index).1.y⟩
      ⟨(physicalRay true quarter index).2.x, (physicalRay true quarter index).2.y⟩
      (physical_edge_original true quarter index) (physical_ray_orientation true quarter index).ne'))⟩

/-- Adopt the same completed physical comparison without rebuilding its path, clearance or scan. -/
@[expose] public def innerPhysicalComparison (reversed : Bool) (quarter : Quadrant) (index : Fin 2) :
    Comparison (innerPhysicalEdge reversed quarter index) 1 :=
  match reversed with
  | false => physicalComparisons.1.get index
  | true => (physicalComparisons.2.get quarter).get index

/-- The two noninitial corner positions select their same original two-row order. -/
@[expose] public def innerIndex (position : Fin 3) : Fin 2 := if position.val = 1 then 0 else 1

/-- The retained nonzero position is recovered by the original successor occurrence. -/
private theorem inner_index (position : Fin 3) (nonzero : position.val ≠ 0) :
    (innerIndex position).succ = position := by
  have positions : position = 0 ∨ position = 1 ∨ position = 2 :=
    (by decide : ∀ position : Fin 3, position = 0 ∨ position = 1 ∨ position = 2) position
  rcases positions with original | original | original
  · exact False.elim (nonzero (congrArg Fin.val original))
  · rewrite [original]
    decide
  · rewrite [original]
    decide

/-- The actual representative source face lies in its original primary hemisphere. -/
public theorem representative_primary : (sourceFace 0).val < 4 := by
  have original : sourceFace 0 = Cells.primaryFace 0 := congrArg Corner.face (source_corner 0)
  rewrite [original]
  decide

/-- Actual primary physical rows are shared only after their full endpoint actions are proved equal. -/
private theorem primary_physical (corner : Corner Octahedron.owner) (primary : corner.face.val < 4) :
    physical corner = physical ⟨sourceFace 0, corner.position⟩ := by
  rewrite [physical_value, physical_value, ite_eq_left primary, ite_eq_left representative_primary]
  rfl

/-- The true opposite occurrence retains its original reflected quadrant and source face identity. -/
private theorem image_face (corner : Corner Octahedron.owner) (opposite : ¬corner.face.val < 4) :
    imageFace (Quadrant.reflected (Cells.quadrant corner.face)) = corner.face := by
  change (Purelib.Geometry.Surfaces.Triangulation.Turning.Seam.targetCorner
    (surface := Octahedron.surface) (equatorialCell (Quadrant.reflected (Cells.quadrant corner.face))) false).face = _
  rewrite [target_corner, Quadrant.reflected_reflected]
  exact opposite_face corner.face opposite

/-- Every actual noninitial occurrence adopts its exact shared or independently cleared physical row. -/
public theorem physical_ray_selected (corner : Corner Octahedron.owner) (nonzero : corner.position.val ≠ 0) :
    physicalRay (entry corner.face).2 (Quadrant.reflected (Cells.quadrant corner.face))
      (innerIndex corner.position) = physical corner := by
  rewrite [native_side]
  by_cases primary : corner.face.val < 4
  · rewrite [ite_eq_left primary, physical_source_original, inner_index corner.position nonzero]
    exact (primary_physical corner primary).symm
  · rewrite [ite_eq_right primary, physical_image_original, image_face corner primary,
      inner_index corner.position nonzero]
    rfl

/-- A pole's physical endpoints are its exact original raw endpoints, so its completed raw scan is reused. -/
public theorem physical_zero (corner : Corner Octahedron.owner) (zero : corner.position.val = 0) :
    physical corner = nativeRays corner := by
  rewrite [physical_value, native_values, native_side]
  by_cases primary : corner.face.val < 4
  · repeat rewrite [ite_eq_left primary]
    repeat rewrite [ite_eq_right (show ¬(false = true) from by decide)]
    repeat rewrite [ite_eq_left zero]
    rfl
  · repeat rewrite [ite_eq_right primary]
    repeat rewrite [ite_eq_left (show true = true from rfl)]
    repeat rewrite [ite_eq_left zero]
    rfl

/-- Every original corner occurrence reads its exact physical affine path, sharing its raw pole path. -/
@[expose] public def physicalEdge (corner : Corner Octahedron.owner) : PolynomialEdge :=
  if corner.position.val = 0 then rawEdge (entry corner.face).2 corner.position
  else innerPhysicalEdge (entry corner.face).2 (Quadrant.reflected (Cells.quadrant corner.face))
    (innerIndex corner.position)

/-- The same supplied completed raw or physical row is the occurrence's complete physical comparison. -/
@[expose] public def physicalComparison (corner : Corner Octahedron.owner) : Comparison (physicalEdge corner) 1 := by
  dsimp only [physicalEdge]
  split
  · exact rawComparison (entry corner.face).2 corner.position
  · exact innerPhysicalComparison (entry corner.face).2 (Quadrant.reflected (Cells.quadrant corner.face))
      (innerIndex corner.position)

/-- Every physical path retains the exact original affine constructor at its actual two endpoint actions. -/
private theorem physical_original_edge (corner : Corner Octahedron.owner) :
    physicalEdge corner = Gaussian.Path.Segment.segment coordinatePolynomial
      ⟨(physical corner).1.x, (physical corner).1.y⟩ ⟨(physical corner).2.x, (physical corner).2.y⟩ := by
  dsimp only [physicalEdge]
  split
  · rename_i zero
    rewrite [raw_edge_original, raw_ray_original, ← physical_zero corner zero]
    rfl
  · rename_i nonzero
    rewrite [physical_edge_original, physical_ray_selected corner nonzero]
    rfl

/-- The original physical corner path retains its genuine zero-to-one interval. -/
public theorem physical_unit (corner : Corner Octahedron.owner) :
    (physicalEdge corner).start = 0 ∧ (physicalEdge corner).stop = 1 :=
  ⟨(congrArg PolynomialEdge.start (physical_original_edge corner)).trans
      (Gaussian.Path.Segment.coordinate_parameters _ _).1,
    (congrArg PolynomialEdge.stop (physical_original_edge corner)).trans
      (Gaussian.Path.Segment.coordinate_parameters _ _).2⟩

/-- The actual whole physical corner path is the affine interpolation of the retained endpoint matrix actions. -/
public theorem physical_value_edge (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (physicalEdge corner) 1 time =
      (⟨(physical corner).1.x + time * ((physical corner).2.x - (physical corner).1.x),
        (physical corner).1.y + time * ((physical corner).2.y - (physical corner).1.y)⟩ : Pair Rational 1) := by
  rewrite [physical_original_edge]
  exact Comparison.segment_value _ _ time

/-- Every raw reference path retains its original unit interval and actual native endpoint rays. -/
private theorem raw_unit (corner : Corner Octahedron.owner) :
    (rawEdge (entry corner.face).2 corner.position).start = 0 ∧
      (rawEdge (entry corner.face).2 corner.position).stop = 1 :=
  ⟨(congrArg PolynomialEdge.start (raw_edge_original (entry corner.face).2 corner.position)).trans
      (Gaussian.Path.Segment.coordinate_parameters _ _).1,
    (congrArg PolynomialEdge.stop (raw_edge_original (entry corner.face).2 corner.position)).trans
      (Gaussian.Path.Segment.coordinate_parameters _ _).2⟩

/-- The same saved raw coefficient path interpolates the actual two adjacent reference rays at every parameter. -/
private theorem raw_value_edge (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (rawEdge (entry corner.face).2 corner.position) 1 time =
      (⟨(nativeRays corner).1.x + time * ((nativeRays corner).2.x - (nativeRays corner).1.x),
        (nativeRays corner).1.y + time * ((nativeRays corner).2.y - (nativeRays corner).1.y)⟩ : Pair Rational 1) := by
  rewrite [raw_edge_original, raw_ray_original]
  exact Comparison.segment_value _ _ time

/-- Actual affine sectors identify the physical occurrence's full lift with its original native scan.

The same retained frame acts on both original endpoint rays. Their two
independent positive clearings preserve the entire affine sector; both
original scan owners retain their own absolute cuts, counts and raw
factor-four endpoint phases.
-/
private theorem physical_readings (corner : Corner Octahedron.owner) :
    let native := Curved.Corners.Scans.Native.comparison corner
    let actual := physicalComparison corner
    actual.traversal.turn = native.traversal.turn ∧
      actual.traversal.crossings - native.traversal.crossings =
        Direction.branchCarry actual.traversal.initial.direction actual.traversal.terminal.direction -
          Direction.branchCarry native.traversal.initial.direction native.traversal.terminal.direction ∧
      (physicalEdge corner).doubledWinding =
        (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position).edge.doubledWinding +
        (Winding.quarterPhase (physicalEdge corner) (physicalEdge corner).stop -
          Winding.quarterPhase (physicalEdge corner) (physicalEdge corner).start) -
        (Winding.quarterPhase (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position).edge
            (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position).edge.stop -
          Winding.quarterPhase (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position).edge
            (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position).edge.start) +
        4 * (Direction.branchCarry actual.traversal.initial.direction actual.traversal.terminal.direction -
          Direction.branchCarry native.traversal.initial.direction native.traversal.terminal.direction) := by
  dsimp only
  exact Comparison.readings_eq_of_affine_endpoint_similarity
    (Curved.Corners.Scans.Native.comparison corner) (physicalComparison corner)
    ((Curved.Corners.lefts (Cells.quadrant corner.face)) corner.position)
    ((Curved.Corners.rights (Cells.quadrant corner.face)) corner.position)
    ⟨(physical corner).1.x, (physical corner).1.y⟩
    ⟨(physical corner).2.x, (physical corner).2.y⟩
    (Line.segment_edge_real _ _ (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position))
    (Line.segment_edge_imaginary _ _ (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position))
    (fun time => by
      rewrite [physical_original_edge]
      exact Gaussian.Path.Segment.coordinate_real _ _ time)
    (fun time => by
      rewrite [physical_original_edge]
      exact Gaussian.Path.Segment.coordinate_imaginary _ _ time)
    (Line.segment_edge_start _ _ (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position))
    (Line.segment_edge_stop _ _ (Curved.Corners.Scans.view (Cells.quadrant corner.face) corner.position))
    (physical_unit corner).1 (physical_unit corner).2
    (framePair corner.face) (frame_nonzero corner.face)
    (initialWeight corner) (terminalWeight corner)
    (initialWeight_positive corner) (terminalWeight_positive corner)
    (physical_pair_scales corner).1 (physical_pair_scales corner).2
    (Curved.Corners.Scans.determinant (Cells.quadrant corner.face) corner.position).ne'

/-- The same physical scan therefore retains the native corner and its original nonzero endpoint phase correction. -/
private theorem physical_turn (corner : Corner Octahedron.owner) :
    (physicalComparison corner).traversal.turn =
      Lifted.compose (Reference.common.corner corner)
        (Lifted.positiveTurn Reference.common.positive
          (Direction.ofPair
            ⟨(Curved.Corners.phaseFactor corner.position).re, (Curved.Corners.phaseFactor corner.position).im⟩
            (Curved.Corners.Scans.Native.correction_nonzero corner.position))) :=
  (physical_readings corner).1.trans (Curved.Corners.Scans.Native.turn corner)

open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Plane.Point
open Purelib.Examples.Geometry.Sphere.Reference.Curved.Corners.Scans

/-- The actual raw scan word reads the original independent reference corners in their complete face order. -/
public theorem raw_fold :
    Lifted.sum Reference.common.positive
      (fun corner => (rawComparison (entry corner.face).2 corner.position).traversal.turn)
      Reference.enumeration.faces =
    Lifted.sum Reference.common.positive Reference.common.corner Reference.enumeration.faces :=
  Lifted.sum_congr Reference.common.positive Reference.enumeration.faces _ _ (fun corner _ => raw_turn corner)

/-- The actual physical corner word preserves the complete full lifts of the original retained native scan word. -/
private theorem physical_native_fold :
    Lifted.sum Reference.common.positive (fun corner => (physicalComparison corner).traversal.turn)
      Reference.enumeration.faces =
    Lifted.sum Reference.common.positive (fun corner => (Native.comparison corner).traversal.turn)
      Reference.enumeration.faces :=
  Lifted.sum_congr Reference.common.positive Reference.enumeration.faces _ _
    (fun corner _ => (physical_readings corner).1)

/-- The actual physical and reference corner words retain the original native endpoint-phase residual.

Each complete full lift comes from its own retained affine comparison.
The original native phase word remains an explicit operand; this transport
does not identify it with the separately retained internal-edge phase word
or assert a geometric corner-filling cancellation.
-/
public theorem physical_raw_fold :
    Lifted.sum Reference.common.positive (fun corner => (physicalComparison corner).traversal.turn)
      Reference.enumeration.faces =
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner => (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
        Lifted.positiveTurn Reference.common.positive
          (Direction.ofPair
            ⟨(Curved.Corners.phaseFactor corner.position).re, (Curved.Corners.phaseFactor corner.position).im⟩
            (Native.correction_nonzero corner.position))) Reference.enumeration.faces) := by
  have actual := physical_native_fold.trans Native.face_fold
  rewrite [← raw_fold] at actual
  exact actual

/-- The same actual raw affine word inherits the original independent link and Euler normalization. -/
private theorem raw_euler :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
        (2 * (Octahedron.surface.interiorVertices.length : Int) +
          (Octahedron.surface.boundaryVertices.length : Int)))
      (Lifted.sum Reference.common.positive
        (fun corner => (rawComparison (entry corner.face).2 corner.position).traversal.turn)
        Reference.enumeration.faces).inverse =
    Lifted.multiple (Lifted.fullTurn Reference.common.positive) Octahedron.owner.eulerCharacteristic := by
  rewrite [raw_fold]
  exact (Reference.common.vertex_sum Reference.enumeration).symm.trans
    (Reference.common.gaussBonnet Reference.enumeration)

/-- The actual physical corner word inherits the independent native normalization with its original phase inverse. -/
private theorem physical_euler :
    Lifted.compose
      (Lifted.multiple (Lifted.halfTurn Reference.common.positive)
        (2 * (Octahedron.surface.interiorVertices.length : Int) +
          (Octahedron.surface.boundaryVertices.length : Int)))
      (Lifted.sum Reference.common.positive (fun corner => (physicalComparison corner).traversal.turn)
        Reference.enumeration.faces).inverse =
    Lifted.compose (Lifted.multiple (Lifted.fullTurn Reference.common.positive)
      Octahedron.owner.eulerCharacteristic)
      (Lifted.sum Reference.common.positive (fun corner : Corner Octahedron.owner =>
        Lifted.positiveTurn Reference.common.positive
          (Direction.ofPair
            ⟨(Curved.Corners.phaseFactor corner.position).re, (Curved.Corners.phaseFactor corner.position).im⟩
            (Native.correction_nonzero corner.position))) Reference.enumeration.faces).inverse := by
  rewrite [physical_native_fold]
  exact Native.euler

/-- Each original strip scan retains its own saved coordinate half-plane and original pivot.

The exact coefficient-indexed leaf and its complete supplied comparison
bank provide the original coordinate-product certificate. Nominal path
and controller identities transport that certificate without constructing
an axis, leaf or scan; in particular the previous terminal connector keeps
its actual inherited half-plane evidence.
-/
private theorem strip_products (slot : Slot Octahedron.owner) (boundary : Fin 4) :
    Comparison.CoordinateProducts (Occurrences.scan slot boundary)
      (Vector.Pivot.axis ((Occurrences.retainedLeaf slot).centers
        (Quadrilateral.surface.incidence.corner (.boundary boundary)).face)) := by
  have retained := Occurrences.retained_original slot
  have actual := Grid.leaf_coordinate_products (Occurrences.retainedLeaf slot) (.boundary boundary)
  have same := congrArg (fun paths : Paths Quadrilateral.disk => path paths (.boundary boundary)) retained.2.1
  have complete := Occurrences.scan_original _ _ retained.2.1 retained.2.2 boundary
  exact Occurrences.scan_property (Occurrences.scan slot boundary)
    (comparison (Occurrences.retainedLeaf slot).originalComparisons (.boundary boundary)) same.symm complete.symm
    (fun _ value => Comparison.CoordinateProducts value
      (Vector.Pivot.axis ((Occurrences.retainedLeaf slot).centers
        (Quadrilateral.surface.incidence.corner (.boundary boundary)).face))) actual

open Purelib.Data
open Purelib.Geometry.Projective.Homography
open Purelib.Geometry.Rational.Box
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Reference.Curved.Corners.Scans

/-- The actual inverse frame cancels a genuine separately supplied positive endpoint clearing. -/
private theorem inverse_endpoint (value image factor : Pair Rational 1) (weight scale : Rational)
    (factorNorm : factor.norm ≠ 0) (scaleNonzero : scale ≠ 0)
    (original : image = Pair.scale scale (factor * value)) :
    Pair.scale weight value = Pair.scale (weight / scale) (factor.inverse * image) := by
  have inverse := Pair.inverse_mul factor factorNorm
  rewrite [original, Pair.mul_scale, ← _root_.mul_assoc, inverse, _root_.one_mul, Pair.scale_scale,
    Fraction.Field.div_mul_cancel_of_ne weight scale scaleNonzero]
  rfl

/-- The actual retained same-face frame inverse is nonzero, independently of any corner scan. -/
private theorem inverse_nonzero (face : Fin 8) : (framePair face).inverse ≠ 0 := by
  have norm := (Pair.norm_pos Reference.common.positive (framePair face) (frame_nonzero face)).ne'
  have inverse := Pair.inverse_mul (framePair face) norm
  intro zero
  rewrite [zero] at inverse
  have real := congrArg Pair.re inverse
  change 0 * (framePair face).re - 1 * 0 * (framePair face).im = 1 at real
  exact (by decide : ¬(0 : Rational) = 1) ((show (0 : Rational) = _ by ring1).trans real)

/-- The same original normalized corner endpoints have their true inverse-frame physical weighting.

The independent old sample lengths and actual physical endpoint actions
remain separate factors. Both coordinates follow from the same saved
frame multiplier; no turn, source admission or coefficient is a premise.
-/
private theorem source_endpoints (corner : Corner Octahedron.owner) :
    let quarter := Cells.quadrant corner.face
    let side := corner.position
    let weights := (Radial.weights quarter) side
    (⟨weights.1 * ((Curved.Corners.lefts quarter) side).re,
        weights.1 * ((Curved.Corners.lefts quarter) side).im⟩ : Pair Rational 1) =
      Pair.scale (weights.1 / initialWeight corner) ((framePair corner.face).inverse *
        ⟨(physical corner).1.x, (physical corner).1.y⟩) ∧
    (⟨weights.2 * ((Curved.Corners.rights quarter) side).re,
        weights.2 * ((Curved.Corners.rights quarter) side).im⟩ : Pair Rational 1) =
      Pair.scale (weights.2 / terminalWeight corner) ((framePair corner.face).inverse *
        ⟨(physical corner).2.x, (physical corner).2.y⟩) := by
  dsimp only
  have norm := (Pair.norm_pos Reference.common.positive (framePair corner.face)
    (frame_nonzero corner.face)).ne'
  let quarter := Cells.quadrant corner.face
  let side := corner.position
  let weights := (Radial.weights quarter) side
  have first := inverse_endpoint
    (⟨((Curved.Corners.lefts quarter) side).re, ((Curved.Corners.lefts quarter) side).im⟩ : Pair Rational 1)
    ⟨(physical corner).1.x, (physical corner).1.y⟩ (framePair corner.face) weights.1
    (initialWeight corner) norm (initialWeight_positive corner).ne' (physical_pair_scales corner).1
  have last := inverse_endpoint
    (⟨((Curved.Corners.rights quarter) side).re, ((Curved.Corners.rights quarter) side).im⟩ : Pair Rational 1)
    ⟨(physical corner).2.x, (physical corner).2.y⟩ (framePair corner.face) weights.2
    (terminalWeight corner) norm (terminalWeight_positive corner).ne' (physical_pair_scales corner).2
  exact ⟨first, last⟩

/-- Genuine positive endpoint weights keep the inverse-frame corner map defined and inside the original side. -/
public theorem source_map (corner : Corner Octahedron.owner) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    Parameter.denominator matrix time ≠ 0 ∧
      0 ≤ Parameter.value matrix time ∧ Parameter.value matrix time ≤ 1 := by
  dsimp only
  have old := Radial.weights_positive (Cells.quadrant corner.face) corner.position
  have first := Fraction.Order.Field.div_pos_direct old.1 (initialWeight_positive corner)
  have last := Fraction.Order.Field.div_pos_direct old.2 (terminalWeight_positive corner)
  have floor := Parameter.endpointWeights_floor
    (((Radial.weights (Cells.quadrant corner.face)) corner.position).1 / initialWeight corner)
    (((Radial.weights (Cells.quadrant corner.face)) corner.position).2 / terminalWeight corner) time inside
  have range := Parameter.endpointWeights_inside _ _ time first last inside
  exact ⟨((Fraction.Order.Basic.lt_min first last).trans_le floor).ne', range⟩

/-- The genuine old-to-physical parameter fixes both endpoints and has strictly positive whole-interval derivative. -/
public theorem map_orientation (corner : Corner Octahedron.owner) :
    let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    Parameter.value matrix 0 = 0 ∧ Parameter.value matrix 1 = 1 ∧
      ∀ time : Rational, 0 ≤ time → time ≤ 1 → 0 < Parameter.derivative matrix time := by
  dsimp only
  have old := Radial.weights_positive (Cells.quadrant corner.face) corner.position
  have first := Fraction.Order.Field.div_pos_direct old.1 (initialWeight_positive corner)
  have last := Fraction.Order.Field.div_pos_direct old.2 (terminalWeight_positive corner)
  have ends := Parameter.endpointWeights_endpoints _ _ first last
  refine ⟨ends.1, ends.2, ?_⟩
  intro time lower upper
  exact Parameter.endpointWeights_derivative_positive _ _ time first last ⟨lower, upper⟩

/-- The actual retained physical affine scan excludes zero at every image of the genuine source map. -/
private theorem physical_nonzero (corner : Corner Octahedron.owner) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    (⟨(physical corner).1.x + time * ((physical corner).2.x - (physical corner).1.x),
      (physical corner).1.y + time * ((physical corner).2.y - (physical corner).1.y)⟩ : Pair Rational 1) ≠ 0 := by
  have contained : (physicalComparison corner).interval.Contains time := by
    change (physicalComparison corner).interval.lower ≤ time ∧ time ≤ (physicalComparison corner).interval.upper
    rewrite [(physicalComparison corner).start_eq, (physicalComparison corner).stop_eq,
      (physical_unit corner).1, (physical_unit corner).2]
    exact inside
  have original := Path.value_ne_zero (physicalComparison corner).traversal.cover 1 contained
  rewrite [physical_value_edge] at original
  exact original

/-- The saved normalized corner differential has the actual common-frame affine coefficient pullback.

The homography uses the old normalized endpoint weights divided by the
independent physical endpoint clearings. The true inverse frame cancels
its constant multiplier. The same original physical scan supplies whole
zero exclusion; no new curve, preparation, programme or head is built.
-/
private theorem source_coefficient (corner : Corner Octahedron.owner) (time : Rational)
    (inside : 0 ≤ time ∧ time ≤ 1) :
    let quarter := Cells.quadrant corner.face
    let side := corner.position
    let weights := (Radial.weights quarter) side
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    ((Radial.sourceRows.get quarter).get side).prepared.turningCoefficient 1 time =
      (Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
        ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 0 1).eval ⟨Parameter.value matrix time, 0⟩ *
          (⟨Parameter.derivative matrix time, 0⟩ : Canonical) := by
  dsimp only
  let quarter := Cells.quadrant corner.face
  let side := corner.position
  let weights := (Radial.weights quarter) side
  let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
    (weights.2 / terminalWeight corner)
  have map := source_map corner time inside
  have restricted : matrix = Parameter.restrict matrix 0 1 := by
    apply Purelib.LinearAlgebra.Coordinates2.Matrix.ext <;>
      dsimp only [Parameter.restrict, Purelib.LinearAlgebra.Coordinates2.Matrix.mul] <;> ring1
  have adopted := ((Radial.sourceRows.get quarter).get side).prepared.turningCoefficient_congr
    (Radial.weighted quarter side) (Radial.weighted_curve quarter side) rfl rfl 1 time
  have original := Line.weighted_product_expression_coefficient
    ⟨weights.1 * ((Curved.Corners.lefts quarter) side).re,
      weights.1 * ((Curved.Corners.lefts quarter) side).im⟩
    ⟨weights.2 * ((Curved.Corners.rights quarter) side).re,
      weights.2 * ((Curved.Corners.rights quarter) side).im⟩
    ⟨(physical corner).1.x, (physical corner).1.y⟩ ⟨(physical corner).2.x, (physical corner).2.y⟩
    (Radial.weighted quarter side) (weights.1 / initialWeight corner) (weights.2 / terminalWeight corner)
    (framePair corner.face).inverse (source_endpoints corner).1 (source_endpoints corner).2
    matrix matrix rfl restricted Reference.common.positive (inverse_nonzero corner.face) time map.1
    (physical_nonzero corner _ map.2)
  exact adopted.trans original

/-- The same saved canonical corner programme admits its physical affine expression under the actual rational map.

This is admission of a pulled coefficient by the original programme.
Its source, preparation, complete head and chronological index remain
unchanged; it does not identify differently parameterized heads or remove
the independent canonical-minus-filled source correction.
-/
public theorem source_admitted (corner : Corner Octahedron.owner) :
    let quarter := Cells.quadrant corner.face
    let side := corner.position
    let weights := (Radial.weights quarter) side
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    (Radial.canonicalProgram quarter side).Admits (fun time =>
      (Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
        ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 0 1).eval ⟨Parameter.value matrix time, 0⟩ *
          (⟨Parameter.derivative matrix time, 0⟩ : Canonical)) := by
  dsimp only
  exact (Radial.canonical_admitted (Cells.quadrant corner.face) corner.position).congr
    (fun time lower upper => source_coefficient corner time ⟨lower, upper⟩)

/-- Each original chronological corner cell has the same physical affine expression on its true restricted map.

The saved cell preparation and its whole preparation retain the same
curve and formal tangent owners. Their actual restriction law supplies
the signed width; no new derivative, path or observation is constructed.
-/
private theorem cell_coefficient (corner : Corner Octahedron.owner)
    (cell : Fin ((Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position).partition.count)
    (time : Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    let row := (Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position
    let span := Line.Radial.cellAt row.partition cell
    let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    let restricted := Parameter.restrict matrix span.lower span.upper
    (Line.Radial.CellPrograms.physical row.cells cell).turningCoefficient 1 time =
      (Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
        ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 0 1).eval ⟨Parameter.value restricted time, 0⟩ *
          (⟨Parameter.derivative restricted time, 0⟩ : Canonical) := by
  dsimp only
  let row := (Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position
  let span := Line.Radial.cellAt row.partition cell
  let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
  let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
    (weights.2 / terminalWeight corner)
  let argument := span.lower + (span.upper - span.lower) * time
  have bounds := row.partition.interval_bounds (Line.Radial.cellAt_mem row.partition cell)
  have between := coordinate_between
    (show (0 : Rational) ≤ span.lower ∧ span.lower ≤ 1 from ⟨bounds.1, span.ordered.le.trans bounds.2⟩)
    (show (0 : Rational) ≤ span.upper ∧ span.upper ≤ 1 from ⟨bounds.1.trans span.ordered.le, bounds.2⟩) inside
  have reordered : span.lower + time * (span.upper - span.lower) = argument := by
    dsimp only [argument]
    ring1
  have contained : 0 ≤ argument ∧ argument ≤ 1 := by
    rewrite [reordered] at between
    exact between
  have source := source_coefficient corner argument contained
  have actual := (Line.Radial.CellPrograms.physical row.cells cell).turningCoefficient_congr
    (row.prepared.restrict span.lower span.upper) rfl rfl rfl 1 time
  have restriction := row.prepared.turningCoefficient_restrict span.lower span.upper 1 time
  have unit (value : Rational) : (0 : Rational) + (1 - 0) * value = value := by ring1
  rewrite [unit span.lower, unit span.upper] at restriction
  let width : Canonical := ⟨span.upper - span.lower, 0⟩
  have changed := congrArg (fun value : Canonical => value * width) source
  have map := Parameter.restrict_value matrix span.lower span.upper time
  have derivative := Parameter.restrict_derivative matrix span.lower span.upper time
  have scalar : (⟨Parameter.derivative matrix argument, 0⟩ : Canonical) * width =
      (⟨Parameter.derivative (Parameter.restrict matrix span.lower span.upper) time, 0⟩ : Canonical) := by
    rewrite [derivative]
    apply Basic.ext <;> dsimp only [width, Basic.mul_re, Basic.mul_im] <;> ring1
  have result := (actual.trans restriction).trans changed
  rewrite [Basic.mul_assoc, scalar, ← map] at result
  exact result

/-- The actual old chronological cell programme admits the physical expression with its true restricted derivative.

Every cell keeps its exact original programme, preparation and completed
head. The admission follows from the coefficient identity and existing
paid source certificate; no programme or head factory is invoked.
-/
private theorem cell_admitted (corner : Corner Octahedron.owner)
    (cell : Fin ((Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position).partition.count) :
    let row := (Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position
    let span := Line.Radial.cellAt row.partition cell
    let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    let restricted := Parameter.restrict matrix span.lower span.upper
    (Line.Radial.CellPrograms.program row.cells cell).Admits (fun time =>
      (Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
        ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 0 1).eval ⟨Parameter.value restricted time, 0⟩ *
          (⟨Parameter.derivative restricted time, 0⟩ : Canonical)) := by
  dsimp only
  exact (Radial.admitted (Cells.quadrant corner.face) corner.position cell).congr
    (fun time lower upper => cell_coefficient corner cell time ⟨lower, upper⟩)

open Purelib.Geometry.Plane.Point.Vector
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix
open Purelib.Polynomial.Dense.Basic
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open EquatorialStrips
open RadialStrips

/-- Cache the six raw descending views once by retaining their same completed original raw comparisons. -/
private def rawReversals :
    DependentVector (fun position : Fin 3 => Reversal (rawEdge false position).reverse (1 : Rational)) ×
      DependentVector (fun position : Fin 3 => Reversal (rawEdge true position).reverse (1 : Rational)) :=
  ⟨.ofFn (fun position => Reversal.ofComparison (rawComparison false position)),
    .ofFn (fun position => Reversal.ofComparison (rawComparison true position))⟩

/-- Read the same retained descending view through its original signed row and corner position. -/
public def rawReversal (reversed : Bool) (position : Fin 3) :
    Reversal (rawEdge reversed position).reverse (1 : Rational) :=
  match reversed with
  | false => rawReversals.1.get position
  | true => rawReversals.2.get position

/-- Every cached descending view has its original complete comparison-adopter equation. -/
private theorem raw_reversal_original (reversed : Bool) (position : Fin 3) :
    rawReversal reversed position = Reversal.ofComparison (rawComparison reversed position) := by
  cases reversed
  all_goals
    dsimp only [rawReversal, rawReversals]
    exact DependentVector.ofFn_get _ _

/-- The cached reversal retains the entire original raw comparison through the exact double-reversal owner. -/
private theorem raw_reversal_retained (reversed : Bool) (position : Fin 3) :
    HEq (rawReversal reversed position).original (rawComparison reversed position) := by
  rewrite [raw_reversal_original]
  change HEq ((rawComparison reversed position).cast (rawEdge reversed position).reverse_reverse.symm)
    (rawComparison reversed position)
  exact (rawComparison reversed position).cast_original _

/-- Every original corner reads its stored raw reversal without constructing another descending owner. -/
@[expose] public def backward (corner : Corner Octahedron.owner) := rawReversal (entry corner.face).2 corner.position

/-- The all-occurrence getter preserves the exact original raw reversal constructor and comparison. -/
private theorem backward_original (corner : Corner Octahedron.owner) :
    backward corner = Reversal.ofComparison (rawComparison (entry corner.face).2 corner.position) :=
  raw_reversal_original _ _

/-- Each cached descending view keeps the exact inverse lift, negative count and original raw normalization. -/
public theorem raw_reversal_readings (reversed : Bool) (position : Fin 3) :
    (rawReversal reversed position).turn = (rawComparison reversed position).traversal.turn.inverse ∧
      (rawReversal reversed position).crossings = -(rawComparison reversed position).traversal.crossings ∧
      (rawEdge reversed position).reverse.doubledWinding =
        Winding.quarterPhase (rawEdge reversed position).reverse (rawEdge reversed position).reverse.stop -
          Winding.quarterPhase (rawEdge reversed position).reverse (rawEdge reversed position).reverse.start +
          4 * (rawReversal reversed position).crossings := by
  refine ⟨?_, ?_, (rawReversal reversed position).raw_eq⟩
  · rewrite [raw_reversal_original]
    exact Reversal.ofComparison_turn _
  · rewrite [raw_reversal_original]
    exact Reversal.ofComparison_crossings _

/-- Prepare one genuinely missing spatial-negative connector from its exact coefficients and saved cover clearance. -/
private def prepareTop (sourceEdge : PolynomialEdge) (source : Comparison sourceEdge (1 : Rational))
    (unit : sourceEdge.start = 0 ∧ sourceEdge.stop = 1) :
    (edge : PolynomialEdge) × Comparison edge (1 : Rational) :=
  let edge : PolynomialEdge := ⟨-sourceEdge.realPart, -sourceEdge.imagPart, 0, 1⟩
  let original := source.retained_clearance
  let negative := original.negBoth
  have interval : source.interval = (⟨0, 1, by decide⟩ : Interval.Bounds) :=
    RadialStrips.Chords.intervals_eq (source.start_eq.trans unit.1) (source.stop_eq.trans unit.2)
  have proper : edge.start < edge.stop := by
    change (0 : Rational) < 1
    decide
  have clearance : Certificate edge.realPart edge.imagPart ⟨edge.start, edge.stop, proper.le⟩ :=
    interval ▸ negative
  ⟨edge, Comparison.scan edge Reference.common.positive proper clearance⟩

/-- The prepared top keeps precisely the negated source coefficients and the genuine unchanged unit endpoints. -/
private theorem prepared_top_edge (sourceEdge : PolynomialEdge) (source : Comparison sourceEdge (1 : Rational))
    (unit : sourceEdge.start = 0 ∧ sourceEdge.stop = 1) :
    (prepareTop sourceEdge source unit).1 = ⟨-sourceEdge.realPart, -sourceEdge.imagPart, 0, 1⟩ := rfl

/-- Both original polynomial coordinates derive the entire spatial-negative top path, including its endpoints. -/
private theorem prepared_top_value (sourceEdge : PolynomialEdge) (source : Comparison sourceEdge (1 : Rational))
    (unit : sourceEdge.start = 0 ∧ sourceEdge.stop = 1) (time : Rational) :
    Path.value (prepareTop sourceEdge source unit).1 1 time = -Path.value sourceEdge 1 time := by
  rewrite [prepared_top_edge]
  apply Pair.ext <;> dsimp only [Path.value, Pair.neg_re, Pair.neg_im] <;>
    exact DensePolynomial.eval_neg _ _

/-- Cache the four missing source equatorial negative connectors from their original saved forward leaves. -/
private def sourceTops := vectorOfFn fun quarter : Quadrant =>
  prepareTop (Orientation.sourceSideForward quarter 0) (Orientation.sourceScanForward quarter 0)
    ((Orientation.sourceLeavesForward.get quarter).law.2.1 (.boundary ⟨0, by decide⟩))

/-- Cache the four genuinely distinct opposite equatorial negative connectors with their actual original clearings. -/
private def imageTops := vectorOfFn fun quarter : Quadrant =>
  prepareTop (Orientation.imageSideForward quarter 0) (Orientation.imageScanForward quarter 0)
    ((Orientation.imageLeavesForward.get quarter).law.2.1 (.boundary ⟨0, by decide⟩))

/-- Cache the four missing common-radial negative connectors from their same original completed leaf comparisons. -/
private def radialTops := vectorOfFn fun index : Fin 4 =>
  prepareTop (path (RadialStrips.Chords.leaves.get index).val.originalPaths (.boundary ⟨0, by decide⟩))
    (comparison (RadialStrips.Chords.leaves.get index).val.originalComparisons (.boundary ⟨0, by decide⟩))
    ((RadialStrips.Chords.leaves.get index).val.law.2.1 (.boundary ⟨0, by decide⟩))

/-- The selected source entry is its complete original top preparation, with no path, clearance or scan replay. -/
private theorem source_top_original (quarter : Quadrant) : sourceTops quarter =
    prepareTop (Orientation.sourceSideForward quarter 0) (Orientation.sourceScanForward quarter 0)
      ((Orientation.sourceLeavesForward.get quarter).law.2.1 (.boundary ⟨0, by decide⟩)) :=
  vectorOfFn_apply _ _

/-- The selected opposite entry retains its complete same independently cleared negative-connector preparation. -/
private theorem image_top_original (quarter : Quadrant) : imageTops quarter =
    prepareTop (Orientation.imageSideForward quarter 0) (Orientation.imageScanForward quarter 0)
      ((Orientation.imageLeavesForward.get quarter).law.2.1 (.boundary ⟨0, by decide⟩)) :=
  vectorOfFn_apply _ _

/-- The selected radial entry retains the exact negative-connector preparation of its original shared leaf. -/
private theorem radial_top_original (index : Fin 4) : radialTops index =
    prepareTop (path (RadialStrips.Chords.leaves.get index).val.originalPaths (.boundary ⟨0, by decide⟩))
      (comparison (RadialStrips.Chords.leaves.get index).val.originalComparisons (.boundary ⟨0, by decide⟩))
      ((RadialStrips.Chords.leaves.get index).val.law.2.1 (.boundary ⟨0, by decide⟩)) :=
  vectorOfFn_apply _ _

/-- Select the same original negative connector cache by its actual checked face-side occurrence. -/
public def topAt (corner : Corner Octahedron.owner) :
    (edge : PolynomialEdge) × Comparison edge (1 : Rational) :=
  if corner.position.val = 1 then
    if corner.face.val < 4 then sourceTops (Cells.quadrant corner.face)
    else imageTops (Purelib.Geometry.Plane.Quadrant.reflected (Cells.quadrant corner.face))
  else radialTops (RadialStrips.Chords.rayIndex corner)

/-- Every selected top retains precisely the negative coefficients of its original whole connector. -/
private theorem top_at_edge (corner : Corner Octahedron.owner) :
    (topAt corner).1 =
      ⟨-(path (Occurrences.pathsAt corner) (.boundary ⟨0, by decide⟩)).realPart,
        -(path (Occurrences.pathsAt corner) (.boundary ⟨0, by decide⟩)).imagPart, 0, 1⟩ := by
  dsimp only [topAt, Occurrences.pathsAt]
  by_cases middle : corner.position.val = 1
  · rewrite [ite_eq_left middle, ite_eq_left middle]
    by_cases primary : corner.face.val < 4
    · rewrite [ite_eq_left primary, ite_eq_left primary, source_top_original]
      rewrite (config := {transparency := .default}) [prepared_top_edge]
      rfl
    · rewrite [ite_eq_right primary, ite_eq_right primary, image_top_original]
      rewrite (config := {transparency := .default}) [prepared_top_edge]
      rfl
  · rewrite [ite_eq_right middle, ite_eq_right middle, radial_top_original, prepared_top_edge]
    rfl

/-- Read the actual top path from the preceding original face-side connector, retaining its true cyclic occurrence. -/
public def topEdge (corner : Corner Octahedron.owner) := (topAt corner.previous).1

/-- Read that same independently scanned top comparison without constructing another path or scan. -/
public def topComparison (corner : Corner Octahedron.owner) : Comparison (topEdge corner) (1 : Rational) :=
  (topAt corner.previous).2

/-- The selected original top path retains its true unit interval. -/
private theorem top_unit (corner : Corner Octahedron.owner) :
    (topEdge corner).start = 0 ∧ (topEdge corner).stop = 1 := by
  change (topAt corner.previous).1.start = 0 ∧ (topAt corner.previous).1.stop = 1
  rewrite [top_at_edge]
  exact ⟨rfl, rfl⟩

/-- Actual negated whole coefficients identify the top with the negative of the same previous terminal connector. -/
private theorem top_value (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (topEdge corner) 1 time =
      -Path.value (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0) 1 time := by
  have old := congrArg (fun paths : Paths Quadrilateral.disk => path paths (.boundary ⟨0, by decide⟩))
    (Occurrences.paths_corner corner.previous)
  dsimp only [topEdge]
  rewrite [top_at_edge, ← old]
  apply Pair.ext <;> dsimp only [Path.value, Pair.neg_re, Pair.neg_im] <;>
    exact DensePolynomial.eval_neg _ _

/-- The actual selected top and previous original connector have precisely the same retained unit interval. -/
private theorem top_interval (corner : Corner Octahedron.owner) :
    (topComparison corner).interval =
      (Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0).interval :=
  RadialStrips.Chords.intervals_eq
    (((topComparison corner).start_eq.trans (top_unit corner).1).trans
      (Occurrences.scan_unit _ 0).1.symm)
    (((topComparison corner).stop_eq.trans (top_unit corner).2).trans
      (Occurrences.scan_unit _ 0).2.symm)

/-- The actual two scans inherit the original constant-negative similarity with both endpoint raw corrections. -/
private theorem top_similarity (corner : Corner Octahedron.owner) :
    let previous := Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0
    let actual := topComparison corner
    actual.traversal.turn = previous.traversal.turn ∧
      actual.traversal.crossings - previous.traversal.crossings =
        Direction.branchCarry actual.traversal.initial.direction actual.traversal.terminal.direction -
          Direction.branchCarry previous.traversal.initial.direction previous.traversal.terminal.direction ∧
      (topEdge corner).doubledWinding =
        (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).doubledWinding -
          (Purelib.Data.Rat.Sign.Jump.signJump 1 ((topEdge corner).imagPart.eval previous.interval.lower *
            ((0 : Rational) * (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).imagPart.eval
              previous.interval.lower)) : Int) +
          Purelib.Data.Rat.Sign.Jump.signJump 1 ((topEdge corner).imagPart.eval previous.interval.upper *
            ((0 : Rational) * (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).imagPart.eval
              previous.interval.upper)) := by
  dsimp only
  let previous := Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0
  have units := Occurrences.scan_unit (Octahedron.surface.incidence.slot corner.previous) 0
  have proper : previous.interval.lower < previous.interval.upper := by
    change (Occurrences.scan _ 0).interval.lower < (Occurrences.scan _ 0).interval.upper
    rewrite [units.1, units.2]
    decide
  have actual := @Comparison.similarity_readings
    (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0) (topEdge corner) (1 : Rational)
    previous (topComparison corner) (top_interval corner) proper
    (⟨-1, 0⟩ : Pair Rational 1) (by decide) (fun _ => 1) (fun _ _ => by decide) (by
      intro time _
      rewrite [Pair.scale_one, top_value]
      apply Pair.ext <;> dsimp only [Pair.mul_re, Pair.mul_im, Pair.neg_re, Pair.neg_im] <;> ring1)
  exact actual

/-- Both real original scans retain equal full turns and the exact correction between their own absolute cuts. -/
public theorem top_readings (corner : Corner Octahedron.owner) :
    let previous := Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0
    let actual := topComparison corner
    actual.traversal.turn = previous.traversal.turn ∧
      actual.traversal.crossings - previous.traversal.crossings =
        Direction.branchCarry actual.traversal.initial.direction actual.traversal.terminal.direction -
          Direction.branchCarry previous.traversal.initial.direction previous.traversal.terminal.direction ∧
      (topEdge corner).doubledWinding =
        (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).doubledWinding := by
  dsimp only
  let previous := Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0
  have actual := top_similarity corner
  refine ⟨actual.1, actual.2.1, ?_⟩
  have raw := actual.2.2
  have initial : (topEdge corner).imagPart.eval previous.interval.lower *
      ((0 : Rational) *
        (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).imagPart.eval
          previous.interval.lower) = 0 := by ring1
  have terminal : (topEdge corner).imagPart.eval previous.interval.upper *
      ((0 : Rational) *
        (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).imagPart.eval
          previous.interval.upper) = 0 := by ring1
  rewrite [initial, terminal] at raw
  change (topEdge corner).doubledWinding =
    (Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0).doubledWinding - 1 + 1 at raw
  exact raw.trans (Int.sub_add_cancel _ 1)

/-- Original incidence retains the same whole previous connector and its complete corner-indexed comparison. -/
public theorem previous_original (corner : Corner Octahedron.owner) :
    Occurrences.side (Octahedron.surface.incidence.slot corner.previous) 0 =
      path (Occurrences.pathsAt corner.previous) (.boundary ⟨0, by decide⟩) ∧
    HEq (Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0)
      (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)) :=
  ⟨congrArg (fun paths : Paths Quadrilateral.disk => path paths (.boundary ⟨0, by decide⟩))
      (Occurrences.paths_corner corner.previous),
    Occurrences.scan_original _ _ (Occurrences.paths_corner corner.previous)
      (Occurrences.comparisons_corner corner.previous) ⟨0, by decide⟩⟩

/-- The new whole top path is exactly negative the same preceding connector used by the actual corner filling. -/
private theorem top_value_at (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (topEdge corner) 1 time =
      -Path.value (path (Occurrences.pathsAt corner.previous) (.boundary ⟨0, by decide⟩)) 1 time :=
  (top_value corner time).trans (congrArg (fun edge => -Path.value edge 1 time) (previous_original corner).1)

/-- Actual original interpolation derives the top's complete affine values from its physical and reference endpoints. -/
private theorem top_affine_value (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (topEdge corner) 1 time =
      (⟨(physical corner).2.x + time * ((nativeRays corner).2.x - (physical corner).2.x),
        (physical corner).2.y + time * ((nativeRays corner).2.y - (physical corner).2.y)⟩ : Pair Rational 1) := by
  let slot := Octahedron.surface.incidence.slot corner.previous
  have retained := Occurrences.retained_original slot
  have connector := Strip.connector_value (Occurrences.realization slot) (Occurrences.retainedLeaf slot)
    retained.1 rfl rfl true time
  change Path.value (path (Occurrences.retainedLeaf slot).originalPaths (.boundary ⟨0, by decide⟩)) 1 time =
    (⟨(transform ((Occurrences.matrices slot 1).identityInterpolation (1 - time))
        (Occurrences.vector slot)).x,
      (transform ((Occurrences.matrices slot 1).identityInterpolation (1 - time))
        (Occurrences.vector slot)).y⟩ : Pair Rational 1) at connector
  have same := congrArg (fun paths : Paths Quadrilateral.disk => path paths (.boundary ⟨0, by decide⟩))
    retained.2.1
  rewrite [same] at connector
  have actual := (top_value corner time).trans (congrArg (fun value : Pair Rational 1 => -value) connector)
  dsimp only [Occurrences.matrices, Occurrences.vector, slot] at actual
  rewrite [Octahedron.surface.incidence.corner_slot] at actual
  rewrite [← previous_vector_original corner]
  apply actual.trans
  apply Pair.ext
  all_goals
    dsimp only [Pair.neg_re, Pair.neg_im, physical, opposite, transform, Matrix.identityInterpolation,
      Matrix.scalarScale, Matrix.add, Matrix.identity]
    ring1

/-- The actual physical endpoint gives the same top's original real affine coefficient law. -/
private theorem top_real (corner : Corner Octahedron.owner) (time : Rational) :
    (topEdge corner).realPart.eval time =
      (physical corner).2.x + time * ((nativeRays corner).2.x - (physical corner).2.x) :=
  congrArg Pair.re (top_affine_value corner time)

/-- The actual reference endpoint gives the same top's original imaginary affine coefficient law. -/
private theorem top_imaginary (corner : Corner Octahedron.owner) (time : Rational) :
    (topEdge corner).imagPart.eval time =
      (physical corner).2.y + time * ((nativeRays corner).2.y - (physical corner).2.y) :=
  congrArg Pair.im (top_affine_value corner time)

/-- The previous face connector has the coordinate products retained by its original scan. -/
private theorem previous_coordinate_products (corner : Corner Octahedron.owner) (axis : Bool)
    (products : Comparison.CoordinateProducts
      (Occurrences.scan (Octahedron.surface.incidence.slot corner.previous) 0) axis) :
    Comparison.CoordinateProducts
      (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)) axis := by
  have same := previous_original corner
  exact Occurrences.scan_property _ _ same.1.symm same.2.symm
    (fun _ scan => Comparison.CoordinateProducts scan axis) products

/-- The selected top has the same coordinate-product positivity after negation. -/
private theorem top_coordinate_products (corner : Corner Octahedron.owner) :
    let slot := Octahedron.surface.incidence.slot corner.previous
    let axis := Pivot.axis ((Occurrences.retainedLeaf slot).centers
      (Quadrilateral.surface.incidence.corner (.boundary ⟨0, by decide⟩)).face)
    Comparison.CoordinateProducts (topComparison corner) axis := by
  dsimp only
  let slot := Octahedron.surface.incidence.slot corner.previous
  let axis := Pivot.axis ((Occurrences.retainedLeaf slot).centers
    (Quadrilateral.surface.incidence.corner (.boundary ⟨0, by decide⟩)).face)
  have previous := strip_products slot ⟨0, by decide⟩
  have same := top_interval corner
  have lower := congrArg (fun interval => interval.lower) same
  have scalar (first last : Rational) : first * last = (-first) * (-last) := by ring1
  change Comparison.CoordinateProducts (topComparison corner) axis
  intro time inside
  cases chosen : axis with
  | false =>
    change Comparison.CoordinateProducts (Occurrences.scan slot 0) axis at previous
    rewrite [chosen] at previous
    have actual := previous time (same ▸ inside)
    change 0 < (Occurrences.side slot 0).realPart.eval (Occurrences.scan slot 0).interval.lower *
      (Occurrences.side slot 0).realPart.eval time at actual
    rewrite [← lower] at actual
    have first := congrArg Pair.re (top_value corner (topComparison corner).interval.lower)
    have last := congrArg Pair.re (top_value corner time)
    change (topEdge corner).realPart.eval (topComparison corner).interval.lower =
      -(Occurrences.side slot 0).realPart.eval (topComparison corner).interval.lower at first
    change (topEdge corner).realPart.eval time = -(Occurrences.side slot 0).realPart.eval time at last
    change (0 : Rational) < (topEdge corner).realPart.eval (topComparison corner).interval.lower *
      (topEdge corner).realPart.eval time
    exact actual.trans_eq ((scalar _ _).trans (congrArg₂ (fun a b : Rational => a * b) first last).symm)
  | true =>
    change Comparison.CoordinateProducts (Occurrences.scan slot 0) axis at previous
    rewrite [chosen] at previous
    have actual := previous time (same ▸ inside)
    change 0 < (Occurrences.side slot 0).imagPart.eval (Occurrences.scan slot 0).interval.lower *
      (Occurrences.side slot 0).imagPart.eval time at actual
    rewrite [← lower] at actual
    have first := congrArg Pair.im (top_value corner (topComparison corner).interval.lower)
    have last := congrArg Pair.im (top_value corner time)
    change (topEdge corner).imagPart.eval (topComparison corner).interval.lower =
      -(Occurrences.side slot 0).imagPart.eval (topComparison corner).interval.lower at first
    change (topEdge corner).imagPart.eval time = -(Occurrences.side slot 0).imagPart.eval time at last
    change (0 : Rational) < (topEdge corner).imagPart.eval (topComparison corner).interval.lower *
      (topEdge corner).imagPart.eval time
    exact actual.trans_eq ((scalar _ _).trans (congrArg₂ (fun a b : Rational => a * b) first last).symm)

/-- The top and original previous connector retain the same genuine stored coordinate-half-plane evidence. -/
private theorem top_products (corner : Corner Octahedron.owner) :
    let slot := Octahedron.surface.incidence.slot corner.previous
    let axis := Pivot.axis ((Occurrences.retainedLeaf slot).centers
      (Quadrilateral.surface.incidence.corner (.boundary ⟨0, by decide⟩)).face)
    Comparison.CoordinateProducts (topComparison corner) axis ∧
      Comparison.CoordinateProducts
        (comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)) axis := by
  let slot := Octahedron.surface.incidence.slot corner.previous
  let axis := Pivot.axis ((Occurrences.retainedLeaf slot).centers
    (Quadrilateral.surface.incidence.corner (.boundary ⟨0, by decide⟩)).face)
  exact ⟨top_coordinate_products corner,
    previous_coordinate_products corner axis (strip_products slot ⟨0, by decide⟩)⟩

/-- Spatial negation derives the same preceding connector from the retained top without changing its orientation. -/
private theorem top_opposite (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (path (Occurrences.pathsAt corner.previous) (.boundary ⟨0, by decide⟩)) 1 time =
      -Path.value (topEdge corner) 1 time := by
  have actual := congrArg (fun value : Pair Rational 1 => -value) (top_value_at corner time).symm
  apply Eq.trans _ actual
  apply Pair.ext <;> dsimp only [Pair.neg_re, Pair.neg_im] <;> ring1
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open QuotientTrace.Sources.Radial.Realized.Canonical

/-- The original chronological cell admits the true affine restriction of the retained physical pullback coefficient. -/
private theorem cell_pullback_admitted (corner : Corner Octahedron.owner)
    (cell : Fin ((Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position).partition.count) :
    let row := (Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position
    let span := Line.Radial.cellAt row.partition cell
    let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
    let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
      (weights.2 / terminalWeight corner)
    let coefficient : Rational → Canonical := fun time =>
      (Line.turningExpression ⟨(physical corner).1.x, (physical corner).1.y⟩
        ⟨(physical corner).2.x, (physical corner).2.y⟩ 1 0 1).eval ⟨Parameter.value matrix time, 0⟩ *
          (⟨Parameter.derivative matrix time, 0⟩ : Canonical)
    (((Radial.Readings.programs.get (Cells.quadrant corner.face)).get corner.position) cell).Admits
      (fun time => coefficient (span.lower + (span.upper - span.lower) * time) *
        (⟨span.upper - span.lower, 0⟩ : Canonical)) := by
  dsimp only
  rewrite [Radial.Readings.programs_original]
  apply (cell_admitted corner cell).congr
  intro time lower upper
  let row := (Radial.sourceRows.get (Cells.quadrant corner.face)).get corner.position
  let span := Line.Radial.cellAt row.partition cell
  let weights := (Radial.weights (Cells.quadrant corner.face)) corner.position
  let matrix := Parameter.endpointWeights (weights.1 / initialWeight corner)
    (weights.2 / terminalWeight corner)
  have map := Parameter.restrict_value matrix span.lower span.upper time
  have derivative := Parameter.restrict_derivative matrix span.lower span.upper time
  rewrite [map, derivative]
  apply Basic.ext <;> dsimp only [Basic.mul_re, Basic.mul_im] <;> ring1

/-- The retained nominal quarter head and same old physical-cell whole remain the comparison's exact operands. -/
@[expose] public def Meaning (corner : Corner Octahedron.owner) : Type :=
  Radial.Readings.Meaning (Cells.quadrant corner.face) corner.position

/-- Abstract original quadrant indices keep the same retained partition telescope outside occurrence conversion. -/
private theorem sample_of_admissions (quarter : Purelib.Geometry.Plane.Quadrant) (side : Fin 3)
    (coefficient : Rational → Canonical)
    (wholeAdmitted : (Radial.canonicalProgram quarter side).Admits coefficient)
    (cellsAdmitted : ∀ cell : Fin ((Radial.sourceRows.get quarter).get side).partition.count,
      (((Radial.Readings.programs.get quarter).get side) cell).Admits (fun time =>
        let span := Line.Radial.cellAt ((Radial.sourceRows.get quarter).get side).partition cell
        coefficient (span.lower + (span.upper - span.lower) * time) *
          (⟨span.upper - span.lower, 0⟩ : Canonical))) (stage : Nat) :
    Norm.Basic.normSq (((Radial.canonicalProgram quarter side).model stage).integralSample -
      (RefinementProgram.geometricSum (List.ofFn ((Radial.Readings.programs.get quarter).get side))).sample stage) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale
          (Radial.canonicalProgram quarter side).errorScale
            (List.ofFn ((Radial.Readings.programs.get quarter).get side))) stage := by
  exact Purelib.Geometry.Rectangle.AxisPartition.admitted_sample_le
    ((Radial.sourceRows.get quarter).get side).partition
    (Line.Radial.cellAt ((Radial.sourceRows.get quarter).get side).partition) (fun _ => rfl)
    (Radial.canonicalProgram quarter side) coefficient wholeAdmitted
    ((Radial.Readings.programs.get quarter).get side) cellsAdmitted stage

/-- Actual physical pullbacks pay the same original whole-versus-chronological-word sample discrepancy.

The coefficient and restricted homography derivatives are the actual
physical affine expressions. The original retained partition supplies
its endpoint telescope; every programme and error scale stays unchanged.
No desired source, output or scan equality is a premise.
-/
private theorem physical_sample_le (corner : Corner Octahedron.owner) (stage : Nat) :
    let quarter := Cells.quadrant corner.face
    let side := corner.position
    let programs := (Radial.Readings.programs.get quarter).get side
    Norm.Basic.normSq (((Radial.canonicalProgram quarter side).model stage).integralSample -
      (RefinementProgram.geometricSum (List.ofFn programs)).sample stage) ≤
        quarterRadius (RefinementProgram.Admits.restrictionScale
          (Radial.canonicalProgram quarter side).errorScale (List.ofFn programs)) stage := by
  dsimp only
  have whole := source_admitted corner
  have cells := cell_pullback_admitted corner
  generalize quarterOriginal : Cells.quadrant corner.face = quarter at whole cells ⊢
  generalize sideOriginal : corner.position = side at whole cells ⊢
  exact sample_of_admissions quarter side _ whole cells stage

/-- Read the same completed comparison between the original source head and actual chronological cell fold.

Both retained programmes now admit the genuine physical coefficient under
its true parameter maps. The existing controller is returned directly;
its comparison starts, floors, stage choices and original output operands
are not reconstructed.
-/
@[expose] public def physical_meaning (corner : Corner Octahedron.owner) : Meaning corner :=
  (Radial.Readings.meanings.get (Cells.quadrant corner.face)).get corner.position

/-- Physical-source adoption keeps the complete original comparison controller pointer. -/
private theorem physical_meaning_original (corner : Corner Octahedron.owner) :
    physical_meaning corner =
      (Radial.Readings.meanings.get (Cells.quadrant corner.face)).get corner.position := rfl

/-- Every physical-source request retains the original starts, tolerance and complete paid comparison. -/
private theorem physical_compare_original (corner : Corner Octahedron.owner)
    (leftStart rightStart : Nat) (target : Rational) (positive : 0 < target) :
    (physical_meaning corner).compare leftStart rightStart target positive =
      ((Radial.Readings.meanings.get (Cells.quadrant corner.face)).get corner.position).compare
        leftStart rightStart target positive := rfl

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Readings

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Bases

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (columns columns_matrix)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation

/-- Every retained shared native row has the same original positive signed corner determinant. -/
private theorem orientation (reversed : Bool) (position : Fin 3) :
    0 < positionDeterminant (Readings.rawRay reversed position).1 (Readings.rawRay reversed position).2 := by
  cases reversed
  · dsimp only [Readings.rawRay, Readings.rawRays]
    rewrite [vectorOfFn_apply]
    exact native_orientation _
  · dsimp only [Readings.rawRay, Readings.rawRays]
    rewrite [vectorOfFn_apply]
    exact native_orientation _

/-- The shared positive pole row is the complete original pair already retained by its corner constructor. -/
private theorem pole_original : Readings.rawRay false 0 = Pole.rays := by
  dsimp only [Readings.rawRay, Readings.rawRays]
  rewrite [vectorOfFn_apply]
  rfl

/-- Retain the old pole basis and construct only the other two missing positive native column matrices. -/
private def positive : VectorData (Matrix.Invertible Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then Pole.basis
  else columns (Readings.rawRay false position).1 (Readings.rawRay false position).2
    (orientation false position).ne'

/-- Each positive basis retains exactly the two original native ray columns. -/
private theorem positive_matrix (position : Fin 3) :
    (positive position).matrix =
      ⟨(Readings.rawRay false position).1.x, (Readings.rawRay false position).2.x,
        (Readings.rawRay false position).1.y, (Readings.rawRay false position).2.y⟩ := by
  dsimp only [positive]
  rewrite [vectorOfFn_apply]
  by_cases first : position.val = 0
  · rewrite [ite_eq_left first]
    have original : position = 0 := Fin.ext first
    rewrite [original, pole_original]
    rfl
  · rewrite [ite_eq_right first]
    exact columns_matrix _ _ _

/-- Retain the old pole inverse and compute only the two genuinely missing positive basis inverses once. -/
private def positiveInverses : VectorData (Matrix.Invertible Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then Pole.inverse else (positive position).inverse

/-- Every supplied positive inverse is exactly the original inverse factory value for its same cached basis. -/
private theorem positive_inverse_original (position : Fin 3) :
    positiveInverses position = (positive position).inverse := by
  dsimp only [positiveInverses]
  rewrite [vectorOfFn_apply]
  by_cases first : position.val = 0
  · rewrite [ite_eq_left first]
    dsimp only [positive]
    rewrite [vectorOfFn_apply, ite_eq_left first]
    rfl
  · rewrite [ite_eq_right first]
    rfl

/-- Construct the three actual opposite native column bases from their own retained signed row points. -/
private def negative : VectorData (Matrix.Invertible Rational) 3 := vectorOfFn fun position =>
  columns (Readings.rawRay true position).1 (Readings.rawRay true position).2
    (orientation true position).ne'

/-- Each negative basis reads its same original opposite native columns. -/
private theorem negative_matrix (position : Fin 3) :
    (negative position).matrix =
      ⟨(Readings.rawRay true position).1.x, (Readings.rawRay true position).2.x,
        (Readings.rawRay true position).1.y, (Readings.rawRay true position).2.y⟩ := by
  dsimp only [negative]
  rewrite [vectorOfFn_apply]
  exact columns_matrix _ _ _

/-- The original six native-ray readbacks derive the complete negative scalar relation between the two bases. -/
private theorem negative_scale (position : Fin 3) :
    (negative position).matrix = Matrix.scalarScale (-1) (positive position).matrix := by
  rewrite [positive_matrix, negative_matrix, Readings.raw_values, Readings.raw_values]
  revert position
  decide

/-- Reuse the positive inverse caches through the genuine negative scalar operation, without another inversion. -/
private def negativeInverses : VectorData (Matrix.Invertible Rational) 3 := vectorOfFn fun position =>
  Matrix.Invertible.scale (-1) (by decide) (positiveInverses position)

/-- The retained negative inverse view is the complete original inverse of the same actual negative basis. -/
private theorem negative_inverse_original (position : Fin 3) :
    negativeInverses position = (negative position).inverse := by
  apply Matrix.Invertible.eq_of_matrix_eq
  have original := Matrix.Invertible.inverse_matrix_eq_of_scalarScale
    (left := positive position) (right := negative position) (-1) (by decide) (negative_scale position)
  have reciprocal : (-1 : Rational)⁻¹ = -1 := by decide
  rewrite [reciprocal] at original
  dsimp only [negativeInverses]
  rewrite [vectorOfFn_apply, positive_inverse_original]
  exact original.symm

/-- Select the same retained native basis through its actual source or opposite-target frame bit. -/
private def basis (reversed : Bool) (position : Fin 3) : Matrix.Invertible Rational :=
  match reversed with
  | false => positive position
  | true => negative position

/-- Select its actual retained inverse cache, preserving the same original basis owner. -/
private def inverseAt (reversed : Bool) (position : Fin 3) : Matrix.Invertible Rational :=
  match reversed with
  | false => positiveInverses position
  | true => negativeInverses position

/-- Every selected inverse is exactly the complete original inverse construction of its same selected basis. -/
private theorem inverse_original (reversed : Bool) (position : Fin 3) :
    inverseAt reversed position = (basis reversed position).inverse := by
  cases reversed
  · exact positive_inverse_original position
  · exact negative_inverse_original position

/-- The selected basis reads the actual two retained native ray columns for its same signed occurrence class. -/
private theorem matrix_value (reversed : Bool) (position : Fin 3) :
    (basis reversed position).matrix =
      ⟨(Readings.rawRay reversed position).1.x, (Readings.rawRay reversed position).2.x,
        (Readings.rawRay reversed position).1.y, (Readings.rawRay reversed position).2.y⟩ := by
  cases reversed
  · exact positive_matrix position
  · exact negative_matrix position

/-- The original complete pole basis pointer is retained inside the shared column cache. -/
private theorem pole_basis_retained : basis false 0 = Pole.basis := by
  dsimp only [basis, positive]
  rewrite [vectorOfFn_apply]
  rfl

/-- The original complete pole inverse pointer is retained without an inverse reconstruction. -/
private theorem pole_inverse_retained : inverseAt false 0 = Pole.inverse := by
  dsimp only [inverseAt, positiveInverses]
  rewrite [vectorOfFn_apply]
  rfl

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Bases

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Matrices

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation

/-- Construct an endpoint matrix from the retained row basis, its cached inverse and actual physical images. -/
private def ofCorner (corner : Corner Octahedron.owner) : Matrix Rational :=
  let basis := Bases.basis (Chords.entry corner.face).2 corner.position
  let inverse := Bases.inverseAt (Chords.entry corner.face).2 corner.position
  let images := physical corner
  Vector.mapOfImages basis inverse
    (Bases.inverse_original (Chords.entry corner.face).2 corner.position) images.1 images.2

/-- Both original ray columns map to their independently derived adjacent physical endpoint images. -/
private theorem actions (corner : Corner Octahedron.owner) :
    transform (ofCorner corner) (references corner).1 = (physical corner).1 ∧
      transform (ofCorner corner) (references corner).2 = (physical corner).2 := by
  have original := (Readings.raw_ray_original corner).trans (references_original corner).symm
  have first := Vector.mapOfImages_left
    (Bases.basis (Chords.entry corner.face).2 corner.position)
    (Bases.inverseAt (Chords.entry corner.face).2 corner.position)
    (Bases.inverse_original (Chords.entry corner.face).2 corner.position)
    (physical corner).1 (physical corner).2
  have last := Vector.mapOfImages_right
    (Bases.basis (Chords.entry corner.face).2 corner.position)
    (Bases.inverseAt (Chords.entry corner.face).2 corner.position)
    (Bases.inverse_original (Chords.entry corner.face).2 corner.position)
    (physical corner).1 (physical corner).2
  rewrite [Bases.matrix_value, original] at first last
  exact ⟨first, last⟩

/-- The original point determinant agrees with the scalar orientation of the same two vectors. -/
private theorem determinant_value (left right : Point Rational) :
    positionDeterminant left right = left.x * right.y - left.y * right.x := by
  unfold positionDeterminant
  ring1

/-- The genuine oriented original rays and derived physical tangent scales make this actual endpoint matrix positive. -/
private theorem determinant_positive (corner : Corner Octahedron.owner) : 0 < (ofCorner corner).determinant := by
  have original := Vector.transform_determinant
    (ofCorner corner) (references corner).1 (references corner).2
  rewrite [(actions corner).1, (actions corner).2] at original
  have source : 0 < positionDeterminant (references corner).1 (references corner).2 := by
    rewrite [references_original]
    exact native_orientation corner
  have target : 0 < positionDeterminant (physical corner).1 (physical corner).2 := by
    rewrite [determinant_value]
    exact Readings.physical_orientation corner
  have product : 0 < positionDeterminant (references corner).1 (references corner).2 *
      (ofCorner corner).determinant := by
    rewrite [_root_.mul_comm]
    exact target.trans_eq original
  exact Arithmetic.pos_of_mul_pos_right_direct product source.le

/-- The same supplied actual matrix is recovered whenever its two genuine original endpoint actions agree. -/
private theorem original_of_actions (corner : Corner Octahedron.owner) (retained : Matrix Rational)
    (first : transform retained (references corner).1 = (physical corner).1)
    (last : transform retained (references corner).2 = (physical corner).2) :
    ofCorner corner = retained := by
  have original := (Readings.raw_ray_original corner).trans (references_original corner).symm
  apply Vector.mapOfImages_original
    (Bases.basis (Chords.entry corner.face).2 corner.position)
    (Bases.inverseAt (Chords.entry corner.face).2 corner.position)
    (Bases.inverse_original (Chords.entry corner.face).2 corner.position)
    (physical corner).1 (physical corner).2 retained
  · rewrite [Bases.matrix_value, original]
    exact first
  · rewrite [Bases.matrix_value, original]
    exact last

/-- The eight opposite equatorial occurrences retain their original face and endpoint position. -/
private def oppositeCorners : VectorData (VectorData (Corner Octahedron.owner) 2) 4 :=
  vectorOfFn fun quarter => vectorOfFn fun selected =>
    ⟨imageFace quarter, if selected.val = 0 then 1 else 2⟩

/-- Cache only the eight opposite endpoint matrices whose original independent clearings are genuinely missing. -/
private def opposite : VectorData (VectorData (Matrix Rational) 2) 4 :=
  vectorOfFn fun quarter => vectorOfFn fun selected => ofCorner ((oppositeCorners quarter) selected)

/-- Each retained opposite matrix is exactly the same original two-image construction on its own genuine corner. -/
private theorem opposite_original (quarter : Quadrant) (selected : Fin 2) :
    (opposite quarter) selected = ofCorner ((oppositeCorners quarter) selected) := by
  dsimp only [opposite]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Read the selected actual opposite corner without replacing its own face or cyclic position. -/
private theorem opposite_corner (quarter : Quadrant) (selected : Fin 2) :
    (oppositeCorners quarter) selected =
      (⟨imageFace quarter, if selected.val = 0 then 1 else 2⟩ : Corner Octahedron.owner) := by
  dsimp only [oppositeCorners]
  rewrite [vectorOfFn_apply, vectorOfFn_apply]
  rfl

/-- Retain the three original primary endpoint matrices without recomputing their ray maps. -/
private def primary : VectorData (Matrix Rational) 3 := vectorOfFn fun position =>
  if position.val = 0 then Pole.matrix else if position.val = 1 then First.matrix else Last.matrix

/-- The primary cache reads the genuine three original matrices. -/
private theorem primary_value (position : Fin 3) :
    primary position =
      if position.val = 0 then Matrix.identity
      else if position.val = 1 then (⟨1, 0, -1, 2⟩ : Matrix Rational) else ⟨8, 7, 8, 9⟩ := by
  dsimp only [primary]
  rewrite [vectorOfFn_apply]
  by_cases pole : position.val = 0
  · rewrite [ite_eq_left pole, ite_eq_left pole]
    exact Pole.matrix_original
  · rewrite [ite_eq_right pole, ite_eq_right pole]
    by_cases first : position.val = 1
    · rewrite [ite_eq_left first, ite_eq_left first]
      exact First.matrix_value
    · rewrite [ite_eq_right first, ite_eq_right first]
      exact Last.matrix_value

/-- The old pole matrix has both original endpoint actions on every actual pole occurrence. -/
private theorem pole_actions (corner : Corner Octahedron.owner) (pole : corner.position.val = 0) :
    (transform Pole.matrix (references corner).1, transform Pole.matrix (references corner).2) = physical corner := by
  rewrite [Pole.matrix_original, references_original, native_values, native_side, physical_value]
  by_cases primary : corner.face.val < 4
  · simp only [ite_eq_left primary, ite_eq_left pole, ite_eq_right (show ¬(false = true) from by decide),
    -eq_self, -iff_self]
    decide
  · simp only [ite_eq_right primary, ite_eq_left pole, -eq_self, -iff_self]
    decide

/-- The original primary matrices have the actual two adjacent endpoint actions at every quadrant. -/
private theorem primary_actions (corner : Corner Octahedron.owner) (source : corner.face.val < 4) :
    (transform (primary corner.position) (references corner).1,
      transform (primary corner.position) (references corner).2) = physical corner := by
  rewrite [primary_value, references_original, native_values, native_side, physical_value,
    ite_eq_left source, ite_eq_left source, ite_eq_right (show ¬(false = true) from by decide)]
  exact (by decide : ∀ position : Fin 3,
    (transform (if position.val = 0 then Matrix.identity else if position.val = 1 then
        (⟨1, 0, -1, 2⟩ : Matrix Rational) else ⟨8, 7, 8, 9⟩)
      (if position.val = 0 then ((⟨-1, -1⟩ : Point Rational), (⟨1, -1⟩ : Point Rational))
        else if position.val = 1 then (⟨2, 0⟩, ⟨1, 1⟩) else (⟨-1, 1⟩, ⟨-2, 0⟩)).1,
    transform (if position.val = 0 then Matrix.identity else if position.val = 1 then
        (⟨1, 0, -1, 2⟩ : Matrix Rational) else ⟨8, 7, 8, 9⟩)
      (if position.val = 0 then ((⟨-1, -1⟩ : Point Rational), (⟨1, -1⟩ : Point Rational))
        else if position.val = 1 then (⟨2, 0⟩, ⟨1, 1⟩) else (⟨-1, 1⟩, ⟨-2, 0⟩)).2) =
      if position.val = 0 then (⟨-1, -1⟩, ⟨1, -1⟩)
      else if position.val = 1 then (⟨2, -2⟩, ⟨1, 1⟩) else (⟨-1, 1⟩, ⟨-16, -16⟩)) corner.position

/-- The actual opposite face is recovered from its original equatorial occurrence index. -/
private theorem image_face : ∀ face : Fin 8, ¬face.val < 4 →
    imageFace (Quadrant.reflected (Cells.quadrant face)) = face := by decide

/-- Select only cached matrices, retaining the old pole and primary values and the eight missing opposite values. -/
private def retained (corner : Corner Octahedron.owner) : Matrix Rational :=
  if corner.position.val = 0 then Pole.matrix
  else if corner.face.val < 4 then primary corner.position
  else (opposite (Quadrant.reflected (Cells.quadrant corner.face)))
    (if corner.position.val = 1 then 0 else 1)

/-- The retained matrix is exactly the original two-image construction on its same actual occurrence. -/
private theorem retained_original (corner : Corner Octahedron.owner) : retained corner = ofCorner corner := by
  dsimp only [retained]
  by_cases pole : corner.position.val = 0
  · rewrite [ite_eq_left pole]
    have actual := pole_actions corner pole
    exact (original_of_actions corner Pole.matrix (congrArg Prod.fst actual) (congrArg Prod.snd actual)).symm
  · rewrite [ite_eq_right pole]
    by_cases source : corner.face.val < 4
    · rewrite [ite_eq_left source]
      have actual := primary_actions corner source
      exact (original_of_actions corner _ (congrArg Prod.fst actual) (congrArg Prod.snd actual)).symm
    · rewrite [ite_eq_right source]
      by_cases middle : corner.position.val = 1
      · rewrite [ite_eq_left middle]
        apply (opposite_original _ 0).trans
        apply congrArg ofCorner
        rewrite [opposite_corner]
        exact Corner.ext (image_face corner.face source) (Fin.ext middle).symm
      · rewrite [ite_eq_right middle]
        apply (opposite_original _ 1).trans
        apply congrArg ofCorner
        rewrite [opposite_corner]
        apply Corner.ext
          (left := ⟨imageFace (Quadrant.reflected (Cells.quadrant corner.face)),
            if (1 : Fin 2).val = 0 then 1 else 2⟩) (right := corner)
          (image_face corner.face source)
        apply Fin.ext
        change (2 : Nat) = corner.position.val
        have bounded := corner.position.isLt
        omega0

/-- Every selected cached matrix has both genuine endpoint actions at the same original corner. -/
private theorem retained_actions (corner : Corner Octahedron.owner) :
    transform (retained corner) (references corner).1 = (physical corner).1 ∧
      transform (retained corner) (references corner).2 = (physical corner).2 := by
  rewrite [retained_original]
  exact actions corner

/-- Every selected cached matrix has positive determinant from its actual original geometric endpoint data. -/
private theorem retained_positive (corner : Corner Octahedron.owner) : 0 < (retained corner).determinant := by
  rewrite [retained_original]
  exact determinant_positive corner

/-- Every pole occurrence reads the same original whole pole matrix. -/
private theorem pole_retained (corner : Corner Octahedron.owner) (pole : corner.position.val = 0) :
    retained corner = Pole.matrix := by
  dsimp only [retained]
  exact ite_eq_left pole

/-- Every primary occurrence reads its same original cached primary matrix. -/
private theorem primary_retained (corner : Corner Octahedron.owner) (source : corner.face.val < 4) :
    retained corner = primary corner.position := by
  dsimp only [retained]
  by_cases pole : corner.position.val = 0
  · rewrite [ite_eq_left pole]
    dsimp only [primary]
    rewrite [vectorOfFn_apply, ite_eq_left pole]
    rfl
  · rewrite [ite_eq_right pole, ite_eq_left source]
    rfl

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Matrices

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.PhysicalSides

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.List
open Purelib.Topology.Surface.Triangulation
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open EquatorialStrips
open RadialStrips

/-- Exact path identity and complete saved comparison transport preserve its full lifted physical reading. -/
public theorem turn_retained {firstEdge lastEdge : PolynomialEdge}
    (first : Comparison firstEdge (1 : Rational)) (last : Comparison lastEdge (1 : Rational))
    (same : firstEdge = lastEdge) (retained : HEq first last) :
    first.traversal.turn = last.traversal.turn :=
  Occurrences.scan_property first last same retained (fun _ value => value.traversal.turn = last.traversal.turn) rfl

/-- Each equatorial cell's two original native-forward physical sides retain the genuine signed phase correction. -/
private theorem equatorial (quarter : Purelib.Geometry.Plane.Quadrant) :
    (Occurrences.scan (.interior (equatorialCell quarter) true) 3).traversal.turn =
      Lifted.compose (InternalPhases.comparison (equatorialCell quarter)).traversal.turn
        (Occurrences.scan (.interior (equatorialCell quarter) false) 3).traversal.turn.inverse := by
  have source := turn_retained _ _ (Occurrences.source_side quarter 3) (Occurrences.source_scan quarter 3)
  have image := turn_retained _ _ (Occurrences.image_side quarter 3) (Occurrences.image_scan quarter 3)
  have phase := turn_retained _ _ (InternalPhases.equatorial_original quarter).1
    (InternalPhases.equatorial_original quarter).2
  rewrite [source, image, phase]
  exact (Orientation.frame_readings_forward quarter).1

/-- Each radial cell preserves its two distinct common-frame physical scans and actual signed phase scan. -/
private theorem radial (index : Fin 8) :
    (Occurrences.scan (.interior (RadialStrips.cells index) true) 3).traversal.turn =
      Lifted.compose (InternalPhases.comparison (RadialStrips.cells index)).traversal.turn
        (Occurrences.scan (.interior (RadialStrips.cells index) false) 3).traversal.turn.inverse := by
  have source := turn_retained _ _ (Occurrences.radial_source_side index) (Occurrences.radial_source_scan index)
  have image := turn_retained _ _ (Occurrences.radial_image_side index) (Occurrences.radial_image_scan index)
  have phase := turn_retained _ _ (InternalPhases.radial_original index).1 (InternalPhases.radial_original index).2
  rewrite [source, image, phase]
  exact (Chords.Pairs.Phases.readings index).1

/-- The executable original-cell decoder derives every internal physical pair from its genuine local geometry. -/
private theorem cell (original : Fin Octahedron.owner.internalEdges.length) :
    (Occurrences.scan (.interior original true) 3).traversal.turn =
      Lifted.compose (InternalPhases.comparison original).traversal.turn
        (Occurrences.scan (.interior original false) 3).traversal.turn.inverse := by
  cases selected : InternalPhases.index original with
  | inl quarter =>
    have same := InternalPhases.cell_original original
    rewrite [selected] at same
    change equatorialCell quarter = original at same
    rewrite [← same]
    exact equatorial quarter
  | inr index =>
    have same := InternalPhases.cell_original original
    rewrite [selected] at same
    change RadialStrips.cells index = original at same
    rewrite [← same]
    exact radial index

/-- Pairing the same two physical occurrences removes only their inverse side displacement and retains the phase. -/
private theorem pair (original : Fin Octahedron.owner.internalEdges.length) :
    Lifted.compose (Occurrences.scan (.interior original false) 3).traversal.turn
      (Occurrences.scan (.interior original true) 3).traversal.turn =
        (InternalPhases.comparison original).traversal.turn := by
  rewrite [cell]
  let source := (Occurrences.scan (.interior original false) 3).traversal.turn
  let phase := (InternalPhases.comparison original).traversal.turn
  change Lifted.compose source (Lifted.compose phase source.inverse) = phase
  rewrite [← Lifted.compose_assoc, Lifted.compose_comm source phase, Lifted.compose_assoc,
    Lifted.compose_inverse, Lifted.compose_zero]
  rfl

/-- The independent original boundary count makes precisely the original boundary-slot word empty. -/
public theorem boundary_empty : Slot.boundaryOccurrences Octahedron.owner = [] := by
  have empty {size : Nat} (same : size = 0) (value : Fin size → Slot Octahedron.owner) :
      List.ofFn value = [] := by
    cases same
    rfl
  exact empty Octahedron.cell_counts.1 _

/-- The original face-side occurrence permutation folds the actual physical side scans to the retained phase word.

The paired physical sides are the same native-forward equatorial and
common-radial occurrences. Their full lifted corrections are derived
locally; the ordered phase word keeps its nonzero residual instead of
assuming pair cancellation or a global balance.
-/
public theorem phase_fold :
    Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
      Octahedron.surface.incidence.faceOccurrences =
    Lifted.sum Reference.common.positive (fun original => (InternalPhases.comparison original).traversal.turn)
      (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original)) := by
  have sewn := Lifted.sum_sewn Reference.common.positive
    (fun slot => (Occurrences.scan slot 3).traversal.turn) _ _ _
    Octahedron.surface.incidence.occurrence_permutation
  rewrite [boundary_empty, Lifted.sum_nil, Lifted.zero_compose] at sewn
  apply sewn.trans
  let paired := fun original : Fin Octahedron.owner.internalEdges.length =>
    ((Slot.interior original false : Slot Octahedron.owner), Slot.interior original true)
  have mapped := Lifted.sum_map Reference.common.positive
    (fun selected : Slot Octahedron.owner × Slot Octahedron.owner =>
      Lifted.compose (Occurrences.scan selected.1 3).traversal.turn
        (Occurrences.scan selected.2 3).traversal.turn)
    paired (List.ofFn (fun original : Fin Octahedron.owner.internalEdges.length => original))
  rewrite [OfFn.Basic.map_ofFn] at mapped
  exact mapped.trans (Lifted.sum_congr Reference.common.positive _ _ _ (fun original _ => pair original))

/-- The computed physical side fold is exactly two full turns, derived from the same twelve actual phase scans. -/
private theorem turn :
    Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
      Octahedron.surface.incidence.faceOccurrences = Lifted.integerTurns Reference.common.positive 2 :=
  phase_fold.trans InternalPhases.ordered_turn

/-- The physical side fold agrees separately with the independent original octahedral Euler count. -/
private theorem euler :
    Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
      Octahedron.surface.incidence.faceOccurrences =
        Lifted.integerTurns Reference.common.positive Octahedron.owner.eulerCharacteristic :=
  phase_fold.trans InternalPhases.ordered_euler

/-- The same result reads all original face-major corner slots without replacing their physical scan controllers. -/
private theorem face_turn :
    Lifted.sum Reference.common.positive
      (fun corner : Corner Octahedron.owner =>
        (Occurrences.scan (Octahedron.surface.incidence.slot corner) 3).traversal.turn)
      (List.ofFn (Corner.ofCode Octahedron.owner)) = Lifted.integerTurns Reference.common.positive 2 := by
  have mapped := Lifted.sum_map Reference.common.positive
    (fun slot => (Occurrences.scan slot 3).traversal.turn) Octahedron.surface.incidence.slot
    (List.ofFn (Corner.ofCode Octahedron.owner))
  rewrite [OfFn.Basic.map_ofFn] at mapped
  exact mapped.symm.trans turn

open Purelib.Geometry.Rational.Plane.Turn.Path.Filling
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

/-- Each retained strip derives both connector turns and its physical side turn from the same completed scans. -/
private theorem connector (slot : Slot Octahedron.owner) :
    Lifted.compose (Occurrences.scan slot 2).traversal.turn (Occurrences.scan slot 3).traversal.turn =
      (Occurrences.scan slot 0).traversal.turn.inverse := by
  have retained := Occurrences.retained_original slot
  have readings := Strip.connector_readings_of_comparisons (Occurrences.realization slot)
    (Occurrences.retainedLeaf slot) retained.1 rfl Reference.common.positive
    (Occurrences.retainedLeaf slot).originalComparisons
  have original (boundary : Fin 4) := turn_retained
    (comparison (Occurrences.retainedLeaf slot).originalComparisons (.boundary boundary))
    (Occurrences.scan slot boundary)
    (congrArg (fun paths : Paths Quadrilateral.disk => path paths (.boundary boundary)) retained.2.1)
    (Occurrences.scan_original _ _ retained.2.1 retained.2.2 boundary)
  exact (congrArg₂ Lifted.compose
    (original ⟨2, by decide⟩) (original ⟨3, by decide⟩)).symm.trans
      (readings.1.trans (congrArg Lifted.inverse (original ⟨0, by decide⟩)))

/-- Summing the same retained connector relations preserves the full physical side residual and both endpoint words. -/
public theorem connector_fold :
    Lifted.compose
      (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 2).traversal.turn)
        Octahedron.surface.incidence.faceOccurrences)
      (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 3).traversal.turn)
        Octahedron.surface.incidence.faceOccurrences) =
      (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 0).traversal.turn)
        Octahedron.surface.incidence.faceOccurrences).inverse := by
  have original := Lifted.sum_congr Reference.common.positive Octahedron.surface.incidence.faceOccurrences
    (fun slot => Lifted.compose (Occurrences.scan slot 2).traversal.turn (Occurrences.scan slot 3).traversal.turn)
    (fun slot => (Occurrences.scan slot 0).traversal.turn.inverse) (fun slot _ => connector slot)
  exact (Lifted.sum_compose Reference.common.positive
    (fun slot => (Occurrences.scan slot 2).traversal.turn)
    (fun slot => (Occurrences.scan slot 3).traversal.turn) _).symm.trans
    (original.trans (Lifted.inverse_sum Reference.common.positive
      (fun slot => (Occurrences.scan slot 0).traversal.turn) _).symm)

/-- Actual original strip incidence fixes both connector words with the independently scanned two-turn residual.

The initial and terminal words remain sums of their original completed
leaf controllers. The two full turns come from the separately derived
physical side fold; no corner filling, source charge or endpoint balance
is supplied or inferred here.
-/
private theorem connector_inventory :
    Lifted.compose
      (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 2).traversal.turn)
        Octahedron.surface.incidence.faceOccurrences)
      (Lifted.integerTurns Reference.common.positive 2) =
      (Lifted.sum Reference.common.positive (fun slot => (Occurrences.scan slot 0).traversal.turn)
        Octahedron.surface.incidence.faceOccurrences).inverse := by
  have actual := connector_fold
  rewrite [turn] at actual
  exact actual

/-- The connector inventory uses the same original face-major occurrence word needed by the corner fillings. -/
public theorem face_connector_inventory :
    Lifted.compose
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (Occurrences.scan (Octahedron.surface.incidence.slot corner) 2).traversal.turn)
        (List.ofFn (Corner.ofCode Octahedron.owner)))
      (Lifted.integerTurns Reference.common.positive 2) =
      (Lifted.sum Reference.common.positive
        (fun corner : Corner Octahedron.owner =>
          (Occurrences.scan (Octahedron.surface.incidence.slot corner) 0).traversal.turn)
        (List.ofFn (Corner.ofCode Octahedron.owner))).inverse := by
  have original (boundary : Fin 4) := Lifted.sum_map Reference.common.positive
    (fun slot => (Occurrences.scan slot boundary).traversal.turn) Octahedron.surface.incidence.slot
    (List.ofFn (Corner.ofCode Octahedron.owner))
  have first := original 2
  have last := original 0
  rewrite [OfFn.Basic.map_ofFn] at first last
  rewrite [← first, ← last]
  exact connector_inventory

end Purelib.Examples.Geometry.Sphere.Reference.Seams.PhysicalSides

namespace Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Fillings

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Topology.Surface.Triangulation

/-- Choose the actual radial endpoint ray of each corner, preserving the original native occurrence. -/
private def fixedVector (corner : Corner Octahedron.owner) : Point Rational :=
  if corner.position.val = 1 then (references corner).2 else (references corner).1

/-- Every actual chosen native radial ray has its genuine squared length two. -/
private theorem fixed_norm (corner : Corner Octahedron.owner) :
    (fixedVector corner).x ^ 2 + (fixedVector corner).y ^ 2 = 2 := by
  dsimp only [fixedVector]
  rewrite [references_original, native_values]
  generalize (Chords.entry corner.face).2 = negative
  generalize corner.position = position
  revert negative position
  decide

/-- The actual nonzero radial endpoint provides a strict fixed-vector floor. -/
private theorem fixed_positive (corner : Corner Octahedron.owner) :
    0 < (fixedVector corner).x ^ 2 + (fixedVector corner).y ^ 2 := by
  rewrite [fixed_norm]
  decide

/-- Genuine radial matrix incidence proves the retained actual corner matrix fixes this same radial ray. -/
private theorem fixed (corner : Corner Octahedron.owner) :
    transform (Matrices.retained corner) (fixedVector corner) = fixedVector corner := by
  dsimp only [fixedVector]
  by_cases middle : corner.position.val = 1
  · rewrite [ite_eq_left middle]
    apply (Matrices.retained_actions corner).2.trans
    rewrite [physical_original]
    have previous : corner.previous.position.val ≠ 1 := by
      dsimp only [Corner.previous, Corner.previousPosition]
      rewrite [middle]
      decide
    rewrite [terminal_matrix, ite_eq_right previous, Point.Vector.transform_identity]
    exact (congrArg Prod.snd (references_original corner)).symm
  · rewrite [ite_eq_right middle]
    apply (Matrices.retained_actions corner).1.trans
    rewrite [physical_original, initial_matrix, ite_eq_right middle,
      Point.Vector.transform_identity]
    exact (congrArg Prod.fst (references_original corner)).symm

/-- Original native orientation supplies the same two endpoint rays' scalar noncollinearity. -/
private theorem noncollinear (corner : Corner Octahedron.owner) :
    (references corner).1.x * (references corner).2.y -
      (references corner).1.y * (references corner).2.x ≠ 0 := by
  have positive : 0 < positionDeterminant (references corner).1 (references corner).2 := by
    rewrite [references_original]
    exact native_orientation corner
  exact (positive.trans_eq (Matrices.determinant_value _ _)).ne'

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling

/-- Twelve genuine original occurrences represent the distinct retained corner coefficient families.

The primary three retain their old data. Opposite poles share one ray
family; the eight other opposite corners keep their independent original
quadrants and endpoint clearings.
-/
@[expose] public def corners : VectorData (Corner Octahedron.owner) 12 :=
  .cons ⟨sourceFace 0, 0⟩
    (.cons ⟨sourceFace 0, 1⟩
      (.cons ⟨sourceFace 0, 2⟩
        (.cons ⟨imageFace 0, 0⟩
          (.cons ⟨imageFace 0, 1⟩
            (.cons ⟨imageFace 0, 2⟩
              (.cons ⟨imageFace 1, 1⟩
                (.cons ⟨imageFace 1, 2⟩
                  (.cons ⟨imageFace 2, 1⟩
                    (.cons ⟨imageFace 2, 2⟩
                      (.cons ⟨imageFace 3, 1⟩
                        (.cons ⟨imageFace 3, 2⟩
                          .nil)))))))))))

/-- Cache only original matrix pointers for the twelve distinct actual coefficient families. -/
private def matrices : VectorData (Matrix Rational) 12 := vectorOfFn fun index =>
  if index.val = 0 then Pole.matrix else if index.val = 1 then First.matrix
  else if index.val = 2 then Last.matrix else Matrices.retained (corners index)

/-- Every representative matrix is exactly the retained actual matrix on that same genuine occurrence. -/
private theorem matrix_original (index : Fin 12) : matrices index = Matrices.retained (corners index) := by
  have source : (sourceFace 0).val < 4 := by decide
  by_cases pole : index.val = 0
  · have selected : index = 0 := Fin.ext pole
    subst index
    change Pole.matrix = Matrices.retained ⟨sourceFace 0, 0⟩
    exact (Matrices.pole_retained _ (by decide)).symm
  · by_cases first : index.val = 1
    · have selected : index = 1 := Fin.ext first
      subst index
      change First.matrix = Matrices.retained ⟨sourceFace 0, 1⟩
      rewrite [Matrices.primary_retained (⟨sourceFace 0, 1⟩ : Corner Octahedron.owner) source]
      dsimp only [Matrices.primary]
      rewrite [vectorOfFn_apply]
      rfl
    · by_cases last : index.val = 2
      · have selected : index = 2 := Fin.ext last
        subst index
        change Last.matrix = Matrices.retained ⟨sourceFace 0, 2⟩
        rewrite [Matrices.primary_retained (⟨sourceFace 0, 2⟩ : Corner Octahedron.owner) source]
        dsimp only [Matrices.primary]
        rewrite [vectorOfFn_apply]
        rfl
      · dsimp only [matrices]
        rewrite [vectorOfFn_apply, ite_eq_right pole, ite_eq_right first, ite_eq_right last]
        rfl

/-- Cache the old original primary ray tuples and reuse the six retained raw rows for opposite occurrences. -/
private def rays : VectorData (Point Rational × Point Rational) 12 := vectorOfFn fun index =>
  if index.val = 0 then Pole.rays else if index.val = 1 then First.rays
  else if index.val = 2 then Last.rays
  else Readings.rawRay (Chords.entry (corners index).face).2 (corners index).position

/-- Every representative ray pair is the same original outgoing and preceding reference pair. -/
private theorem rays_original (index : Fin 12) : rays index = references (corners index) := by
  by_cases pole : index.val = 0
  · have selected : index = 0 := Fin.ext pole
    subst index
    change Pole.rays = references ⟨sourceFace 0, 0⟩
    exact (references_original _).symm
  · by_cases first : index.val = 1
    · have selected : index = 1 := Fin.ext first
      subst index
      change First.rays = references ⟨sourceFace 0, 1⟩
      exact (references_original _).symm
    · by_cases last : index.val = 2
      · have selected : index = 2 := Fin.ext last
        subst index
        change Last.rays = references ⟨sourceFace 0, 2⟩
        exact (references_original _).symm
      · dsimp only [rays]
        rewrite [vectorOfFn_apply, ite_eq_right pole, ite_eq_right first, ite_eq_right last]
        exact (Readings.raw_ray_original _).trans (references_original _).symm

/-- Retain all three original primary coefficient pairs and construct only the nine missing opposite pairs once. -/
private def coordinates : VectorData (VectorData (Sparse Rational 2) 2) 12 := vectorOfFn fun index =>
  if index.val = 0 then Pole.coordinates else if index.val = 1 then First.coordinates
  else if index.val = 2 then Last.coordinates
  else Grid.Matrix.Corner.coefficients (matrices index) (rays index).1 (rays index).2

/-- Every saved coefficient pair is exactly the original shared constructor on its same matrix and native rays. -/
private theorem coordinates_original (index : Fin 12) :
    coordinates index = Grid.Matrix.Corner.coefficients (matrices index) (rays index).1 (rays index).2 := by
  by_cases pole : index.val = 0
  · have selected : index = 0 := Fin.ext pole
    subst index
    change Pole.coordinates = Grid.Matrix.Corner.coefficients Pole.matrix Pole.rays.1 Pole.rays.2
    rfl
  · by_cases first : index.val = 1
    · have selected : index = 1 := Fin.ext first
      subst index
      change First.coordinates = Grid.Matrix.Corner.coefficients First.matrix First.rays.1 First.rays.2
      exact Pole.first_coefficients_original.symm
    · by_cases last : index.val = 2
      · have selected : index = 2 := Fin.ext last
        subst index
        change Last.coordinates = Grid.Matrix.Corner.coefficients Last.matrix Last.rays.1 Last.rays.2
        exact Pole.last_coefficients_original.symm
      · dsimp only [coordinates]
        rewrite [vectorOfFn_apply, ite_eq_right pole, ite_eq_right first, ite_eq_right last]
        rfl

/-- Each saved coefficient family realizes the full original matrix interpolation of its genuine native rays. -/
private theorem realized (index : Fin 12) :
    Grid.Matrix.Corner.Realization (matrices index) (rays index).1 (rays index).2 (coordinates index) := by
  rewrite [coordinates_original]
  exact Grid.Matrix.Corner.coefficients_value _ _ _

/-- Genuine original endpoint geometry proves the representative matrix determinant positive. -/
private theorem determinant_positive (index : Fin 12) : 0 < (matrices index).determinant := by
  rewrite [matrix_original]
  exact Matrices.retained_positive _

/-- The representative family retains the same genuine nonzero radial fixed ray. -/
private theorem fixed_original (index : Fin 12) :
    Point.Vector.transform (matrices index) (fixedVector (corners index)) =
      fixedVector (corners index) := by
  rewrite [matrix_original]
  exact fixed _

/-- The same representative native rays remain genuinely noncollinear. -/
private theorem rays_noncollinear (index : Fin 12) :
    (rays index).1.x * (rays index).2.y - (rays index).1.y * (rays index).2.x ≠ 0 := by
  rewrite [rays_original]
  exact noncollinear _

open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Geometry.Rational (Box)

/-- Retain old pole and first-corner Horner caches and compute only the ten genuinely missing cache pairs once. -/
private def coefficientBounds : VectorData (Horner × Horner) 12 := vectorOfFn fun index =>
  if index.val = 0 then Pole.coefficientBounds else if index.val = 1 then First.coefficientBounds
  else (Sparse.Bounds.bounds (coordinates index 0) Box.unit.normSqBound,
    Sparse.Bounds.bounds (coordinates index 1) Box.unit.normSqBound)

/-- Retain the two existing preparation floors and compute genuine fixed-ray floors only for missing families. -/
private def floors : VectorData Rational 12 := vectorOfFn fun index =>
  if index.val = 0 then Grid.Matrix.Corner.fixedFloor Pole.matrix Pole.rays.1 Pole.rays.2
  else if index.val = 1 then Vector.affineNormSqFloor First.rays.1 First.rays.2 / 8
  else Grid.Matrix.Corner.fixedFloor (matrices index) (rays index).1 (rays index).2

/-- Every missing family's floor is computed from its same actual positive matrix and original rays. -/
private theorem floor_original (index : Fin 12) (notPole : index.val ≠ 0) (notFirst : index.val ≠ 1) :
    floors index = Grid.Matrix.Corner.fixedFloor (matrices index) (rays index).1 (rays index).2 := by
  dsimp only [floors]
  rewrite [vectorOfFn_apply, ite_eq_right notPole, ite_eq_right notFirst]
  rfl

/-- The exact original preparation type retains one family's coefficient, Horner and floor indices. -/
private def PreparedAt (index : Fin 12) (floor : Rational) : Type _ :=
  Grid.Prepared Box.unit (coordinates index 0) (coordinates index 1)
    (coefficientBounds index).1 (coefficientBounds index).2 floor

/-- A preparation and its canonical vertices retain the same original indexed grid type. -/
private def Preparation (index : Fin 12) (floor : Rational) : Type _ :=
  {prepared : PreparedAt index floor // Grid.CanonicalVertices prepared}

/-- The opposite pole retains the identity action on its original two rays. -/
private theorem opposite_pole_matrix : matrices 3 = Matrix.identity := by
  have actual := matrix_original 3
  change matrices 3 = Matrices.retained ⟨imageFace 0, 0⟩ at actual
  exact (actual.trans (Matrices.pole_retained _ (by decide))).trans Pole.matrix_original

/-- The opposite pole retains its original two upward rays. -/
private theorem opposite_pole_rays : rays 3 = (⟨1, 1⟩, ⟨-1, 1⟩) := by
  have actual := rays_original 3
  change rays 3 = references ⟨imageFace 0, 0⟩ at actual
  rewrite [references_original, native_values, image_entry] at actual
  exact actual.trans (by decide)

/-- The actual opposite pole interpolation has vertical coordinate one everywhere. -/
private theorem opposite_pole_vertical (point : Canonical) :
    (Grid.image (coordinates 3 0) (coordinates 3 1) point).y = 1 := by
  have actual := congrArg Point.y (realized 3 point)
  rewrite [opposite_pole_matrix, opposite_pole_rays] at actual
  apply actual.trans
  dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
    Matrix.identity, Point.Affine.affineCombination]
  ring1

/-- The original opposite pole selects the vertical coordinate at its tied initial vertex. -/
private theorem opposite_pole_pivot :
    Point.Vector.Pivot.axis (Grid.image (coordinates 3 0) (coordinates 3 1) (Grid.vertices Box.unit 0)) = true := by
  have origin : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have value : Grid.image (coordinates 3 0) (coordinates 3 1) (⟨0, 0⟩ : Canonical) =
      (⟨1, 1⟩ : Point Rational) := by
    have actual := realized 3 (⟨0, 0⟩ : Canonical)
    rewrite [opposite_pole_matrix, opposite_pole_rays] at actual
    exact actual.trans (by decide)
  rewrite [origin, value]
  exact Point.Vector.Pivot.axis_eq_true_of_le _ (by decide)

/-- The actual vertical coordinate is bounded below by one on the complete unit box. -/
private theorem opposite_pole_lower (point : Canonical) (_inside : Box.unit.Contains point) :
    (1 : Rational) ≤ Point.Vector.Pivot.coordinate true (Grid.image (coordinates 3 0) (coordinates 3 1) point) := by
  change (1 : Rational) ≤ (Grid.image (coordinates 3 0) (coordinates 3 1) point).y
  rewrite [opposite_pole_vertical]
  decide

/-- The direct opposite-pole leaf retains its original whole-box paths and scans. -/
private def oppositePoleDirect : Grid.LeafData (coordinates 3 0) (coordinates 3 1) Box.unit (1 ^ 2) :=
  Grid.ofCoordinateLower (coordinates 3 0) (coordinates 3 1) Box.unit true 1 (by decide)
    opposite_pole_pivot opposite_pole_lower

/-- The original determinant floor is bounded by the actual opposite-pole midpoint reading. -/
private theorem opposite_pole_floor : floors 3 ≤ (1 : Rational) ^ 2 := by
  let point : Canonical := ⟨0, 1 / 2⟩
  have inside : Box.unit.Contains point := by decide
  have actual : Grid.image (coordinates 3 0) (coordinates 3 1) point = (⟨0, 1⟩ : Point Rational) := by
    have original := realized 3 point
    rewrite [opposite_pole_matrix, opposite_pole_rays] at original
    exact original.trans (by decide)
  have bound := Grid.Matrix.Corner.image_floor_of_fixed Box.unit (matrices 3) (rays 3).1 (rays 3).2
    (fixedVector (corners 3)) (coordinates 3) (realized 3) (fixed_positive (corners 3))
    (fixed_original 3) (determinant_positive 3) (rays_noncollinear 3) (by decide) (by decide) point inside
  rewrite [← floor_original 3 (by decide) (by decide), actual] at bound
  exact bound.trans_eq (by decide)

/-- Weaken only the leaf floor while retaining the direct opposite-pole paths, scans and centers. -/
private def oppositePoleLeaf : Grid.LeafData (coordinates 3 0) (coordinates 3 1) Box.unit (floors 3) := by
  let original := oppositePoleDirect
  refine ⟨original.vertices, original.originalPaths, original.originalComparisons, original.centers, ?_⟩
  obtain ⟨inside, unit, realization, endpoints, opposite, centers, floor, products⟩ := original.law
  exact ⟨inside, unit, realization, endpoints, opposite, centers,
    fun face => opposite_pole_floor.trans (floor face), products⟩

/-- The opposite-pole leaf keeps the original unit-box vertices. -/
private theorem opposite_pole_vertices : oppositePoleLeaf.vertices = Grid.vertices Box.unit := by
  change oppositePoleDirect.vertices = Grid.vertices Box.unit
  exact Grid.ofCoordinateLower_vertices (coordinates 3 0) (coordinates 3 1) Box.unit true 1
    (by decide) opposite_pole_pivot opposite_pole_lower

/-- Adopt the opposite pole's direct leaf using its original coefficient caches and floor. -/
private def oppositePolePrepared : Preparation 3 (floors 3) :=
  ⟨Grid.ofSingleLeaf Box.unit (coordinates 3 0) (coordinates 3 1) (coefficientBounds 3).1
      (coefficientBounds 3).2 (floors 3) oppositePoleLeaf,
    Grid.ofSingleLeaf_vertices Box.unit (coordinates 3 0) (coordinates 3 1) (coefficientBounds 3).1
      (coefficientBounds 3).2 (floors 3) oppositePoleLeaf opposite_pole_vertices⟩

/-- The original last primary corner keeps its actual matrix and two native rays. -/
private theorem last_matrix : matrices 2 = (⟨8, 7, 8, 9⟩ : Matrix Rational) := by
  change Last.matrix = _
  exact Last.matrix_value

/-- The original last primary corner keeps its ordered native rays. -/
private theorem last_rays : rays 2 = (⟨-1, 1⟩, ⟨-2, 0⟩) := by
  have actual := rays_original 2
  change rays 2 = references ⟨sourceFace 0, 2⟩ at actual
  rewrite [references_original, native_values, source_entry] at actual
  exact actual.trans (by decide)

/-- The midpoint lies on both original triangular faces' shared diagonal. -/
private theorem midpoint_diagonal : Grid.DiagonalPoint (Grid.vertices Box.unit) (⟨1 / 2, 1 / 2⟩ : Canonical) := by
  refine ⟨1 / 2, by decide, by decide, ?_⟩
  have first : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have last : Grid.vertices Box.unit 1 = (⟨1, 1⟩ : Canonical) := Grid.vertices_get Box.unit 1
  rewrite [first, last]
  decide

/-- The actual last-corner image has its original horizontal polynomial. -/
private theorem last_horizontal (point : Canonical) :
    (Grid.image (coordinates 2 0) (coordinates 2 1) point).x = -1 - point.im - 14 * point.re * point.im := by
  have actual := congrArg Point.x (realized 2 point)
  rewrite [last_matrix, last_rays] at actual
  apply actual.trans
  dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
    Matrix.identity, Point.Affine.affineCombination]
  ring1

/-- The same last-corner image has horizontal coordinate at most minus one. -/
private theorem last_upper (point : Canonical) (inside : Box.unit.Contains point) :
    Point.Vector.Pivot.coordinate false (Grid.image (coordinates 2 0) (coordinates 2 1) point) ≤ -(1 : Rational) := by
  change (Grid.image (coordinates 2 0) (coordinates 2 1) point).x ≤ -(1 : Rational)
  have lowerRe : (0 : Rational) ≤ point.re := inside.1
  have lowerIm : (0 : Rational) ≤ point.im := inside.2.2.1
  have product : (0 : Rational) ≤ 14 * point.re * point.im :=
    Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide) lowerRe) lowerIm
  have total : (0 : Rational) ≤ point.im + 14 * point.re * point.im :=
    (show (0 : Rational) = 0 + 0 by ring1).trans_le (Arithmetic.add_le_add_direct lowerIm product)
  rewrite [last_horizontal]
  exact (show -1 - point.im - 14 * point.re * point.im =
    -1 - (point.im + 14 * point.re * point.im) by ring1).trans_le
      ((Arithmetic.sub_le_sub_left_direct total (-1)).trans_eq (by ring1))

/-- The original last-corner midpoint selects its horizontal coordinate. -/
private theorem last_midpoint_pivot :
    Point.Vector.Pivot.axis
      (Grid.image (coordinates 2 0) (coordinates 2 1) (⟨1 / 2, 1 / 2⟩ : Canonical)) = false := by
  have value : Grid.image (coordinates 2 0) (coordinates 2 1) (⟨1 / 2, 1 / 2⟩ : Canonical) =
      (⟨-5, -(7 / 2)⟩ : Point Rational) := by
    have actual := realized 2 (⟨1 / 2, 1 / 2⟩ : Canonical)
    rewrite [last_matrix, last_rays] at actual
    exact actual.trans (by decide)
  rewrite [value]
  have selected := Point.Vector.Pivot.normSq_le_twice_selected (⟨-5, -(7 / 2)⟩ : Point Rational)
  cases axis : Point.Vector.Pivot.axis (⟨-5, -(7 / 2)⟩ : Point Rational) with
  | false => rfl
  | true =>
      rewrite [axis] at selected
      change ((-5 : Rational) ^ 2 + (-(7 / 2) : Rational) ^ 2 ≤ 2 * (-(7 / 2) : Rational) ^ 2) at selected
      exact ((by decide : ¬((-5 : Rational) ^ 2 + (-(7 / 2) : Rational) ^ 2 ≤
        2 * (-(7 / 2) : Rational) ^ 2)) selected).elim

/-- The last primary corner's original fixed floor is paid by its horizontal magnitude. -/
private theorem last_floor : floors 2 ≤ (1 : Rational) ^ 2 := by
  have original := Grid.Matrix.Corner.fixedFloor_le_half_affineNormSqFloor
    (matrices 2) (rays 2).1 (rays 2).2 (determinant_positive 2) (rays_noncollinear 2)
  rewrite [← floor_original 2 (by decide) (by decide)] at original
  have chord : Point.Vector.affineNormSqFloor (rays 2).1 (rays 2).2 / 2 ≤ (1 : Rational) ^ 2 := by
    rewrite [last_rays, Point.Vector.affineNormSqFloor_value]
    decide
  exact original.trans chord

/-- Construct the original last corner's scans around the genuine diagonal midpoint. -/
private def lastDirect : Grid.LeafData (coordinates 2 0) (coordinates 2 1) Box.unit (1 ^ 2) :=
  Grid.ofCoordinateUpperCenter (coordinates 2 0) (coordinates 2 1) Box.unit false 1 (by decide)
    (⟨1 / 2, 1 / 2⟩ : Canonical) midpoint_diagonal last_midpoint_pivot last_upper

/-- Retain the last corner's direct paths and scans with its original fixed floor. -/
private def lastLeaf : Grid.LeafData (coordinates 2 0) (coordinates 2 1) Box.unit (floors 2) := by
  let original := lastDirect
  refine ⟨original.vertices, original.originalPaths, original.originalComparisons, original.centers, ?_⟩
  obtain ⟨inside, unit, realization, endpoints, opposite, centers, floor, products⟩ := original.law
  exact ⟨inside, unit, realization, endpoints, opposite, centers, fun face => last_floor.trans (floor face), products⟩

/-- The retained last-corner leaf uses the original unit-box vertices. -/
private theorem last_vertices : lastLeaf.vertices = Grid.vertices Box.unit := by
  change lastDirect.vertices = Grid.vertices Box.unit
  exact Grid.ofCoordinateUpperCenter_vertices (coordinates 2 0) (coordinates 2 1) Box.unit false 1 (by decide)
    (⟨1 / 2, 1 / 2⟩ : Canonical) midpoint_diagonal last_midpoint_pivot last_upper

/-- Adopt the last primary corner's direct leaf and original coefficient caches. -/
private def lastPrepared : Preparation 2 (floors 2) :=
  ⟨Grid.ofSingleLeaf Box.unit (coordinates 2 0) (coordinates 2 1) (coefficientBounds 2).1
      (coefficientBounds 2).2 (floors 2) lastLeaf,
    Grid.ofSingleLeaf_vertices Box.unit (coordinates 2 0) (coordinates 2 1) (coefficientBounds 2).1
      (coefficientBounds 2).2 (floors 2) lastLeaf last_vertices⟩

/-- Select the original first equatorial occurrence of each opposite face. -/
private def imageFirstIndex (quarter : Quadrant) : Fin 12 :=
  ⟨4 + 2 * quarter.val, by have bound := quarter.isLt; omega0⟩

/-- Each selected index retains its actual original face and corner position. -/
private theorem image_first_corner : ∀ quarter : Quadrant,
    corners (imageFirstIndex quarter) = (⟨imageFace quarter, 1⟩ : Corner Octahedron.owner) := by decide

/-- Every opposite face belongs to the original image hemisphere. -/
private theorem image_face_not_source : ∀ quarter : Quadrant, ¬(imageFace quarter).val < 4 := by decide

/-- These four original corner families have the same two native reference rays. -/
private theorem image_first_rays (quarter : Quadrant) :
    rays (imageFirstIndex quarter) = (⟨-2, 0⟩, ⟨-1, -1⟩) := by
  have actual := rays_original (imageFirstIndex quarter)
  rewrite [image_first_corner, references_original, native_values, image_entry] at actual
  exact actual.trans (by decide +revert)

/-- Both retained matrix actions are the actual physical endpoint pair for the same opposite corner. -/
private theorem image_first_actions (quarter : Quadrant) :
    (transform (matrices (imageFirstIndex quarter)) (rays (imageFirstIndex quarter)).1,
      transform (matrices (imageFirstIndex quarter)) (rays (imageFirstIndex quarter)).2) =
      (Point.Vector.scale (CommonTime.clearing (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 1)
        ⟨-16, 16⟩, ⟨-1, -1⟩) := by
  have actions := Matrices.retained_actions (corners (imageFirstIndex quarter))
  rewrite [← matrix_original (imageFirstIndex quarter), ← rays_original (imageFirstIndex quarter)] at actions
  have actual :
      (transform (matrices (imageFirstIndex quarter)) (rays (imageFirstIndex quarter)).1,
        transform (matrices (imageFirstIndex quarter)) (rays (imageFirstIndex quarter)).2) =
        physical (corners (imageFirstIndex quarter)) := by
    apply Prod.ext
    · exact actions.1
    · exact actions.2
  rewrite [image_first_corner, physical_value, ite_eq_right (image_face_not_source quarter)] at actual
  exact actual

/-- A convex interpolation preserves a common upper bound on both endpoints. -/
private theorem convex_upper (first last ceiling time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (firstBound : first ≤ ceiling) (lastBound : last ≤ ceiling) :
    (1 - time) * first + time * last ≤ ceiling := by
  have complement := Arithmetic.sub_nonneg_direct upper
  have firstPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound complement
  have lastPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound lower
  exact (Arithmetic.add_le_add_direct firstPaid lastPaid).trans_eq (by ring1)

/-- The original interpolation reads the convex combination of its four retained endpoint actions. -/
private theorem image_first_reading (quarter : Quadrant) (point : Canonical) :
    (Grid.image (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1) point).x =
      (1 - point.re) * ((1 - point.im) * (-2) + point.im * (-1)) +
        point.re * ((1 - point.im) *
          (-16 * CommonTime.clearing (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 1) +
          point.im * (-1)) := by
  let matrix := matrices (imageFirstIndex quarter)
  let left := (rays (imageFirstIndex quarter)).1
  let right := (rays (imageFirstIndex quarter)).2
  have linear : (transform (Matrix.identityInterpolation matrix point.re)
      (Point.Affine.affineCombination (1 - point.im) left point.im right)).x =
      (1 - point.re) * ((1 - point.im) * left.x + point.im * right.x) +
        point.re * ((1 - point.im) * (transform matrix left).x + point.im * (transform matrix right).x) := by
    dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
      Matrix.identity, Point.Affine.affineCombination]
    ring1
  have actual := (congrArg Point.x (realized (imageFirstIndex quarter) point)).trans linear
  dsimp only [matrix, left, right] at actual
  rewrite [image_first_rays quarter] at actual
  have actions := image_first_actions quarter
  rewrite [image_first_rays quarter] at actions
  have first := congrArg (fun pair : Point Rational × Point Rational => pair.1.x) actions
  have last := congrArg (fun pair : Point Rational × Point Rational => pair.2.x) actions
  dsimp only [Point.Vector.scale] at first last
  rewrite [first, last] at actual
  exact actual.trans (by ring1)

/-- The actual common-time clearing keeps every horizontal interpolation below minus one half. -/
private theorem image_first_upper (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    Point.Vector.Pivot.coordinate false
      (Grid.image (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1) point) ≤
        -((1 : Rational) / 2) := by
  change (Grid.image (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1) point).x ≤ _
  have lowerRe : (0 : Rational) ≤ point.re := (show (0 : Rational) = Box.unit.xLower by decide).trans_le inside.1
  have upperRe : point.re ≤ (1 : Rational) := inside.2.1.trans_eq (by decide)
  have lowerIm : (0 : Rational) ≤ point.im := (show (0 : Rational) = Box.unit.yLower by decide).trans_le inside.2.2.1
  have upperIm : point.im ≤ (1 : Rational) := inside.2.2.2.trans_eq (by decide)
  have clearing := CommonTime.clearing_floor (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 1
    ⟨by decide, by decide⟩
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct clearing (by decide : (0 : Rational) ≤ 16)
  have endpoint : -16 * CommonTime.clearing (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 1 ≤
      -((1 : Rational) / 2) := by
    have negated := Arithmetic.neg_le_neg_direct paid
    exact (show -16 * CommonTime.clearing (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 1 =
      -(16 * CommonTime.clearing (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 1) by ring1).trans_le
      (negated.trans_eq (by decide))
  have native := convex_upper (-2) (-1) (-(1 / 2)) point.im lowerIm upperIm (by decide) (by decide)
  have physical := convex_upper _ (-1) (-(1 / 2)) point.im lowerIm upperIm endpoint (by decide)
  rewrite [image_first_reading]
  exact convex_upper _ _ (-(1 / 2)) point.re lowerRe upperRe native physical

/-- The original initial ray selects its horizontal coordinate by its strict square dominance. -/
private theorem image_first_pivot (quarter : Quadrant) :
    Point.Vector.Pivot.axis
      (Grid.image (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1)
        (Grid.vertices Box.unit 0)) = false := by
  have origin : Grid.vertices Box.unit 0 = (⟨0, 0⟩ : Canonical) := Grid.vertices_get Box.unit 0
  have value : Grid.image (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1)
      (⟨0, 0⟩ : Canonical) = (⟨-2, 0⟩ : Point Rational) := by
    have actual := Grid.Matrix.Corner.bottom (realized (imageFirstIndex quarter)) 0
    rewrite [Matrix.identityInterpolation_zero, Point.Vector.transform_identity, image_first_rays] at actual
    exact actual
  rewrite [origin, value]
  have selected := Point.Vector.Pivot.normSq_le_twice_selected (⟨-2, 0⟩ : Point Rational)
  cases axis : Point.Vector.Pivot.axis (⟨-2, 0⟩ : Point Rational) with
  | false => rfl
  | true =>
      rewrite [axis] at selected
      change ((-2 : Rational) ^ 2 + 0 ^ 2 ≤ 2 * 0 ^ 2) at selected
      exact ((by decide : ¬((-2 : Rational) ^ 2 + 0 ^ 2 ≤ 2 * 0 ^ 2)) selected).elim

/-- The original fixed-ray floor is below the direct horizontal square floor. -/
private theorem image_first_floor (quarter : Quadrant) :
    floors (imageFirstIndex quarter) ≤ ((1 : Rational) / 2) ^ 2 := by
  have notPole : (imageFirstIndex quarter).val ≠ 0 := by
    dsimp only [imageFirstIndex]
    omega0
  have notFirst : (imageFirstIndex quarter).val ≠ 1 := by
    dsimp only [imageFirstIndex]
    omega0
  have original := Grid.Matrix.Corner.fixedFloor_le_half_affineNormSqFloor
    (matrices (imageFirstIndex quarter)) (rays (imageFirstIndex quarter)).1 (rays (imageFirstIndex quarter)).2
    (determinant_positive (imageFirstIndex quarter)) (rays_noncollinear (imageFirstIndex quarter))
  rewrite [← floor_original (imageFirstIndex quarter) notPole notFirst] at original
  have chord : Point.Vector.affineNormSqFloor (rays (imageFirstIndex quarter)).1
      (rays (imageFirstIndex quarter)).2 / 2 ≤ ((1 : Rational) / 2) ^ 2 := by
    rewrite [image_first_rays quarter, Point.Vector.affineNormSqFloor_value]
    decide
  exact original.trans chord

/-- The actual negative horizontal bound constructs the four original whole-box path and scan banks. -/
private def imageFirstDirect (quarter : Quadrant) :
    Grid.LeafData (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1)
      Box.unit (((1 : Rational) / 2) ^ 2) :=
  Grid.ofCoordinateUpper (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1)
    Box.unit false (1 / 2) (by decide) (image_first_pivot quarter) (image_first_upper quarter)

/-- Retain the same original path, scan and center banks at the original fixed-ray floor. -/
private def imageFirstLeaf (quarter : Quadrant) :
    Grid.LeafData (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1)
      Box.unit (floors (imageFirstIndex quarter)) := by
  let original := imageFirstDirect quarter
  refine ⟨original.vertices, original.originalPaths, original.originalComparisons, original.centers, ?_⟩
  obtain ⟨inside, unit, realization, endpoints, opposite, centers, floor, products⟩ := original.law
  exact ⟨inside, unit, realization, endpoints, opposite, centers,
    fun face => (image_first_floor quarter).trans (floor face), products⟩

/-- Each original horizontal leaf retains its canonical unit-box vertices. -/
private theorem image_first_vertices (quarter : Quadrant) :
    (imageFirstLeaf quarter).vertices = Grid.vertices Box.unit := by
  change (imageFirstDirect quarter).vertices = Grid.vertices Box.unit
  exact Grid.ofCoordinateUpper_vertices (coordinates (imageFirstIndex quarter) 0)
    (coordinates (imageFirstIndex quarter) 1) Box.unit false (1 / 2) (by decide)
    (image_first_pivot quarter) (image_first_upper quarter)

/-- Adopt each direct horizontal leaf with its original floor and retained coefficient caches. -/
private def imageFirstPrepared (quarter : Quadrant) :
    Preparation (imageFirstIndex quarter) (floors (imageFirstIndex quarter)) :=
  ⟨Grid.ofSingleLeaf Box.unit (coordinates (imageFirstIndex quarter) 0) (coordinates (imageFirstIndex quarter) 1)
      (coefficientBounds (imageFirstIndex quarter)).1 (coefficientBounds (imageFirstIndex quarter)).2
      (floors (imageFirstIndex quarter)) (imageFirstLeaf quarter),
    Grid.ofSingleLeaf_vertices Box.unit (coordinates (imageFirstIndex quarter) 0)
      (coordinates (imageFirstIndex quarter) 1) (coefficientBounds (imageFirstIndex quarter)).1
      (coefficientBounds (imageFirstIndex quarter)).2 (floors (imageFirstIndex quarter))
      (imageFirstLeaf quarter) (image_first_vertices quarter)⟩


/-- Select the original second equatorial occurrence of each opposite face. -/
private def imageSecondIndex (quarter : Quadrant) : Fin 12 :=
  ⟨5 + 2 * quarter.val, by have bound := quarter.isLt; omega0⟩

/-- Each selected family is the actual second image corner of its face. -/
private theorem image_second_corner : ∀ quarter : Quadrant,
    corners (imageSecondIndex quarter) = (⟨imageFace quarter, 2⟩ : Corner Octahedron.owner) := by decide

/-- The four original second image corners share these ordered native rays. -/
private theorem image_second_rays (quarter : Quadrant) :
    rays (imageSecondIndex quarter) = (⟨1, -1⟩, ⟨2, 0⟩) := by
  have actual := rays_original (imageSecondIndex quarter)
  rewrite [image_second_corner, references_original, native_values, image_entry] at actual
  exact actual.trans (by decide +revert)

/-- The original parameter-zero clearing of this image face. -/
private def imageSecondClearing (quarter : Quadrant) : Rational :=
  CommonTime.clearing (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 0

/-- The retained clearing is strictly positive. -/
private theorem image_second_clearing_positive (quarter : Quadrant) : 0 < imageSecondClearing quarter := by
  have floor := CommonTime.clearing_floor (Quadrant.reflected (Cells.quadrant (imageFace quarter))) 0
    ⟨by decide, by decide⟩
  exact (by decide : (0 : Rational) < (1 / 2) / 16).trans_le floor

/-- The matrix acts on both original rays by the same physical endpoint pair. -/
private theorem image_second_actions (quarter : Quadrant) :
    (transform (matrices (imageSecondIndex quarter)) (rays (imageSecondIndex quarter)).1,
      transform (matrices (imageSecondIndex quarter)) (rays (imageSecondIndex quarter)).2) =
      (⟨1, -1⟩, Point.Vector.scale (imageSecondClearing quarter) ⟨2, 2⟩) := by
  have actions := Matrices.retained_actions (corners (imageSecondIndex quarter))
  rewrite [← matrix_original (imageSecondIndex quarter), ← rays_original (imageSecondIndex quarter)] at actions
  have actual :
      (transform (matrices (imageSecondIndex quarter)) (rays (imageSecondIndex quarter)).1,
        transform (matrices (imageSecondIndex quarter)) (rays (imageSecondIndex quarter)).2) =
        physical (corners (imageSecondIndex quarter)) := by
    apply Prod.ext
    · exact actions.1
    · exact actions.2
  rewrite [image_second_corner, physical_value, ite_eq_right (image_face_not_source quarter)] at actual
  exact actual

/-- The actual retained matrix determinant is twice its own endpoint clearing. -/
private theorem image_second_determinant (quarter : Quadrant) :
    (matrices (imageSecondIndex quarter)).determinant = 2 * imageSecondClearing quarter := by
  have actual := Point.Vector.transform_determinant (matrices (imageSecondIndex quarter))
    (rays (imageSecondIndex quarter)).1 (rays (imageSecondIndex quarter)).2
  have actions := image_second_actions quarter
  have first := congrArg Prod.fst actions
  have last := congrArg Prod.snd actions
  dsimp only at first last
  rewrite [first, last, image_second_rays quarter, Matrices.determinant_value,
    Matrices.determinant_value] at actual
  dsimp only [Point.Vector.scale] at actual
  apply Fraction.Field.mul_right_cancel_of_ne (c := (2 : Rational)) (by decide)
  calc
    (matrices (imageSecondIndex quarter)).determinant * 2 =
        (matrices (imageSecondIndex quarter)).determinant * (1 * 0 - (-1) * 2) := by ring1
    _ = 1 * (imageSecondClearing quarter * 2) - (-1) * (imageSecondClearing quarter * 2) := actual.symm
    _ = (2 * imageSecondClearing quarter) * 2 := by ring1

/-- All points read the same original interpolation of the four retained endpoint vectors. -/
private theorem image_second_value (quarter : Quadrant) (point : Canonical) :
    Grid.image (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1) point =
      Point.Affine.affineCombination (1 - point.re)
        (Point.Affine.affineCombination (1 - point.im) (⟨1, -1⟩ : Point Rational) point.im ⟨2, 0⟩)
        point.re (Point.Affine.affineCombination (1 - point.im) ⟨1, -1⟩ point.im
          (Point.Vector.scale (imageSecondClearing quarter) ⟨2, 2⟩)) := by
  let matrix := matrices (imageSecondIndex quarter)
  let left := (rays (imageSecondIndex quarter)).1
  let right := (rays (imageSecondIndex quarter)).2
  have linear : transform (Matrix.identityInterpolation matrix point.re)
      (Point.Affine.affineCombination (1 - point.im) left point.im right) =
      Point.Affine.affineCombination (1 - point.re)
        (Point.Affine.affineCombination (1 - point.im) left point.im right) point.re
        (Point.Affine.affineCombination (1 - point.im) (transform matrix left) point.im
          (transform matrix right)) := by
    apply Point.ext <;> dsimp only [transform, Matrix.identityInterpolation, Matrix.add, Matrix.scalarScale,
      Matrix.identity, Point.Affine.affineCombination] <;> ring1
  have actual := (realized (imageSecondIndex quarter) point).trans linear
  dsimp only [matrix, left, right] at actual
  have actions := image_second_actions quarter
  have first := congrArg Prod.fst actions
  have last := congrArg Prod.snd actions
  dsimp only at first last
  rewrite [first, last, image_second_rays quarter] at actual
  exact actual

/-- A convex interpolation preserves a common lower bound on both endpoints. -/
private theorem convex_lower (first last floor time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) (firstBound : floor ≤ first) (lastBound : floor ≤ last) :
    floor ≤ (1 - time) * first + time * last := by
  have complement := Arithmetic.sub_nonneg_direct upper
  have firstPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct firstBound complement
  have lastPaid := Arithmetic.mul_le_mul_of_nonneg_left_direct lastBound lower
  exact (show floor = (1 - time) * floor + time * floor by ring1).trans_le
    (Arithmetic.add_le_add_direct firstPaid lastPaid)

/-- The retained endpoint clearing supplies the common positive horizontal margin. -/
private def imageSecondMargin (quarter : Quadrant) : Rational :=
  min 1 (2 * imageSecondClearing quarter)

/-- The retained horizontal margin is positive. -/
private theorem image_second_margin_positive (quarter : Quadrant) : 0 < imageSecondMargin quarter := by
  exact Basic.lt_min (by decide) (Arithmetic.mul_pos_direct (by decide) (image_second_clearing_positive quarter))

/-- Every actual image point has horizontal coordinate at least the common endpoint margin. -/
private theorem image_second_lower (quarter : Quadrant) (point : Canonical) (inside : Box.unit.Contains point) :
    imageSecondMargin quarter ≤ Point.Vector.Pivot.coordinate false
      (Grid.image (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1) point) := by
  change imageSecondMargin quarter ≤
    (Grid.image (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1) point).x
  have lowerRe : (0 : Rational) ≤ point.re := inside.1
  have upperRe : point.re ≤ (1 : Rational) := inside.2.1
  have lowerIm : (0 : Rational) ≤ point.im := inside.2.2.1
  have upperIm : point.im ≤ (1 : Rational) := inside.2.2.2
  have m1 : imageSecondMargin quarter ≤ 1 := Basic.min_le_left _ _
  have m2 : imageSecondMargin quarter ≤ 2 := m1.trans (by decide)
  have mc : imageSecondMargin quarter ≤ 2 * imageSecondClearing quarter := Basic.min_le_right _ _
  have native := convex_lower 1 2 (imageSecondMargin quarter) point.im lowerIm upperIm m1 m2
  have physical := convex_lower 1 (2 * imageSecondClearing quarter) (imageSecondMargin quarter)
    point.im lowerIm upperIm m1 mc
  have total := convex_lower _ _ (imageSecondMargin quarter) point.re lowerRe upperRe native physical
  rewrite [image_second_value]
  dsimp only [Point.Affine.affineCombination, Point.Vector.scale]
  exact total.trans_eq (by ring1)

/-- The actual common diagonal midpoint has these two original image coordinates. -/
private theorem image_second_midpoint_value (quarter : Quadrant) :
    Grid.image (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1)
      (⟨1 / 2, 1 / 2⟩ : Canonical) =
      (⟨1 + imageSecondClearing quarter / 2, (imageSecondClearing quarter - 1) / 2⟩ : Point Rational) := by
  rewrite [image_second_value]
  apply Point.ext <;> dsimp only [Point.Affine.affineCombination, Point.Vector.scale] <;>
    simp only [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.one_mul]
  · have algebra : (1 - (2 : Rational)⁻¹) *
        ((1 - (2 : Rational)⁻¹) * 1 + (2 : Rational)⁻¹ * 2) +
        (2 : Rational)⁻¹ * ((1 - (2 : Rational)⁻¹) * 1 +
          (2 : Rational)⁻¹ * (imageSecondClearing quarter * 2)) =
        (1 + imageSecondClearing quarter * (2 : Rational)⁻¹) +
          (2 * (2 : Rational)⁻¹ - 1) * (2 : Rational)⁻¹ * (imageSecondClearing quarter - 1) := by ring1
    rewrite [show 2 * (2 : Rational)⁻¹ - 1 = 0 by decide] at algebra
    simpa only [zero_mul, add_zero] using algebra
  · have algebra : (1 - (2 : Rational)⁻¹) *
        ((1 - (2 : Rational)⁻¹) * (-1) + (2 : Rational)⁻¹ * 0) +
        (2 : Rational)⁻¹ * ((1 - (2 : Rational)⁻¹) * (-1) +
          (2 : Rational)⁻¹ * (imageSecondClearing quarter * 2)) =
        (imageSecondClearing quarter - 1) * (2 : Rational)⁻¹ +
          (2 * (2 : Rational)⁻¹ - 1) * (1 + imageSecondClearing quarter * (2 : Rational)⁻¹) := by ring1
    rewrite [show 2 * (2 : Rational)⁻¹ - 1 = 0 by decide] at algebra
    simpa only [zero_mul, add_zero] using algebra

/-- The original midpoint selects its horizontal coordinate strictly. -/
private theorem image_second_pivot (quarter : Quadrant) :
    Point.Vector.Pivot.axis
      (Grid.image (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1)
        (⟨1 / 2, 1 / 2⟩ : Canonical)) = false := by
  rewrite [image_second_midpoint_value]
  have clearing := image_second_clearing_positive quarter
  have positive : (0 : Rational) < 3 / 4 + 3 * imageSecondClearing quarter / 2 :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Field.div_nonneg_direct
        (Arithmetic.mul_nonneg_direct (by decide) clearing.le) (by decide))
  have difference : (0 : Rational) < (1 + imageSecondClearing quarter / 2) ^ 2 -
      ((imageSecondClearing quarter - 1) / 2) ^ 2 := by
    apply positive.trans_eq
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    have constant : (1 : Rational) - 3 * (4 : Rational)⁻¹ - ((2 : Rational)⁻¹) ^ 2 = 0 := by decide
    have linear : 2 * ((2 : Rational)⁻¹) ^ 2 - (2 : Rational)⁻¹ = 0 := by decide
    calc
      3 * (4 : Rational)⁻¹ + 3 * imageSecondClearing quarter * (2 : Rational)⁻¹ =
          (1 + imageSecondClearing quarter * (2 : Rational)⁻¹) ^ 2 -
            ((imageSecondClearing quarter - 1) * (2 : Rational)⁻¹) ^ 2 -
              ((1 - 3 * (4 : Rational)⁻¹ - ((2 : Rational)⁻¹) ^ 2) +
                imageSecondClearing quarter * (2 * ((2 : Rational)⁻¹) ^ 2 - (2 : Rational)⁻¹)) := by ring1
      _ = _ := by rewrite [constant, linear]; ring1
  have less := Arithmetic.lt_of_sub_pos_direct difference
  let vector : Point Rational := ⟨1 + imageSecondClearing quarter / 2, (imageSecondClearing quarter - 1) / 2⟩
  have selected := Point.Vector.Pivot.normSq_le_twice_selected vector
  cases axis : Point.Vector.Pivot.axis vector with
  | false => rfl
  | true =>
      rewrite [axis] at selected
      change vector.x ^ 2 + vector.y ^ 2 ≤ 2 * vector.y ^ 2 at selected
      have ordered : vector.x ^ 2 ≤ vector.y ^ 2 :=
        (show vector.x ^ 2 = vector.x ^ 2 + vector.y ^ 2 - vector.y ^ 2 by ring1).trans_le
          ((Arithmetic.sub_le_sub_right_direct selected (vector.y ^ 2)).trans_eq (by ring1))
      exact (less.2 ordered).elim

/-- The original fixed-ray floor is paid by the same retained horizontal margin. -/
private theorem image_second_floor (quarter : Quadrant) :
    floors (imageSecondIndex quarter) ≤ imageSecondMargin quarter ^ 2 := by
  have notPole : (imageSecondIndex quarter).val ≠ 0 := by dsimp only [imageSecondIndex]; omega0
  have notFirst : (imageSecondIndex quarter).val ≠ 1 := by dsimp only [imageSecondIndex]; omega0
  have plain := Grid.Matrix.Corner.fixedFloor_le_half_affineNormSqFloor
    (matrices (imageSecondIndex quarter)) (rays (imageSecondIndex quarter)).1 (rays (imageSecondIndex quarter)).2
    (determinant_positive (imageSecondIndex quarter)) (rays_noncollinear (imageSecondIndex quarter))
  have scaled := Grid.Matrix.Corner.fixedFloor_le_half_determinant_sq_mul_affineNormSqFloor
    (matrices (imageSecondIndex quarter)) (rays (imageSecondIndex quarter)).1 (rays (imageSecondIndex quarter)).2
    (determinant_positive (imageSecondIndex quarter)) (rays_noncollinear (imageSecondIndex quarter))
  rewrite [← floor_original (imageSecondIndex quarter) notPole notFirst] at plain scaled
  have chord : Point.Vector.affineNormSqFloor (rays (imageSecondIndex quarter)).1
      (rays (imageSecondIndex quarter)).2 = (2 : Rational) / 7 := by
    rewrite [image_second_rays quarter, Point.Vector.affineNormSqFloor_value]
    decide
  rewrite [chord] at plain scaled
  by_cases large : (1 : Rational) ≤ 2 * imageSecondClearing quarter
  · have margin : imageSecondMargin quarter = 1 := Basic.min_eq_left large
    rewrite [margin]
    exact plain.trans (by decide)
  · have small : 2 * imageSecondClearing quarter ≤ 1 :=
      (Basic.le_total (1 : Rational) (2 * imageSecondClearing quarter)).resolve_left large
    have margin : imageSecondMargin quarter = 2 * imageSecondClearing quarter := Basic.min_eq_right small
    rewrite [margin]
    have factor := Arithmetic.mul_le_mul_of_nonneg_left_direct (by decide : (1 / 7 : Rational) ≤ 1)
      (Arithmetic.sq_nonneg_direct (matrices (imageSecondIndex quarter)).determinant)
    have paid : (matrices (imageSecondIndex quarter)).determinant ^ 2 * ((2 : Rational) / 7) / 2 ≤
        (matrices (imageSecondIndex quarter)).determinant ^ 2 := by
      have scalar : ((2 : Rational) / 7) * (2 : Rational)⁻¹ = 1 / 7 := by decide
      have product : (matrices (imageSecondIndex quarter)).determinant ^ 2 * ((2 : Rational) / 7) / 2 =
          (matrices (imageSecondIndex quarter)).determinant ^ 2 * (1 / 7) := by
        rewrite [Fraction.Field.div_eq_mul_inv_direct]
        calc
          _ = (matrices (imageSecondIndex quarter)).determinant ^ 2 *
              (((2 : Rational) / 7) * (2 : Rational)⁻¹) := by ring1
          _ = _ := by rewrite [scalar]; rfl
      exact product.trans_le (factor.trans_eq (by ring1))
    exact (scaled.trans paid).trans_eq (congrArg (fun value : Rational => value ^ 2)
      (image_second_determinant quarter))

/-- Construct original second-image paths and scans with the actual midpoint pivot. -/
private def imageSecondDirect (quarter : Quadrant) :
    Grid.LeafData (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1)
      Box.unit (imageSecondMargin quarter ^ 2) :=
  Grid.ofCoordinateLowerCenter (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1)
    Box.unit false (imageSecondMargin quarter) (image_second_margin_positive quarter)
    (⟨1 / 2, 1 / 2⟩ : Canonical) midpoint_diagonal (image_second_pivot quarter) (image_second_lower quarter)

/-- Retain the original fixed floor with the same scans, paths and midpoint. -/
private def imageSecondLeaf (quarter : Quadrant) :
    Grid.LeafData (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1)
      Box.unit (floors (imageSecondIndex quarter)) := by
  let original := imageSecondDirect quarter
  refine ⟨original.vertices, original.originalPaths, original.originalComparisons, original.centers, ?_⟩
  obtain ⟨inside, unit, realization, endpoints, opposite, centers, floor, products⟩ := original.law
  exact ⟨inside, unit, realization, endpoints, opposite, centers,
    fun face => (image_second_floor quarter).trans (floor face), products⟩

/-- The second-image leaf retains the original canonical box vertices. -/
private theorem image_second_vertices (quarter : Quadrant) :
    (imageSecondLeaf quarter).vertices = Grid.vertices Box.unit := by
  dsimp only [imageSecondLeaf]
  exact Grid.ofCoordinateLowerCenter_vertices (coordinates (imageSecondIndex quarter) 0)
    (coordinates (imageSecondIndex quarter) 1) Box.unit false (imageSecondMargin quarter)
    (image_second_margin_positive quarter) (⟨1 / 2, 1 / 2⟩ : Canonical) midpoint_diagonal
    (image_second_pivot quarter) (image_second_lower quarter)

/-- Prepare the same original second-image family with its retained coefficients and fixed floor. -/
private def imageSecondPrepared (quarter : Quadrant) :
    Preparation (imageSecondIndex quarter) (floors (imageSecondIndex quarter)) :=
  ⟨Grid.ofSingleLeaf Box.unit (coordinates (imageSecondIndex quarter) 0) (coordinates (imageSecondIndex quarter) 1)
      (coefficientBounds (imageSecondIndex quarter)).1 (coefficientBounds (imageSecondIndex quarter)).2
      (floors (imageSecondIndex quarter)) (imageSecondLeaf quarter),
    Grid.ofSingleLeaf_vertices Box.unit (coordinates (imageSecondIndex quarter) 0)
      (coordinates (imageSecondIndex quarter) 1) (coefficientBounds (imageSecondIndex quarter)).1
      (coefficientBounds (imageSecondIndex quarter)).2 (floors (imageSecondIndex quarter))
      (imageSecondLeaf quarter) (image_second_vertices quarter)⟩

/-- Retain the original preparation, its actual filling and the canonical-vertex certificate together. -/
private def Saved (index : Fin 12) : Type _ :=
  (prepared : PreparedAt index (floors index)) × {_filled : Grid.Filled prepared // Grid.CanonicalVertices prepared}

/-- Adopt the complete old pole preparation and filling without rerunning either original factory. -/
private def poleSaved : Saved 0 := ⟨Pole.prepared.val, Pole.filled, Pole.canonical⟩

/-- Adopt the complete old first-corner preparation and filling without changing its original floor or controllers. -/
private def firstSaved : Saved 1 := ⟨First.prepared, First.filled, First.canonical⟩

/-- Fill the original last primary corner from its retained midpoint preparation. -/
private def lastSaved : Saved 2 :=
  ⟨lastPrepared.val, Grid.fill lastPrepared.val ⟨by decide, by decide⟩, lastPrepared.property⟩

/-- Fill the opposite pole once from its retained direct preparation. -/
private def oppositePoleSaved : Saved 3 :=
  ⟨oppositePolePrepared.val, Grid.fill oppositePolePrepared.val ⟨by decide, by decide⟩,
    oppositePolePrepared.property⟩

/-- Fill each original first image corner once from its retained direct preparation. -/
private def imageFirstSaved (quarter : Quadrant) : Saved (imageFirstIndex quarter) :=
  let prepared := imageFirstPrepared quarter
  ⟨prepared.val, Grid.fill prepared.val ⟨by decide, by decide⟩, prepared.property⟩

/-- Fill each original second image corner once from its retained direct preparation. -/
private def imageSecondSaved (quarter : Quadrant) : Saved (imageSecondIndex quarter) :=
  let prepared := imageSecondPrepared quarter
  ⟨prepared.val, Grid.fill prepared.val ⟨by decide, by decide⟩, prepared.property⟩

/-- Store the twelve original indexed preparations and fillings exactly once. -/
private def saved : DependentVector Saved :=
  .cons poleSaved (.cons firstSaved (.cons lastSaved (.cons oppositePoleSaved
    (.cons (imageFirstSaved 0) (.cons (imageSecondSaved 0)
      (.cons (imageFirstSaved 1) (.cons (imageSecondSaved 1)
        (.cons (imageFirstSaved 2) (.cons (imageSecondSaved 2)
          (.cons (imageFirstSaved 3) (.cons (imageSecondSaved 3) .nil)))))))))))

/-- The stored pole entry is the complete original supplied preparation and filling tuple. -/
private theorem pole_saved : saved.get 0 = poleSaved := by rfl

/-- The stored first-corner entry is the complete original supplied preparation and filling tuple. -/
private theorem first_saved : saved.get 1 = firstSaved := by rfl

/-- Each actual three-corner position is a valid primary family index. -/
public theorem position_bound : ∀ position : Fin 3, position.val < 12 := by decide

/-- The original quadrant and one of its two nonpole occurrences determine a valid opposite family index. -/
private theorem opposite_bound : ∀ quarter : Quadrant, ∀ selected : Fin 2,
    4 + 2 * quarter.val + selected.val < 12 := by decide

/-- Select one of the eight retained independently cleared opposite coefficient families. -/
public def oppositeIndex (quarter : Quadrant) (selected : Fin 2) : Fin 12 :=
  ⟨4 + 2 * quarter.val + selected.val, opposite_bound quarter selected⟩

/-- The primary family table retains the original source-face occurrence at the same cyclic position. -/
private theorem corner_primary : ∀ position : Fin 3,
    corners ⟨position.val, position_bound position⟩ =
      (⟨sourceFace 0, position⟩ : Corner Octahedron.owner) := by decide

/-- The opposite family table retains the actual original face and its distinct nonpole position. -/
private theorem corner_opposite : ∀ quarter : Quadrant, ∀ selected : Fin 2,
    corners (oppositeIndex quarter selected) =
      (⟨imageFace quarter, if selected.val = 0 then 1 else 2⟩ : Corner Octahedron.owner) := by decide

/-- Select the cached coefficient family from the actual original occurrence and its own native chart incidence. -/
@[expose] public def family (corner : Corner Octahedron.owner) : Fin 12 :=
  if corner.face.val < 4 then ⟨corner.position.val, position_bound corner.position⟩
  else if corner.position.val = 0 then 3
  else oppositeIndex (Quadrant.reflected (Cells.quadrant corner.face))
    (if corner.position.val = 1 then 0 else 1)

/-- A primary occurrence reuses its same original cyclic-position family. -/
public theorem family_primary (corner : Corner Octahedron.owner) (source : corner.face.val < 4) :
    corners (family corner) = (⟨sourceFace 0, corner.position⟩ : Corner Octahedron.owner) := by
  dsimp only [family]
  rewrite [ite_eq_left source]
  exact corner_primary _

/-- A nonpole opposite occurrence retains its complete original face and position in the family table. -/
public theorem family_opposite (corner : Corner Octahedron.owner)
    (source : ¬corner.face.val < 4) (pole : corner.position.val ≠ 0) : corners (family corner) = corner := by
  dsimp only [family]
  rewrite [ite_eq_right source, ite_eq_right pole]
  by_cases middle : corner.position.val = 1
  · rewrite [ite_eq_left middle, corner_opposite]
    exact Corner.ext (Matrices.image_face corner.face source) (Fin.ext middle).symm
  · rewrite [ite_eq_right middle, corner_opposite]
    apply Corner.ext
      (left := ⟨imageFace (Quadrant.reflected (Cells.quadrant corner.face)),
        if (1 : Fin 2).val = 0 then 1 else 2⟩) (right := corner)
      (Matrices.image_face corner.face source)
    apply Fin.ext
    change (2 : Nat) = corner.position.val
    have bounded := corner.position.isLt
    omega0

/-- Family sharing preserves the actual original cyclic corner position. -/
public theorem family_position (corner : Corner Octahedron.owner) :
    (corners (family corner)).position = corner.position := by
  by_cases source : corner.face.val < 4
  · rewrite [family_primary corner source]
    rfl
  · by_cases pole : corner.position.val = 0
    · dsimp only [family]
      rewrite [ite_eq_right source, ite_eq_left pole]
      change (0 : Fin 3) = corner.position
      exact (Fin.ext pole).symm
    · rewrite [family_opposite corner source pole]
      rfl

/-- Family sharing keeps the actual source or opposite-target native frame sign. -/
public theorem family_side (corner : Corner Octahedron.owner) :
    (Chords.entry (corners (family corner)).face).2 = (Chords.entry corner.face).2 := by
  by_cases source : corner.face.val < 4
  · rewrite [family_primary corner source]
    change (Chords.entry (sourceFace 0)).2 = (Chords.entry corner.face).2
    rewrite [native_side (sourceFace 0), native_side corner.face, ite_eq_left source,
      ite_eq_left (show (sourceFace 0).val < 4 from by decide)]
    rfl
  · by_cases pole : corner.position.val = 0
    · dsimp only [family]
      rewrite [ite_eq_right source, ite_eq_left pole]
      change (Chords.entry (imageFace 0)).2 = (Chords.entry corner.face).2
      rewrite [native_side (imageFace 0), native_side corner.face, ite_eq_right source,
        ite_eq_right (show ¬(imageFace 0).val < 4 from by decide)]
      rfl
    · rewrite [family_opposite corner source pole]
      rfl

/-- The same native frame sign and cyclic occurrence give equal actual retained reference rays. -/
private theorem references_eq (left right : Corner Octahedron.owner)
    (position : left.position = right.position) (side : (Chords.entry left.face).2 = (Chords.entry right.face).2) :
    references left = references right := by
  rewrite [references_original left, references_original right, native_values left, native_values right, position, side]
  rfl

/-- Every actual corner reads its own original native rays through the shared cached family. -/
private theorem family_rays (corner : Corner Octahedron.owner) : rays (family corner) = references corner :=
  (rays_original _).trans (references_eq _ _ (family_position corner) (family_side corner))

/-- Every actual corner reads its same original retained matrix through the shared cached family. -/
private theorem family_matrix (corner : Corner Octahedron.owner) :
    matrices (family corner) = Matrices.retained corner := by
  rewrite [matrix_original]
  by_cases source : corner.face.val < 4
  · rewrite [family_primary corner source,
      Matrices.primary_retained (⟨sourceFace 0, corner.position⟩ : Corner Octahedron.owner)
        (show (sourceFace 0).val < 4 from by decide), Matrices.primary_retained corner source]
    rfl
  · by_cases pole : corner.position.val = 0
    · dsimp only [family]
      rewrite [ite_eq_right source, ite_eq_left pole]
      change Matrices.retained (⟨imageFace 0, 0⟩ : Corner Octahedron.owner) = Matrices.retained corner
      rewrite [Matrices.pole_retained (⟨imageFace 0, 0⟩ : Corner Octahedron.owner) (by decide),
        Matrices.pole_retained corner pole]
      rfl
    · rewrite [family_opposite corner source pole]
      rfl

/-- The saved family realizes the actual original corner matrix on its own genuine native references at every point. -/
private theorem realized_at (corner : Corner Octahedron.owner) :
    Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix.Corner.Realization
      (Matrices.retained corner) (references corner).1 (references corner).2 (coordinates (family corner)) := by
  intro point
  have actual := realized (family corner) point
  rewrite [family_matrix, family_rays] at actual
  exact actual

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point.Vector (transform opposite)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid.Matrix

/-- The retained representative matrix has exactly the two adjacent original strip endpoint actions. -/
private theorem endpoint_actions (index : Fin 12) :
    transform (matrices index) (references (corners index)).1 =
      transform (Occurrences.matricesAt (corners index) 0) (references (corners index)).1 ∧
    transform (matrices index) (references (corners index)).2 =
      transform (Occurrences.matricesAt (corners index).previous 1) (references (corners index)).2 := by
  rewrite [matrix_original]
  have actual := Matrices.retained_actions (corners index)
  have images := physical_original (corners index)
  have references := references_original (corners index)
  exact ⟨actual.1.trans ((congrArg Prod.fst images).trans
      (congrArg (transform (Occurrences.matricesAt (corners index) 0)) (congrArg Prod.fst references).symm)),
    actual.2.trans ((congrArg Prod.snd images).trans
      (congrArg (transform (Occurrences.matricesAt (corners index).previous 1))
        (congrArg Prod.snd references).symm))⟩

/-- The entire bottom curve is the actual current strip's whole initial connector action. -/
private theorem bottom_point (index : Fin 12) (time : Rational) :
    Grid.image (coordinates index 0) (coordinates index 1) (⟨time, 0⟩ : Canonical) =
      transform (Matrix.identityInterpolation (Occurrences.matricesAt (corners index) 0) time)
        (Occurrences.vectorAt (corners index)) := by
  have actual := Grid.Matrix.Corner.bottom (realized index) time
  rewrite [rays_original] at actual
  apply actual.trans
  exact Matrix.identityInterpolation_action (matrices index) (Occurrences.matricesAt (corners index) 0)
    (references (corners index)).1 time (endpoint_actions index).1

/-- The entire reversed top curve is the opposite of the preceding strip's actual whole terminal connector action. -/
private theorem negative_top_point (index : Fin 12) (time : Rational) :
    Grid.image (coordinates index 0) (coordinates index 1) (⟨1 - time, 1⟩ : Canonical) =
      opposite (transform
        (Matrix.identityInterpolation (Occurrences.matricesAt (corners index).previous 1) (1 - time))
        (Occurrences.vectorAt (corners index).previous)) := by
  have actual := Grid.Matrix.Corner.top (realized index) time
  rewrite [rays_original] at actual
  apply actual.trans
  apply (Matrix.identityInterpolation_action (matrices index)
    (Occurrences.matricesAt (corners index).previous 1) (references (corners index)).2 (1 - time)
    (endpoint_actions index).2).trans
  exact Point.Vector.transform_opposite _ _

/-- The bottom curve adopts the exact original current connector edge without constructing another edge or scan. -/
private theorem bottom (index : Fin 12) (time : Rational) :
    (⟨(Grid.image (coordinates index 0) (coordinates index 1) (⟨time, 0⟩ : Canonical)).x,
      (Grid.image (coordinates index 0) (coordinates index 1) (⟨time, 0⟩ : Canonical)).y⟩ : Pair Rational 1) =
      Path.value (path (Occurrences.pathsAt (corners index)) (.boundary ⟨2, by decide⟩)) 1 time := by
  have actual := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (bottom_point index time)
  have original := Strip.connector_value (Occurrences.realizationAt (corners index))
    (Occurrences.leafInCoordinatesAt (corners index)) (Occurrences.leaf_fields (corners index)).1
    rfl rfl false time
  rewrite [(Occurrences.leaf_fields (corners index)).2.1] at original
  exact actual.trans original.symm

/-- The top curve adopts the negative exact original preceding connector edge and its original time convention. -/
private theorem negative_top (index : Fin 12) (time : Rational) :
    (⟨(Grid.image (coordinates index 0) (coordinates index 1) (⟨1 - time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates index 0) (coordinates index 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ : Pair Rational 1) =
      -Path.value (path (Occurrences.pathsAt (corners index).previous) (.boundary ⟨0, by decide⟩)) 1 time := by
  have actual := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (negative_top_point index time)
  have original := Strip.connector_value (Occurrences.realizationAt (corners index).previous)
    (Occurrences.leafInCoordinatesAt (corners index).previous) (Occurrences.leaf_fields (corners index).previous).1
    rfl rfl true time
  rewrite [(Occurrences.leaf_fields (corners index).previous).2.1] at original
  exact actual.trans (congrArg (fun value : Pair Rational 1 => -value) original.symm)

/-- Read the same cached preparation for one original corner through its proven genuine family incidence. -/
private def prepared (corner : Corner Octahedron.owner) : PreparedAt (family corner) (floors (family corner)) :=
  (saved.get (family corner)).1

/-- Read that same preparation's retained actual filling without rebuilding its grid or comparisons. -/
private def filled (corner : Corner Octahedron.owner) : Grid.Filled (prepared corner) :=
  (saved.get (family corner)).2.val

/-- Every selected original preparation retains its exact canonical vertex certificate. -/
private theorem canonical (corner : Corner Octahedron.owner) : Grid.CanonicalVertices (prepared corner) :=
  (saved.get (family corner)).2.property

/-- The complete selected preparation and filling tuple is the same saved family cache pointer. -/
private theorem retained_original (corner : Corner Octahedron.owner) :
    (⟨prepared corner, filled corner, canonical corner⟩ : Saved (family corner)) = saved.get (family corner) := rfl

/-- The actual retained corner matrix has the same two original adjacent strip endpoint actions. -/
private theorem endpoint_actions_at (corner : Corner Octahedron.owner) :
    transform (Matrices.retained corner) (references corner).1 =
      transform (Occurrences.matricesAt corner 0) (references corner).1 ∧
    transform (Matrices.retained corner) (references corner).2 =
      transform (Occurrences.matricesAt corner.previous 1) (references corner).2 := by
  have actual := Matrices.retained_actions corner
  have images := physical_original corner
  have reference := references_original corner
  exact ⟨actual.1.trans ((congrArg Prod.fst images).trans
      (congrArg (transform (Occurrences.matricesAt corner 0)) (congrArg Prod.fst reference).symm)),
    actual.2.trans ((congrArg Prod.snd images).trans
      (congrArg (transform (Occurrences.matricesAt corner.previous 1)) (congrArg Prod.snd reference).symm))⟩

/-- Every actual corner bottom is the same original current connector throughout its whole unit interval. -/
private theorem bottom_at (corner : Corner Octahedron.owner) (time : Rational) :
    (⟨(Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨time, 0⟩ : Canonical)).x,
      (Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨time, 0⟩ : Canonical)).y⟩ :
      Pair Rational 1) = Path.value (path (Occurrences.pathsAt corner) (.boundary ⟨2, by decide⟩)) 1 time := by
  have actual := Grid.Matrix.Corner.bottom (realized_at corner) time
  have actions := Matrix.identityInterpolation_action (Matrices.retained corner) (Occurrences.matricesAt corner 0)
    (references corner).1 time (endpoint_actions_at corner).1
  have point := actual.trans actions
  have original := Strip.connector_value (Occurrences.realizationAt corner) (Occurrences.leafInCoordinatesAt corner)
    (Occurrences.leaf_fields corner).1 rfl rfl false time
  rewrite [(Occurrences.leaf_fields corner).2.1] at original
  exact (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) point).trans original.symm

/-- Every reversed corner top is the negative same original preceding connector, with its true time convention. -/
private theorem negative_top_at (corner : Corner Octahedron.owner) (time : Rational) :
    (⟨(Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨1 - time, 1⟩ : Canonical)).x,
      (Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨1 - time, 1⟩ : Canonical)).y⟩ :
      Pair Rational 1) = -Path.value (path (Occurrences.pathsAt corner.previous) (.boundary ⟨0, by decide⟩))
        1 time := by
  have actual := Grid.Matrix.Corner.top (realized_at corner) time
  have actions := Matrix.identityInterpolation_action (Matrices.retained corner)
    (Occurrences.matricesAt corner.previous 1) (references corner).2 (1 - time) (endpoint_actions_at corner).2
  have point := (actual.trans actions).trans (Point.Vector.transform_opposite _ _)
  have original := Strip.connector_value (Occurrences.realizationAt corner.previous)
    (Occurrences.leafInCoordinatesAt corner.previous) (Occurrences.leaf_fields corner.previous).1 rfl rfl true time
  rewrite [(Occurrences.leaf_fields corner.previous).2.1] at original
  exact (congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1)) point).trans
    (congrArg (fun value : Pair Rational 1 => -value) original.symm)

/-- The actual left curve reads its same original native affine reference pair at every parameter. -/
private theorem left_point_at (corner : Corner Octahedron.owner) (time : Rational) :
    Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨0, time⟩ : Canonical) =
      Point.Affine.affineCombination (1 - time) (references corner).1 time (references corner).2 := by
  have actual := Grid.Matrix.Corner.left (realized_at corner) (1 - time)
  have original : (1 : Rational) - (1 - time) = time := by ring1
  rewrite [original] at actual
  exact actual

/-- The actual right curve reads the same independently derived physical endpoint pair throughout the whole interval. -/
private theorem right_point_at (corner : Corner Octahedron.owner) (time : Rational) :
    Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨1, time⟩ : Canonical) =
      Point.Affine.affineCombination (1 - time) (physical corner).1 time (physical corner).2 := by
  have linear (matrix : Matrix Rational) (left right : Point Rational) (parameter : Rational) :
      transform matrix (Point.Affine.affineCombination (1 - parameter) left parameter right) =
        Point.Affine.affineCombination (1 - parameter) (transform matrix left) parameter (transform matrix right) := by
    apply Point.ext <;> dsimp only [transform, Point.Affine.affineCombination] <;> ring1
  have actual := (Grid.Matrix.Corner.right (realized_at corner) time).trans (linear _ _ _ time)
  rewrite [(Matrices.retained_actions corner).1, (Matrices.retained_actions corner).2] at actual
  exact actual

/-- The affine point view has the same original two scalar coordinate-polynomial readings. -/
private theorem affine_pair (left right : Point Rational) (time : Rational) :
    (⟨(Point.Affine.affineCombination (1 - time) left time right).x,
      (Point.Affine.affineCombination (1 - time) left time right).y⟩ : Pair Rational 1) =
      ⟨left.x + time * (right.x - left.x), left.y + time * (right.y - left.y)⟩ := by
  apply Pair.ext <;> dsimp only [Point.Affine.affineCombination] <;> ring1

/-- The complete left side adopts the same original retained raw affine edge, without another path or scan. -/
private theorem raw_value_at (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (Readings.rawEdge (Chords.entry corner.face).2 corner.position) 1 time =
      (⟨(Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨0, time⟩ : Canonical)).x,
        (Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨0, time⟩ : Canonical)).y⟩ :
        Pair Rational 1) := by
  have point := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (left_point_at corner time)
  have actual := point.trans (affine_pair (references corner).1 (references corner).2 time)
  rewrite [references_original] at actual
  exact (Readings.raw_value_edge corner time).trans actual.symm

/-- The complete right side adopts the same independently retained physical affine edge and comparison owner. -/
private theorem physical_value_at (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (Readings.physicalEdge corner) 1 time =
      (⟨(Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨1, time⟩ : Canonical)).x,
        (Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) (⟨1, time⟩ : Canonical)).y⟩ :
        Pair Rational 1) := by
  have point := congrArg (fun vector : Point Rational => (⟨vector.x, vector.y⟩ : Pair Rational 1))
    (right_point_at corner time)
  have actual := point.trans (affine_pair (physical corner).1 (physical corner).2 time)
  exact (Readings.physical_value_edge corner time).trans actual.symm

/-- Reversing the original raw edge retains both complete coordinate polynomials at the same scalar parameter. -/
private theorem raw_reverse_value_at (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (Readings.rawEdge (Chords.entry corner.face).2 corner.position).reverse 1 time =
      Path.value (Readings.rawEdge (Chords.entry corner.face).2 corner.position) 1 time := rfl

open Purelib.Geometry.Rectangle.Partition

/-- Read one retained original family preparation for the shared side-code and boundary-slot construction. -/
private def familyPrepared (index : Fin 12) : PreparedAt index (floors index) := (saved.get index).1

/-- Read its same original filled mesh without recreating any triangulation or comparison. -/
private def familyFilled (index : Fin 12) : Grid.Filled (familyPrepared index) := (saved.get index).2.val

/-- Read the same retained family's canonical-vertex certificate. -/
private theorem familyCanonical (index : Fin 12) : Grid.CanonicalVertices (familyPrepared index) :=
  (saved.get index).2.property

/-- Materialize the genuinely missing twelve original side decompositions once before any corner callback. -/
private def decompositions : DependentVector (fun index : Fin 12 =>
    PreparedBoxPartitions.SideDecomposition (familyPrepared index).actualDepth) :=
  DependentVector.ofFn fun index => PreparedBoxPartitions.decomposeSides (familyPrepared index).actualDepth

/-- Each retained decomposition is the exact original construction at the actual saved grid depth. -/
private theorem decomposition_original (index : Fin 12) :
    decompositions.get index = PreparedBoxPartitions.decomposeSides (familyPrepared index).actualDepth := by
  dsimp only [decompositions]
  exact DependentVector.ofFn_get _ _

/-- Adopt each original ordered code bank directly from its same retained decomposition. -/
private def codes : DependentVector (fun index : Fin 12 =>
    VectorData (List (Fin (familyPrepared index).leaves.length)) 4) :=
  DependentVector.ofFn fun index => Grid.sideIndices (familyPrepared index) (decompositions.get index)

/-- Each supplied code bank is the complete original side-bank adoption of the same retained decomposition. -/
private theorem codes_original (index : Fin 12) :
    codes.get index = Grid.sideIndices (familyPrepared index) (decompositions.get index) := by
  dsimp only [codes]
  exact DependentVector.ofFn_get _ _

/-- The same retained code word is the actual original boundary-index word for every side. -/
private theorem code_original (index : Fin 12) (side : Fin 4) :
    (codes.get index) side = Grid.boundaryIndices (familyPrepared index) side := by
  rewrite [codes_original]
  exact Grid.sideIndices_original (familyPrepared index) (decompositions.get index) (decomposition_original index) side

/-- Compute actual checked boundary slots once from each same original mesh, code bank and positive-area geometry. -/
private def slots : DependentVector (fun index : Fin 12 =>
    VectorData (List (Fin (familyFilled index).realization.mesh.triangulation.boundary.length)) 4) :=
  DependentVector.ofFn fun index => Grid.boundarySlots (familyPrepared index) (familyFilled index).realization.mesh
    (familyFilled index).realization.incidence ⟨by decide, by decide⟩ (familyCanonical index)
    (codes.get index) (code_original index)

/-- Every retained slot bank is exactly the original checked lookup on its same retained mesh and code words. -/
private theorem slots_original (index : Fin 12) :
    slots.get index = Grid.boundarySlots (familyPrepared index) (familyFilled index).realization.mesh
      (familyFilled index).realization.incidence ⟨by decide, by decide⟩ (familyCanonical index)
      (codes.get index) (code_original index) := by
  dsimp only [slots]
  exact DependentVector.ofFn_get _ _

/-- Genuine original checked incidence relates every selected code to its same actual bounded boundary slot. -/
private theorem slots_selected (index : Fin 12) (side : Fin 4) :
    List.Forall₂ (fun code boundary =>
      (familyFilled index).realization.incidence.slot
        (Grid.boundaryCorner (familyPrepared index) (familyFilled index).realization.mesh code side) =
          .boundary boundary)
      ((codes.get index) side) ((slots.get index) side) := by
  have actual := Grid.boundarySlots_retained (familyPrepared index) (familyFilled index).realization.mesh
    (familyFilled index).realization.incidence ⟨by decide, by decide⟩ (familyCanonical index)
    (codes.get index) (code_original index) side
  have words := congrArg (fun banks : VectorData
      (List (Fin (familyFilled index).realization.mesh.triangulation.boundary.length)) 4 => banks side)
    (slots_original index)
  exact Eq.ndrec (motive := fun boundaries => List.Forall₂ (fun code boundary =>
    (familyFilled index).realization.incidence.slot
      (Grid.boundaryCorner (familyPrepared index) (familyFilled index).realization.mesh code side) = .boundary boundary)
    ((codes.get index) side) boundaries) actual words.symm

/-- Each original corner reads the same already retained family decomposition. -/
private def decomposition (corner : Corner Octahedron.owner) : PreparedBoxPartitions.SideDecomposition
    (prepared corner).actualDepth := decompositions.get (family corner)

/-- Each original corner reads the same already retained family side-code bank. -/
private def sideCodes (corner : Corner Octahedron.owner) : VectorData (List (Fin (prepared corner).leaves.length)) 4 :=
  codes.get (family corner)

/-- Each original corner reads the same already retained checked family boundary-slot bank. -/
private def sideSlots (corner : Corner Octahedron.owner) :
    VectorData (List (Fin (filled corner).realization.mesh.triangulation.boundary.length)) 4 :=
  slots.get (family corner)

/-- The original occurrence retains the complete same side-decomposition factory value. -/
private theorem decomposed (corner : Corner Octahedron.owner) :
    decomposition corner = PreparedBoxPartitions.decomposeSides (prepared corner).actualDepth :=
  decomposition_original _

/-- The original occurrence retains the same original adopted code-bank value. -/
private theorem side_codes_original (corner : Corner Octahedron.owner) :
    sideCodes corner = Grid.sideIndices (prepared corner) (decomposition corner) := codes_original _

/-- Every original corner retains the actual ordered code-to-boundary-slot incidence for its same saved filled mesh. -/
private theorem side_slots_selected (corner : Corner Octahedron.owner) (side : Fin 4) :
    List.Forall₂ (fun code boundary => (filled corner).realization.incidence.slot
      (Grid.boundaryCorner (prepared corner) (filled corner).realization.mesh code side) = .boundary boundary)
      (sideCodes corner side) (sideSlots corner side) := slots_selected _ _

open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)

/-- Read the same original current unit connector polynomial without constructing another path. -/
@[expose] public def initialEdge (corner : Corner Octahedron.owner) : PolynomialEdge :=
  path (Occurrences.pathsAt corner) (.boundary ⟨2, by decide⟩)

/-- Read its original complete independently computed connector comparison directly. -/
@[expose] public def initialComparison (corner : Corner Octahedron.owner) : Comparison (initialEdge corner) 1 :=
  comparison (Occurrences.comparisonsAt corner) (.boundary ⟨2, by decide⟩)

/-- Read the same original preceding terminal connector polynomial. -/
@[expose] public def previousEdge (corner : Corner Octahedron.owner) : PolynomialEdge :=
  path (Occurrences.pathsAt corner.previous) (.boundary ⟨0, by decide⟩)

/-- Read its same original complete comparison without a new scan or comparison factory. -/
@[expose] public def previousComparison (corner : Corner Octahedron.owner) : Comparison (previousEdge corner) 1 :=
  comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩)

/-- The current connector retains the original unit interval. -/
private theorem initial_unit (corner : Corner Octahedron.owner) :
    (initialEdge corner).start = 0 ∧ (initialEdge corner).stop = 1 := Occurrences.unitsAt _ _

/-- The preceding connector retains the original unit interval. -/
private theorem previous_unit (corner : Corner Octahedron.owner) :
    (previousEdge corner).start = 0 ∧ (previousEdge corner).stop = 1 := Occurrences.unitsAt _ _

/-- The current connector getter retains the exact complete original scan pointer. -/
public theorem initial_original (corner : Corner Octahedron.owner) :
    initialComparison corner = comparison (Occurrences.comparisonsAt corner) (.boundary ⟨2, by decide⟩) := rfl

/-- The preceding connector getter retains the exact complete original scan pointer. -/
public theorem previous_original (corner : Corner Octahedron.owner) :
    previousComparison corner = comparison (Occurrences.comparisonsAt corner.previous) (.boundary ⟨0, by decide⟩) := rfl

/-- The actual unit-box bottom affine parameter is the same retained coordinate pair. -/
private theorem unit_bottom (time : Rational) :
    Affine.line (Corners.sideStart Box.unit 0)
      (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time = (⟨time, 0⟩ : Canonical) := by
  apply Canonical.ext
  · change (0 : Rational) + (time * (1 - 0) - 0 * (0 - 0)) = time
    ring1
  · change (0 : Rational) + (time * (0 - 0) + 0 * (1 - 0)) = 0
    ring1

/-- The actual unit-box right affine parameter is the same retained coordinate pair. -/
private theorem unit_right (time : Rational) :
    Affine.line (Corners.sideStart Box.unit 1)
      (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time = (⟨1, time⟩ : Canonical) := by
  apply Canonical.ext
  · change (1 : Rational) + (time * (1 - 1) - 0 * (1 - 0)) = 1
    ring1
  · change (0 : Rational) + (time * (1 - 0) + 0 * (1 - 1)) = time
    ring1

/-- The actual unit-box descending top parameter retains its original reflected first coordinate. -/
private theorem unit_top (time : Rational) :
    Affine.line (Corners.sideStart Box.unit 2)
      (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time = (⟨1 - time, 1⟩ : Canonical) := by
  apply Canonical.ext
  · change (1 : Rational) + (time * (0 - 1) - 0 * (1 - 1)) = 1 - time
    ring1
  · change (1 : Rational) + (time * (1 - 1) + 0 * (0 - 1)) = 1
    ring1

/-- The raw reversal reads the original left side at its independently retained opposite convention. -/
private theorem unit_left_reverse (time : Rational) :
    Affine.line (Corners.sideStart Box.unit 3)
      (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time) =
        (⟨0, time⟩ : Canonical) := by
  apply Canonical.ext
  · change (0 : Rational) + ((1 - time) * (0 - 0) - 0 * (0 - 1)) = 0
    ring1
  · change (1 : Rational) + ((1 - time) * (0 - 1) + 0 * (0 - 0)) = time
    ring1

/-- The original current connector is the actual whole bottom of the same saved original filling. -/
private theorem bottom_value (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (initialEdge corner) 1 time =
      let point := Affine.line (Corners.sideStart Box.unit 0)
        (Corners.sideFinish Box.unit 0 - Corners.sideStart Box.unit 0) time
      let actual := Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  dsimp only
  rewrite [unit_bottom]
  exact (bottom_at corner time).symm

/-- The original physical affine comparison is the actual whole right side of the same saved filling. -/
private theorem right_value (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (Readings.physicalEdge corner) 1 time =
      let point := Affine.line (Corners.sideStart Box.unit 1)
        (Corners.sideFinish Box.unit 1 - Corners.sideStart Box.unit 1) time
      let actual := Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  dsimp only
  rewrite [unit_right]
  exact physical_value_at corner time

/-- The original raw reversal reads the actual whole left side at the exact original reversed-side convention. -/
private theorem left_value (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (Readings.rawEdge (Chords.entry corner.face).2 corner.position).reverse 1 time =
      let point := Affine.line (Corners.sideStart Box.unit 3)
        (Corners.sideFinish Box.unit 3 - Corners.sideStart Box.unit 3) (1 - time)
      let actual := Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  dsimp only
  rewrite [unit_left_reverse]
  exact (raw_reverse_value_at corner time).trans (raw_value_at corner time)
open Purelib.Geometry.Plane.Point.Vector

/-- The same saved negative previous connector is the actual whole top of the original retained corner filling. -/
private theorem top_value (corner : Corner Octahedron.owner) (time : Rational) :
    Path.value (Readings.topEdge corner) 1 time =
      let point := Affine.line (Corners.sideStart Box.unit 2)
        (Corners.sideFinish Box.unit 2 - Corners.sideStart Box.unit 2) time
      let actual := Grid.image (coordinates (family corner) 0) (coordinates (family corner) 1) point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  dsimp only
  rewrite [unit_top]
  exact (Readings.top_value_at corner time).trans (negative_top_at corner time).symm

/-- The original filled meshes derive the complete corner inventory in the same retained face order.

The four whole-side laws identify each retained homotopy with its actual
original current, physical, negative previous and raw comparisons. The
previous connector keeps its original coordinate-product certificate and
the raw descending view keeps its exact original comparison constructor.
-/
public theorem corner_inventory :
    Lifted.compose
      (Lifted.sum Reference.common.positive (fun corner => (initialComparison corner).traversal.turn)
        Reference.enumeration.faces)
      (Lifted.compose
        (Lifted.sum Reference.common.positive (fun corner => (Readings.physicalComparison corner).traversal.turn)
          Reference.enumeration.faces)
        (Lifted.sum Reference.common.positive (fun corner => (previousComparison corner).traversal.turn)
          Reference.enumeration.faces)) =
    Lifted.sum Reference.common.positive
      (fun corner => (Readings.rawComparison (entry corner.face).2 corner.position).traversal.turn)
      Reference.enumeration.faces := by
  let axes (corner : Corner Octahedron.owner) :=
    Pivot.axis ((Occurrences.retainedLeaf (Octahedron.surface.incidence.slot corner.previous)).centers
      (Quadrilateral.surface.incidence.corner (.boundary ⟨0, by decide⟩)).face)
  exact Grid.Filled.corner_sum Reference.enumeration.faces
    (fun _ => Box.unit) (fun corner => coordinates (family corner) 0)
    (fun corner => coordinates (family corner) 1)
    (fun corner => (coefficientBounds (family corner)).1)
    (fun corner => (coefficientBounds (family corner)).2)
    (fun corner => floors (family corner)) prepared filled
    (fun _ => ⟨by decide, by decide⟩) canonical
    decomposition decomposed sideCodes side_codes_original sideSlots side_slots_selected
    initialEdge Readings.physicalEdge Readings.topEdge
    (fun corner => Readings.rawEdge (entry corner.face).2 corner.position) previousEdge
    initialComparison Readings.physicalComparison Readings.topComparison
    (fun corner => Readings.rawComparison (entry corner.face).2 corner.position) previousComparison Readings.backward
    initial_unit Readings.physical_unit Readings.top_unit Readings.raw_unit previous_unit
    bottom_value right_value top_value left_value
    (fun corner => (⟨(physical corner).2.x, (physical corner).2.y⟩ : Canonical))
    (fun corner => (⟨(nativeRays corner).2.x, (nativeRays corner).2.y⟩ : Canonical))
    Readings.top_real Readings.top_imaginary Readings.top_opposite
    axes axes (fun corner => (Readings.top_products corner).1)
    (fun corner => (Readings.top_products corner).2) Readings.backward_original

end Purelib.Examples.Geometry.Sphere.Reference.Seams.ReferenceFrames.Chords.CornerInputs.Fillings
