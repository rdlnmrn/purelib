module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
public import Purelib.Geometry.Rational.Box.Refinement
public import Purelib.RationalFunctions.Multivariate.Basic
import Purelib.Geometry.Rational.Box.Hull
import Purelib.Geometry.Rational.Box.Point
import Purelib.RationalFunctions.Multivariate.Bounds.Affine
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Vector.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Checked coordinate jets on a supplied curved mesh -/

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Corner)

universe u v

variable {rootVertices rootFaces dimension vertices faces : Nat}
  {Ambient : Type u} {Observation : Fin rootFaces → Type v}
  {original : Stokes.Triangulation rootVertices rootFaces}
  {charts : Charts rootFaces Ambient Observation} {coordinate : Ambient → Fin dimension → Rational}

set_option genInjectivity false in
/-- A finite first-order program for the coordinates of the supplied curved chart.

The value is anchored to the original physical map. The two partials pay the
affine remainder on every refining parameter box, so the same program can be
used on any supplied or generated child mesh in those original coordinates.
-/
public structure Charts.CoordinateJet (charts : Charts rootFaces Ambient Observation)
    (coordinate : Ambient → Fin dimension → Rational) where
  /-- The original parameter enclosure of each supplied chart. -/
  box : Fin rootFaces → Box
  /-- The chart triangle lies in its original parameter enclosure. -/
  enclosed : ∀ face point, (charts.triangles face).Contains point → (box face).Contains ⟨point.x, point.y⟩
  /-- The evaluated ambient coordinate at the supplied parameter. -/
  value : Fin rootFaces → Fin dimension → Point Rational → Rational
  /-- The two first partials in the original parameter coordinates. -/
  derivative : Fin rootFaces → Fin dimension → Point Rational → Fin 2 → Rational
  /-- The original geometric map supplies the value at each admitted parameter. -/
  value_eq : ∀ face component point, (charts.triangles face).Contains point →
    value face component point = coordinate (charts.position face point) component
  /-- The common squared affine-remainder coefficient for each coordinate. -/
  scale : Fin rootFaces → Fin dimension → Rational
  /-- A refinement-independent bound for the original first-order remainder. -/
  affine_sq_le : ∀ face component {region : Box}, region.Refines (box face) → ∀ anchor point,
    (charts.triangles face).Contains anchor → (charts.triangles face).Contains point →
    region.Contains ⟨anchor.x, anchor.y⟩ → region.Contains ⟨point.x, point.y⟩ →
      (value face component point - value face component anchor -
        (derivative face component anchor 0 * (point.x - anchor.x) +
          derivative face component anchor 1 * (point.y - anchor.y))) ^ 2 ≤
        scale face component * region.diagonalSq ^ 2

namespace Charts.CoordinateJet

/-- Materialize each original expression with its two formal derivatives and common scale. -/
private def quotientBank (boxes : Fin rootFaces → Box)
    (expression : Fin rootFaces → Fin dimension → RationalFunction 2)
    (floor : Fin rootFaces → Fin dimension → Rational) :
    VectorData (VectorData (RationalFunction 2 × VectorData (RationalFunction 2) 2 × Rational) dimension) rootFaces :=
  vectorOfFn fun face => vectorOfFn fun component =>
    let input := expression face component
    ⟨input, vectorOfFn input.derivative, input.affineScaleUpper (boxes face) (floor face component)⟩

/-- A retained coordinate row is exactly the original quotient and its computed data. -/
private theorem quotientBank_get (boxes : Fin rootFaces → Box)
    (expression : Fin rootFaces → Fin dimension → RationalFunction 2)
    (floor : Fin rootFaces → Fin dimension → Rational) (face : Fin rootFaces) (component : Fin dimension) :
    quotientBank boxes expression floor face component =
      ⟨expression face component, vectorOfFn (expression face component).derivative,
        (expression face component).affineScaleUpper (boxes face) (floor face component)⟩ := by
  rw [quotientBank, vectorOfFn_apply, vectorOfFn_apply]

/-- Build a coordinate jet from the actual original rational quotient descriptions.

Positive denominator-square floors bind the original unreduced expressions.
The quotient rule and the existing finite affine estimate compute the
partials and their shared quadratic remainder coefficient.
-/
public def ofQuotients (boxes : Fin rootFaces → Box)
    (enclosed : ∀ face point, (charts.triangles face).Contains point → (boxes face).Contains ⟨point.x, point.y⟩)
    (expression : Fin rootFaces → Fin dimension → RationalFunction 2)
    (reading : ∀ face component point, (charts.triangles face).Contains point →
      (expression face component).eval (Point.environment point) = coordinate (charts.position face point) component)
    (floor : Fin rootFaces → Fin dimension → Rational) (positive : ∀ face component, 0 < floor face component)
    (lower : ∀ face component point, (boxes face).Contains ⟨point.x, point.y⟩ →
      floor face component ≤ (expression face component).denominator.eval (Point.environment point) ^ 2) :
    charts.CoordinateJet coordinate :=
  let bank := quotientBank boxes expression floor
  { box := boxes
    enclosed := enclosed
    value := fun face component point => (bank face component).1.eval (Point.environment point)
    derivative := fun face component point axis => ((bank face component).2.1 axis).eval (Point.environment point)
    value_eq := fun face component point inside => by
      rw [quotientBank_get]
      exact reading face component point inside
    scale := fun face component => (bank face component).2.2
    affine_sq_le := fun face component {_} refines anchor point _ _ anchorInside pointInside => by
      dsimp only [bank]
      rw [quotientBank_get]
      simp only [vectorOfFn_apply]
      exact (expression face component).affineResidual_sq_le_of_refines refines anchor point anchorInside pointInside
        (floor face component) (positive face component) (lower face component) }

/-- The retained derivative evaluates the original formal partial, at the same original parameter. -/
public theorem ofQuotients_derivative (boxes : Fin rootFaces → Box)
    (enclosed : ∀ face point, (charts.triangles face).Contains point → (boxes face).Contains ⟨point.x, point.y⟩)
    (expression : Fin rootFaces → Fin dimension → RationalFunction 2)
    (reading : ∀ face component point, (charts.triangles face).Contains point →
      (expression face component).eval (Point.environment point) = coordinate (charts.position face point) component)
    (floor : Fin rootFaces → Fin dimension → Rational) (positive : ∀ face component, 0 < floor face component)
    (lower : ∀ face component point, (boxes face).Contains ⟨point.x, point.y⟩ →
      floor face component ≤ (expression face component).denominator.eval (Point.environment point) ^ 2)
    (face : Fin rootFaces) (component : Fin dimension) (point : Point Rational) (axis : Fin 2) :
    (ofQuotients boxes enclosed expression reading floor positive lower).derivative face component point axis =
      ((expression face component).derivative axis).eval (Point.environment point) := by
  change (((quotientBank boxes expression floor face component).2.1 axis).eval (Point.environment point)) = _
  rw [quotientBank_get, vectorOfFn_apply]

end Charts.CoordinateJet

namespace Mesh

/-- Predict a child coordinate from the original chart value and derivative at the chosen anchor. -/
public def affineCoordinate (mesh : Mesh original charts vertices faces)
    (program : charts.CoordinateJet coordinate) (cell : Fin faces) (component : Fin dimension)
    (anchor point : Point Rational) : Rational :=
  let face := mesh.source cell
  program.value face component anchor +
    (program.derivative face component anchor 0 * (point.x - anchor.x) +
      program.derivative face component anchor 1 * (point.y - anchor.y))

/-- The predicted coordinate has a paid error against the actual original image of the child parameter.

Both parameters are retained in the child triangle and in the same refining
parameter box. The error coefficient depends only on the original chart.
-/
public theorem affineCoordinate_sq_le (mesh : Mesh original charts vertices faces)
    (program : charts.CoordinateJet coordinate) (cell : Fin faces) (component : Fin dimension)
    {region : Box} (refines : region.Refines (program.box (mesh.source cell))) (anchor point : Point Rational)
    (anchorChild : (mesh.triangles cell).Contains anchor) (pointChild : (mesh.triangles cell).Contains point)
    (anchorInside : region.Contains ⟨anchor.x, anchor.y⟩) (pointInside : region.Contains ⟨point.x, point.y⟩) :
    (coordinate (charts.position (mesh.source cell) point) component -
      mesh.affineCoordinate program cell component anchor point) ^ 2 ≤
      program.scale (mesh.source cell) component * region.diagonalSq ^ 2 := by
  have anchorParent := mesh.contained cell anchor anchorChild
  have pointParent := mesh.contained cell point pointChild
  have paid := program.affine_sq_le (mesh.source cell) component refines anchor point anchorParent pointParent
    anchorInside pointInside
  rw [program.value_eq _ _ _ pointParent] at paid
  exact (congrArg (fun value : Rational => value ^ 2) (by unfold affineCoordinate; ring1)).trans_le paid

/-- The two original parameter coordinates determine their squared displacement. -/
private def parameterGapSq (first last : Point Rational) : Rational :=
  (last.x - first.x) ^ 2 + (last.y - first.y) ^ 2

/-- The computed rational radius pays the affine residual from the original anchor to the child point.

The coordinatewise hull of the two original parameters always refines the
original chart box. Its squared diagonal is exactly their squared
displacement, so the caller supplies only the two child memberships.
-/
public theorem affineCoordinate_abs_le (mesh : Mesh original charts vertices faces)
    (program : charts.CoordinateJet coordinate) (cell : Fin faces) (component : Fin dimension)
    (anchor point : Point Rational) (anchorChild : (mesh.triangles cell).Contains anchor)
    (pointChild : (mesh.triangles cell).Contains point) :
    Fraction.abs (coordinate (charts.position (mesh.source cell) point) component -
      mesh.affineCoordinate program cell component anchor point) ≤
      max 1 (program.scale (mesh.source cell) component) *
        ((point.x - anchor.x) ^ 2 + (point.y - anchor.y) ^ 2) := by
  let first := Box.Point.pointBox ⟨anchor.x, anchor.y⟩
  let last := Box.Point.pointBox ⟨point.x, point.y⟩
  let region := Box.Hull.hull first last
  let parent := program.box (mesh.source cell)
  let scale := program.scale (mesh.source cell) component
  let radius := max 1 scale
  have hFirst : first.Refines parent := program.enclosed (mesh.source cell) anchor
    (mesh.contained cell anchor anchorChild)
  have hLast : last.Refines parent := program.enclosed (mesh.source cell) point
    (mesh.contained cell point pointChild)
  have anchorInside : region.Contains ⟨anchor.x, anchor.y⟩ :=
    Box.Hull.hull_contains_left (Box.Point.pointBox_contains _)
  have pointInside : region.Contains ⟨point.x, point.y⟩ :=
    Box.Hull.hull_contains_right (Box.Point.pointBox_contains _)
  have diagonal : region.diagonalSq = parameterGapSq anchor point :=
    Box.Hull.pointBoxes_diagonalSq ⟨anchor.x, anchor.y⟩ ⟨point.x, point.y⟩
  have nonnegative : 0 ≤ radius := (by decide : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  have scaleLe : scale ≤ radius ^ 2 :=
    (Basic.le_max_right _ _).trans
      ((show radius = radius * 1 from (Fraction.Field.mul_one_direct _).symm).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left 1 scale) nonnegative).trans_eq
          (by ring1)))
  have paid := mesh.affineCoordinate_sq_le program cell component (Box.Hull.refines hFirst hLast) anchor point
    anchorChild pointChild anchorInside pointInside
  change Fraction.abs _ ≤ radius * parameterGapSq anchor point
  rw [← diagonal]
  apply Arithmetic.le_of_sq_le_sq_direct (Arithmetic.mul_nonneg_direct nonnegative region.diagonalSq_nonneg)
  rw [Bounds.Abs.abs_sq_direct, Fraction.Field.mul_pow_direct]
  exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct scaleLe (Arithmetic.sq_nonneg_direct _))

/-- The retained mesh clock provides a quantitative comparison of two independent seam predictions.

The anchors can lie in different original chart triangles. The actual
paired clock identifies the target's exact original position, and each
chart pays its own squared-displacement allowance.
-/
public theorem affineCoordinate_pair_le (mesh : Mesh original charts vertices faces)
    (program : charts.CoordinateJet coordinate) (component : Fin dimension)
    (first last : Corner mesh.owner) (mates : mesh.surface.incidence.mate first = some last)
    (time : Rational) (nonnegative : 0 ≤ time) (upper : time ≤ 1)
    (firstAnchor lastAnchor : Point Rational)
    (firstChild : (mesh.triangles first.face).Contains firstAnchor)
    (lastChild : (mesh.triangles last.face).Contains lastAnchor) :
    let firstPoint := (mesh.triangles first.face).edge first.position time
    let lastPoint := (mesh.triangles last.face).edge last.position (mesh.clock first time)
    Fraction.abs
      (mesh.affineCoordinate program first.face component firstAnchor firstPoint -
        mesh.affineCoordinate program last.face component lastAnchor lastPoint) ≤
      max 1 (program.scale (mesh.source first.face) component) *
        ((firstPoint.x - firstAnchor.x) ^ 2 + (firstPoint.y - firstAnchor.y) ^ 2) +
      max 1 (program.scale (mesh.source last.face) component) *
        ((lastPoint.x - lastAnchor.x) ^ 2 + (lastPoint.y - lastAnchor.y) ^ 2) := by
  let firstPoint := (mesh.triangles first.face).edge first.position time
  let lastPoint := (mesh.triangles last.face).edge last.position (mesh.clock first time)
  let firstPrediction := mesh.affineCoordinate program first.face component firstAnchor firstPoint
  let lastPrediction := mesh.affineCoordinate program last.face component lastAnchor lastPoint
  let position := coordinate (charts.position (mesh.source first.face) firstPoint) component
  have lastTime := mesh.clock_bounds first last mates time nonnegative upper
  have same : position = coordinate (charts.position (mesh.source last.face) lastPoint) component :=
    congrArg (fun image => coordinate image component) (mesh.clock_agrees first last mates time nonnegative upper)
  have firstBound := mesh.affineCoordinate_abs_le program first.face component firstAnchor firstPoint firstChild
    ((mesh.triangles first.face).edge_contains first.position time nonnegative upper)
  have lastBound := mesh.affineCoordinate_abs_le program last.face component lastAnchor lastPoint lastChild
    ((mesh.triangles last.face).edge_contains last.position _ lastTime.1 lastTime.2)
  rw [← same] at lastBound
  change Fraction.abs (firstPrediction - lastPrediction) ≤ _
  rw [show firstPrediction - lastPrediction = -(position - firstPrediction) + (position - lastPrediction) by ring1]
  exact (Bounds.Abs.abs_add_le_direct _ _).trans
    (Arithmetic.add_le_add_direct (by rw [Bounds.Abs.abs_neg_direct]; exact firstBound) lastBound)

end Mesh

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar
