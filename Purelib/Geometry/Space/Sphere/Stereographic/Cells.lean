module

import Init.Data.Nat.Lemmas
import Purelib.Data.List.Membership

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Polynomial.Dense.Derivative
import Purelib.Polynomial.Dense.Rational.Basic
import Purelib.Polynomial.Dense.Rational.Bounds.Quotient
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Surfaces.Atlas
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Space.Sphere.Stereographic.Coverage

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries
import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Boundaries.Preparation
public import Purelib.Data.Vector.Dependent
public import Purelib.Geometry.Triangles.Metric.Sector
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Topology.Chain.PathBoundary
public import Purelib.Topology.Surface.Triangulation.Octahedron
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Surface.Triangulation.Corner
import Purelib.Geometry.Space.Face.Chart
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Geometry.Space.Sphere.Stereographic.Sector
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Data.Vector.Basic

/-!
# Original curved octahedral chart cells

The original eight face occurrences carry four primary and four opposite
closed disk sectors. The supplied boundary coefficient bank and original
chart coverage retain their parents and caches. The actual sphere positions,
tangent banks and induced density are used throughout; the independent
topological Euler count supplies no curvature or integral definition.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Space
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.Canonical

/-- The original primary hemisphere face occurrence has the same bounded quadrant index. -/
@[expose] def primaryFace (index : Quadrant) : Fin 8 :=
  ⟨index.val, Nat.lt_trans index.isLt (by decide)⟩

/-- The original opposite face retains its quadrant index after the four primary faces. -/
@[expose] def oppositeFace (index : Quadrant) : Fin 8 :=
  ⟨4 + index.val, by have bound := index.isLt; omega0⟩

/-- Read the actual closed coordinate quadrant of the same original bounded face occurrence. -/
@[expose] def quadrant (face : Fin 8) : Quadrant :=
  if face.val = 0 ∨ face.val = 4 then 0
  else if face.val = 1 ∨ face.val = 5 then 1
  else if face.val = 2 ∨ face.val = 6 then 2 else 3

/-- The same original primary face reads precisely its original quadrant index. -/
theorem quadrant_primary : ∀ index : Quadrant, quadrant (primaryFace index) = index := by decide

/-- The same original opposite face reads precisely its original quadrant index. -/
theorem quadrant_opposite : ∀ index : Quadrant, quadrant (oppositeFace index) = index := by decide

/-- Each original quadrant occurs exactly once in each retained hemisphere's eight-face sum. -/
theorem sum_quadrants (values : Quadrant → Rational) :
    Purelib.Algebra.FiniteSum.Fin.sumFin (fun face : Fin 8 => values (quadrant face)) =
      2 * Purelib.Algebra.FiniteSum.Fin.sumFin values := by
  change ((((((((0 + values 0) + values 1) + values 2) + values 3) + values 0) + values 1) +
      values 2) + values 3 : Rational) = 2 * ((((0 + values 0) + values 1) + values 2) + values 3)
  ring1

/-- The actual original face region is its corresponding closed chart-disk sector. -/
@[expose] def Contains (face : Fin 8) (point : Point Rational) : Prop := Sector.Contains (quadrant face) point

/-- Exact rational comparisons decide admission to the same original curved chart cell. -/
instance containsDecidable (face : Fin 8) (point : Point Rational) : Decidable (Contains face point) :=
  inferInstanceAs (Decidable (Sector.Contains _ _))

/-- Read the same original primary or opposite sphere position of this actual face coordinate. -/
@[expose] def position (face : Fin 8) (point : Point Rational) : Vector3 Rational :=
  if face.val < 4 then Stereographic.position point else Opposite.position point

/-- The original primary face consumes the original primary chart position. -/
theorem position_primary (index : Quadrant) (point : Point Rational) :
    position (primaryFace index) point = Stereographic.position point := by
  dsimp only [position, primaryFace]
  rewrite [ite_eq_left index.isLt]
  rfl

/-- The original opposite face consumes the original opposite chart position. -/
theorem position_opposite (index : Quadrant) (point : Point Rational) :
    position (oppositeFace index) point = Opposite.position point := by
  dsimp only [position, oppositeFace]
  have bound := index.isLt
  have upper : ¬ 4 + index.val < 4 := by omega0
  rewrite [ite_eq_right upper]
  rfl

/-- Every actual original face coordinate reads a unit ambient sphere position. -/
theorem position_unit (face : Fin 8) (point : Point Rational) : (position face point).quadrance = 1 := by
  dsimp only [position]
  split
  · exact Stereographic.position_unit point
  · exact Opposite.position_unit point

/-- Each curved cell uses the same original induced rational metric coefficient owner. -/
abbrev metric : Field := Stereographic.metric

/-- Each curved cell uses the same original retained sphere density expression. -/
abbrev density := Stereographic.density

/-- Read an actual face tangent from the selected original chart partial bank at the original coordinate point. -/
@[expose] def tangent (face : Fin 8) (point : Point Rational) (direction : Fin 2) : Vector3 Rational :=
  if face.val < 4 then Stereographic.tangent point direction else Opposite.tangent point direction

/-- The same original varying metric is induced by each selected chart's actual retained tangent bank. -/
theorem metric_induced (face : Fin 8) (point : Point Rational) :
    metric.formAt point = Face.Chart.gram (tangent face point 0) (tangent face point 1) := by
  dsimp only [tangent]
  by_cases primary : face.val < 4
  · rewrite [ite_eq_left primary, ite_eq_left primary]
    exact Stereographic.metric_induced point
  · rewrite [ite_eq_right primary, ite_eq_right primary]
    exact Opposite.metric_induced point

/-- The same original curved density expression retains its actual denominator domain on every cell. -/
theorem density_defined (point : Point Rational) : density.Defined (Point.environment point) :=
  Stereographic.density_defined point

/-- The actual original induced density is positive throughout every curved cell coordinate domain. -/
theorem density_positive (point : Point Rational) : 0 < density.eval (Point.environment point) :=
  Stereographic.density_positive point

/-- Read the supplied original rational boundary entry at its same actual original face-corner occurrence. -/
@[expose] def boundaryCurve (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner) : RationalCurve :=
  boundaries.curve (quadrant corner.face) corner.position

/-- Read an actual boundary coordinate from that same supplied curve bank and original corner occurrence. -/
@[expose] def boundaryPoint (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner)
    (parameter : Rational) : Point Rational := boundaries.point (quadrant corner.face) corner.position parameter

/-- Read the original selected sphere chart at the same retained boundary occurrence coordinate. -/
@[expose] def boundaryPosition (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner)
    (parameter : Rational) : Vector3 Rational := position corner.face (boundaryPoint boundaries corner parameter)

/-- The original boundary denominator remains nonzero, including radial chart-center endpoints. -/
theorem boundary_defined (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner) (parameter : Rational) :
    (boundaryCurve boundaries corner).denominatorAt parameter ≠ 0 :=
  boundaries.defined (quadrant corner.face) corner.position parameter

/-- Each actual stored boundary occurrence lies in its same original curved face region on the closed interval. -/
theorem boundary_contains (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    Contains corner.face (boundaryPoint boundaries corner parameter) := by
  have sides : ∀ side : Fin 3, side = 0 ∨ side = 1 ∨ side = 2 := by decide
  rcases sides corner.position with side | side | side
  · change Sector.Contains _ (boundaries.point _ corner.position parameter)
    rewrite [side]
    exact boundaries.radial_out_contains _ parameter lower upper
  · change Sector.Contains _ (boundaries.point _ corner.position parameter)
    rewrite [side]
    exact boundaries.arc_contains _ parameter lower upper
  · change Sector.Contains _ (boundaries.point _ corner.position parameter)
    rewrite [side]
    exact boundaries.radial_in_contains _ parameter lower upper

/-- Read the original coordinate vertex of a face corner as center, initial axis or terminal axis. -/
@[expose] def cornerPoint (corner : Corner Octahedron.owner) : Point Rational :=
  if corner.position.val = 0 then ⟨0, 0⟩
  else if corner.position.val = 1 then Quadrant.axis (quadrant corner.face)
  else Quadrant.axis (Quadrant.next (quadrant corner.face))

/-- The same stored boundary occurrence reads the actual coordinate vertices of its original outgoing edge. -/
theorem boundary_point_endpoints (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner) :
    boundaryPoint boundaries corner 0 = cornerPoint corner ∧
      boundaryPoint boundaries corner 1 = cornerPoint corner.next := by
  cases corner with
  | mk face side =>
      have sides : ∀ value : Fin 3, value = 0 ∨ value = 1 ∨ value = 2 := by decide
      rcases sides side with rfl | rfl | rfl
      · change boundaries.point (quadrant face) 0 0 = ⟨0, 0⟩ ∧
          boundaries.point (quadrant face) 0 1 = Quadrant.axis (quadrant face)
        exact (boundaries.radial_endpoints _).1
      · change boundaries.point (quadrant face) 1 0 = Quadrant.axis (quadrant face) ∧
          boundaries.point (quadrant face) 1 1 = Quadrant.axis (Quadrant.next (quadrant face))
        exact boundaries.arc_endpoints _
      · change boundaries.point (quadrant face) 2 0 = Quadrant.axis (Quadrant.next (quadrant face)) ∧
          boundaries.point (quadrant face) 2 1 = ⟨0, 0⟩
        exact (boundaries.radial_endpoints _).2

/-- The original six vertex labels read their two poles and four cyclic ambient equatorial axes. -/
@[expose] def vertexPosition (vertex : Fin 6) : Vector3 Rational :=
  if vertex.val = 0 then ⟨0, 0, -1⟩
  else if vertex.val = 1 then ⟨0, 0, 1⟩
  else if vertex.val = 2 then ⟨1, 0, 0⟩
  else if vertex.val = 3 then ⟨0, 1, 0⟩
  else if vertex.val = 4 then ⟨-1, 0, 0⟩ else ⟨0, -1, 0⟩

/-- The primary chart face corner has the actual ambient position of its same original global vertex label. -/
theorem primary_corner_position (index : Quadrant) (side : Fin 3) :
    position (primaryFace index) (cornerPoint ⟨primaryFace index, side⟩) =
      vertexPosition (Corner.vertex (⟨primaryFace index, side⟩ : Corner Octahedron.owner)) := by
  rewrite [position_primary, Stereographic.position_readback]
  have indices : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  have sides : ∀ value : Fin 3, value = 0 ∨ value = 1 ∨ value = 2 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;> rcases sides side with rfl | rfl | rfl <;>
    apply Vector3.ext <;> decide

/-- The opposite chart face corner has the actual ambient position of its same original global vertex label. -/
theorem opposite_corner_position (index : Quadrant) (side : Fin 3) :
    position (oppositeFace index) (cornerPoint ⟨oppositeFace index, side⟩) =
      vertexPosition (Corner.vertex (⟨oppositeFace index, side⟩ : Corner Octahedron.owner)) := by
  rewrite [position_opposite, Opposite.position_reflection, Stereographic.position_readback]
  have indices : ∀ value : Quadrant, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 := by decide
  have sides : ∀ value : Fin 3, value = 0 ∨ value = 1 ∨ value = 2 := by decide
  rcases indices index with rfl | rfl | rfl | rfl <;> rcases sides side with rfl | rfl | rfl <;>
    apply Vector3.ext <;> decide

/-- Every same original face corner reads precisely the ambient position of its retained original global vertex. -/
theorem corner_position (corner : Corner Octahedron.owner) :
    position corner.face (cornerPoint corner) = vertexPosition corner.vertex := by
  cases corner with
  | mk face side =>
      have faces : ∀ value : Fin 8, value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 ∨
          value = 4 ∨ value = 5 ∨ value = 6 ∨ value = 7 := by decide
      rcases faces face with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact primary_corner_position 0 side
      · exact primary_corner_position 1 side
      · exact primary_corner_position 2 side
      · exact primary_corner_position 3 side
      · exact opposite_corner_position 0 side
      · exact opposite_corner_position 1 side
      · exact opposite_corner_position 2 side
      · exact opposite_corner_position 3 side

/-- Each actual curved boundary occurrence has the ambient endpoints of its original retained oriented edge. -/
theorem boundary_endpoints (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner) :
    boundaryPosition boundaries corner 0 = vertexPosition corner.edge.start ∧
      boundaryPosition boundaries corner 1 = vertexPosition corner.edge.finish := by
  have endpoints := boundary_point_endpoints boundaries corner
  exact ⟨(congrArg (position corner.face) endpoints.1).trans (corner_position corner),
    (congrArg (position corner.face) endpoints.2).trans (corner_position corner.next)⟩

/-- Consecutive original boundary occurrences meet at their actual shared original ambient vertex. -/
theorem boundary_meeting (boundaries : Sector.Boundaries) (corner : Corner Octahedron.owner) :
    boundaryPosition boundaries corner 1 = boundaryPosition boundaries corner.next 0 :=
  (boundary_endpoints boundaries corner).2.trans (boundary_endpoints boundaries corner.next).1.symm

/-- Original primary adjacent radial occurrences identify the same actual curve in reversed parameter order. -/
theorem primary_radial_seam (boundaries : Sector.Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaryPosition boundaries ⟨primaryFace index, 2⟩ parameter =
      boundaryPosition boundaries ⟨primaryFace (Quadrant.next index), 0⟩ (1 - parameter) := by
  dsimp only [boundaryPosition, boundaryPoint]
  rewrite [position_primary, position_primary, quadrant_primary, quadrant_primary]
  exact congrArg Stereographic.position (boundaries.radial_seam index parameter)

/-- Original opposite adjacent radial occurrences identify the same actual curve in reversed parameter order. -/
theorem opposite_radial_seam (boundaries : Sector.Boundaries) (index : Quadrant) (parameter : Rational) :
    boundaryPosition boundaries ⟨oppositeFace index, 2⟩ parameter =
      boundaryPosition boundaries ⟨oppositeFace (Quadrant.next index), 0⟩ (1 - parameter) := by
  dsimp only [boundaryPosition, boundaryPoint]
  rewrite [position_opposite, position_opposite, quadrant_opposite, quadrant_opposite]
  exact congrArg Opposite.position (boundaries.radial_seam index parameter)

/-- The actual primary and reflected opposite face arcs identify their original equatorial positions. -/
theorem equatorial_seam (boundaries : Sector.Boundaries) (index : Quadrant) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    boundaryPosition boundaries ⟨primaryFace index, 1⟩ parameter =
      boundaryPosition boundaries ⟨oppositeFace (Quadrant.reflected index), 1⟩ (Circle.reverseQuarter parameter) := by
  dsimp only [boundaryPosition, boundaryPoint]
  rewrite [position_primary, position_opposite, quadrant_primary, quadrant_opposite]
  have bounds := Circle.reverseQuarter_bounds parameter lower upper
  have seam := boundaries.arc_equatorial_seam (Quadrant.reflected index) (Circle.reverseQuarter parameter) bounds.1
  rewrite [Quadrant.reflected_reflected, Circle.reverseQuarter_involutive parameter lower upper] at seam
  exact seam.symm

/-- Read one of the two same original internal-cell corner occurrences from the retained checked gluing cache. -/
@[expose] def seamCorner (cell : Fin Octahedron.owner.internalEdges.length) (reversed : Bool) :
    Corner Octahedron.owner := Octahedron.surface.incidence.corner (.interior cell reversed)

/-- The original internal-cell occurrence selects its actual radial or quarter-circle reversed parameter. -/
@[expose] def seamParameter (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational) : Rational :=
  if (seamCorner cell false).position.val = 1 then Circle.reverseQuarter parameter else 1 - parameter

section SeamJets

open Purelib.Data.Rat.Fraction.Order

/-- The original radial or quarter-circle seam parameter returns to its original unit time. -/
theorem seamParameter_involutive (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    seamParameter cell (seamParameter cell parameter) = parameter := by
  dsimp only [seamParameter]
  by_cases arc : (seamCorner cell false).position.val = 1
  · rewrite [ite_eq_left arc, ite_eq_left arc]
    exact Circle.reverseQuarter_involutive parameter lower upper
  · rewrite [ite_eq_right arc, ite_eq_right arc]
    ring1

/-- The signed first parameter jet of the same original radial or circular seam. -/
@[expose] def seamTangent (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational) : Rational :=
  if (seamCorner cell false).position.val = 1 then -2 / (1 + parameter) ^ 2 else -1

/-- The scalar second parameter jet of the same original radial or circular seam. -/
@[expose] def seamAcceleration (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational) : Rational :=
  if (seamCorner cell false).position.val = 1 then 4 / (1 + parameter) ^ 3 else 0

/-- The signed first jets of the same original seam compose to unit speed.

The original incidence cell selects its radial or quarter-circle clock.
On the closed unit interval each clock's two signed tangent factors compose
at the same retained source and reversed parameters.
-/
theorem seamTangent_involutive (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    seamTangent cell (seamParameter cell parameter) * seamTangent cell parameter = 1 := by
  dsimp only [seamTangent, seamParameter]
  by_cases arc : (seamCorner cell false).position.val = 1
  · simp only [ite_eq_left arc]
    exact Circle.reverseQuarter_tangent_involutive parameter lower upper
  · simp only [ite_eq_right arc]
    decide

/-- The same original seam's first and second jets have zero composed acceleration.

The radial clock has zero acceleration. The quarter-circle clock uses its
actual two rational jets and positive denominators on the closed unit
interval, with the original incidence selection unchanged.
-/
theorem seamAcceleration_involutive (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    seamAcceleration cell (seamParameter cell parameter) * seamTangent cell parameter ^ 2 +
      seamTangent cell (seamParameter cell parameter) * seamAcceleration cell parameter = 0 := by
  dsimp only [seamTangent, seamAcceleration, seamParameter]
  by_cases arc : (seamCorner cell false).position.val = 1
  · simp only [ite_eq_left arc]
    exact Circle.reverseQuarter_acceleration_involutive parameter lower upper
  · simp only [ite_eq_right arc]
    decide


/-- The actual seam parameter has strictly negative speed throughout its original unit interval. -/
theorem seamTangent_negative (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) : seamTangent cell parameter < 0 := by
  dsimp only [seamTangent]
  split
  · have square : 0 < (1 + parameter) ^ 2 :=
      (Arithmetic.mul_pos_direct (Circle.reverseQuarter_denominator parameter lower)
        (Circle.reverseQuarter_denominator parameter lower)).trans_eq (by ring1)
    rewrite [Fraction.Field.div_eq_mul_inv_direct]
    exact Arithmetic.mul_neg_of_neg_of_pos_direct (by decide)
      (Fraction.Order.Field.inv_pos_direct square)
  · decide

/-- The same original signed seam speed excludes zero without a new geometric observation. -/
theorem seamTangent_nonzero (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) : seamTangent cell parameter ≠ 0 :=
  (seamTangent_negative cell parameter lower).ne

/-- The original radial and circular seam speeds share their genuine finite squared bound. -/
theorem seamTangent_bound (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) : seamTangent cell parameter ^ 2 ≤ 4 := by
  dsimp only [seamTangent]
  split
  · exact Circle.reverseQuarter_tangent_bound parameter lower upper
  · decide

/-- The actual seam map pays its squared displacement on the same original unit interval. -/
theorem seamParameter_displacement (cell : Fin Octahedron.owner.internalEdges.length) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    (seamParameter cell first - seamParameter cell last) ^ 2 ≤ 4 * (first - last) ^ 2 := by
  dsimp only [seamParameter]
  by_cases arc : (seamCorner cell false).position.val = 1
  · rewrite [ite_eq_left arc, ite_eq_left arc]
    exact Circle.reverseQuarter_displacement_bound first last firstLower firstUpper lastLower lastUpper
  · rewrite [ite_eq_right arc, ite_eq_right arc]
    have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct (by decide : (1 : Rational) ≤ 4)
      (Arithmetic.sq_nonneg_direct (first - last))
    exact (show (1 - first - (1 - last)) ^ 2 = 1 * (first - last) ^ 2 by ring1).trans_le paid

/-- The original seam's signed tangent pays its actual second-order squared remainder. -/
theorem seamParameter_remainder (cell : Fin Octahedron.owner.internalEdges.length) (first last : Rational)
    (firstLower : 0 ≤ first) (firstUpper : first ≤ 1) (lastLower : 0 ≤ last) (lastUpper : last ≤ 1) :
    (seamParameter cell first - seamParameter cell last - seamTangent cell last * (first - last)) ^ 2 ≤
      4 * (first - last) ^ 4 := by
  dsimp only [seamParameter, seamTangent]
  by_cases arc : (seamCorner cell false).position.val = 1
  · rewrite [ite_eq_left arc, ite_eq_left arc, ite_eq_left arc]
    exact Circle.reverseQuarter_remainder_bound first last firstLower firstUpper lastLower lastUpper
  · rewrite [ite_eq_right arc, ite_eq_right arc, ite_eq_right arc]
    have fourth : 0 ≤ (first - last) ^ 4 :=
      (Arithmetic.sq_nonneg_direct ((first - last) ^ 2)).trans_eq (by ring1)
    exact (show (1 - first - (1 - last) - (-1) * (first - last)) ^ 2 = 0 by ring1).trans_le
      (Arithmetic.mul_nonneg_direct (by decide) fourth)

end SeamJets

/-- The actual original seam reversal preserves the closed unit parameter interval of its paired boundary occurrence. -/
theorem seamParameter_bounds (cell : Fin Octahedron.owner.internalEdges.length) (parameter : Rational)
    (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    0 ≤ seamParameter cell parameter ∧ seamParameter cell parameter ≤ 1 := by
  dsimp only [seamParameter]
  split
  · exact Circle.reverseQuarter_bounds parameter lower upper
  · have added := Fraction.Order.Arithmetic.add_le_add_right_direct
      (Fraction.Order.Arithmetic.neg_le_neg_direct lower) 1
    have zero : -(0 : Rational) + 1 = 1 := by ring1
    have difference : -parameter + 1 = 1 - parameter := by ring1
    rewrite [zero, difference] at added
    exact ⟨Fraction.Order.Arithmetic.sub_nonneg_direct upper, added⟩

/-- The actual original seam reversal exchanges the original endpoint parameters of its paired occurrences. -/
theorem seamParameter_endpoints (cell : Fin Octahedron.owner.internalEdges.length) :
    seamParameter cell 0 = 1 ∧ seamParameter cell 1 = 0 := by
  by_cases arc : (seamCorner cell false).position.val = 1
  · dsimp only [seamParameter]
    rewrite [ite_eq_left arc, ite_eq_left arc]
    exact Circle.reverseQuarter_endpoints
  · dsimp only [seamParameter]
    rewrite [ite_eq_right arc, ite_eq_right arc]
    constructor <;> ring1

/-- Each actual original seam parameter strictly reverses the direction of its original boundary interval. -/
theorem seamParameter_decreasing (cell : Fin Octahedron.owner.internalEdges.length) (first second : Rational)
    (firstLower : 0 ≤ first) (secondLower : 0 ≤ second) (less : first < second) :
    seamParameter cell second < seamParameter cell first := by
  by_cases arc : (seamCorner cell false).position.val = 1
  · dsimp only [seamParameter]
    rewrite [ite_eq_left arc, ite_eq_left arc]
    exact Circle.reverseQuarter_decreasing first second firstLower secondLower less
  · dsimp only [seamParameter]
    rewrite [ite_eq_right arc, ite_eq_right arc]
    have added := Fraction.Order.Arithmetic.add_lt_add_right_direct
      (Fraction.Order.Arithmetic.neg_lt_neg_direct less) 1
    have firstReading : -first + 1 = 1 - first := by ring1
    have secondReading : -second + 1 = 1 - second := by ring1
    rewrite [firstReading, secondReading] at added
    exact added

/-- Adopt a bounded twelve-position index in the original internal-edge bank using its actual retained count law. -/
@[expose] def edgeIndex (index : Fin 12) : Fin Octahedron.owner.internalEdges.length :=
  ⟨index.val, by rewrite [Octahedron.cell_counts.2]; exact index.isLt⟩

/-- Every original internal-cell pair identifies its full actual curved boundary in reversed parameter order.

The two corner occurrences are read from the original incidence cache of the
same internal edge cell. Its original radial or circle side selects the
actual reversal. The finite cases consume the actual chart curve laws and
keep both original face, corner and coefficient-bank parents.
-/
theorem seam (boundaries : Sector.Boundaries) (cell : Fin Octahedron.owner.internalEdges.length)
    (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    boundaryPosition boundaries (seamCorner cell false) parameter =
      boundaryPosition boundaries (seamCorner cell true) (seamParameter cell parameter) := by
  let index : Fin 12 := ⟨cell.val, by rewrite [← Octahedron.cell_counts.2]; exact cell.isLt⟩
  have same : edgeIndex index = cell := Fin.ext rfl
  rewrite [← same]
  generalize index = indexValue
  have positions : ∀ value : Fin 12,
      value = 0 ∨ value = 1 ∨ value = 2 ∨ value = 3 ∨ value = 4 ∨ value = 5 ∨
      value = 6 ∨ value = 7 ∨ value = 8 ∨ value = 9 ∨ value = 10 ∨ value = 11 := by decide
  have twice : 1 - (1 - parameter) = parameter := by ring1
  rcases positions indexValue with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have original := primary_radial_seam boundaries 3 (1 - parameter)
    rewrite [twice] at original
    exact original.symm
  · exact equatorial_seam boundaries 0 parameter lower upper
  · exact primary_radial_seam boundaries 0 parameter
  · exact equatorial_seam boundaries 1 parameter lower upper
  · exact primary_radial_seam boundaries 1 parameter
  · exact equatorial_seam boundaries 2 parameter lower upper
  · exact primary_radial_seam boundaries 2 parameter
  · exact equatorial_seam boundaries 3 parameter lower upper
  · have original := opposite_radial_seam boundaries 3 (1 - parameter)
    rewrite [twice] at original
    exact original.symm
  · exact opposite_radial_seam boundaries 0 parameter
  · exact opposite_radial_seam boundaries 1 parameter
  · exact opposite_radial_seam boundaries 2 parameter

/-- The same original paired boundary meets with the first occurrence at its genuinely reversed time. -/
theorem seam_reversed (boundaries : Sector.Boundaries) (cell : Fin Octahedron.owner.internalEdges.length)
    (parameter : Rational) (lower : 0 ≤ parameter) (upper : parameter ≤ 1) :
    boundaryPosition boundaries (seamCorner cell false) (seamParameter cell parameter) =
      boundaryPosition boundaries (seamCorner cell true) parameter := by
  have bounds := seamParameter_bounds cell parameter lower upper
  have meeting := seam boundaries cell (seamParameter cell parameter) bounds.1 bounds.2
  rewrite [seamParameter_involutive cell parameter lower upper] at meeting
  exact meeting

/-- Distinct original primary cells meet only at their actual shared radial boundary coordinates. -/
theorem primary_intersection (first second : Quadrant) (different : first ≠ second)
    (firstPoint secondPoint : Point Rational)
    (firstContains : Contains (primaryFace first) firstPoint)
    (secondContains : Contains (primaryFace second) secondPoint)
    (same : position (primaryFace first) firstPoint = position (primaryFace second) secondPoint) :
    firstPoint = secondPoint ∧ Sector.OnBoundary first firstPoint ∧ Sector.OnBoundary second secondPoint := by
  rewrite [position_primary, position_primary] at same
  have points : firstPoint = secondPoint := (Stereographic.inverse_position firstPoint).symm.trans
    ((congrArg Stereographic.inverse same).trans (Stereographic.inverse_position secondPoint))
  have firstRegion : Sector.Contains first firstPoint := by
    change Sector.Contains (quadrant (primaryFace first)) firstPoint at firstContains
    rewrite [quadrant_primary] at firstContains
    exact firstContains
  have secondRegion : Sector.Contains second secondPoint := by
    change Sector.Contains (quadrant (primaryFace second)) secondPoint at secondContains
    rewrite [quadrant_primary] at secondContains
    exact secondContains
  cases points
  exact ⟨rfl, Sector.intersection_boundary first second firstPoint different firstRegion secondRegion⟩

/-- Distinct original opposite cells meet only at their actual shared radial boundary coordinates. -/
theorem opposite_intersection (first second : Quadrant) (different : first ≠ second)
    (firstPoint secondPoint : Point Rational)
    (firstContains : Contains (oppositeFace first) firstPoint)
    (secondContains : Contains (oppositeFace second) secondPoint)
    (same : position (oppositeFace first) firstPoint = position (oppositeFace second) secondPoint) :
    firstPoint = secondPoint ∧ Sector.OnBoundary first firstPoint ∧ Sector.OnBoundary second secondPoint := by
  rewrite [position_opposite, position_opposite] at same
  have points : firstPoint = secondPoint := (Opposite.inverse_position firstPoint).symm.trans
    ((congrArg Opposite.inverse same).trans (Opposite.inverse_position secondPoint))
  have firstRegion : Sector.Contains first firstPoint := by
    change Sector.Contains (quadrant (oppositeFace first)) firstPoint at firstContains
    rewrite [quadrant_opposite] at firstContains
    exact firstContains
  have secondRegion : Sector.Contains second secondPoint := by
    change Sector.Contains (quadrant (oppositeFace second)) secondPoint at secondContains
    rewrite [quadrant_opposite] at secondContains
    exact secondContains
  cases points
  exact ⟨rfl, Sector.intersection_boundary first second firstPoint different firstRegion secondRegion⟩

/-- Original lower and upper cells intersect on the actual equator with the original rational overlap relation.

The original hemisphere signs force the ambient height to zero. The actual
chart circle laws then give both original unit-radius coordinates, and the
original overlap-position and inverse laws identify their same map reading.
-/
theorem hemisphere_intersection (first second : Quadrant) (firstPoint secondPoint : Point Rational)
    (firstContains : Contains (primaryFace first) firstPoint)
    (secondContains : Contains (oppositeFace second) secondPoint)
    (same : position (primaryFace first) firstPoint = position (oppositeFace second) secondPoint) :
    radiusSquared.eval (Point.environment firstPoint) = 1 ∧
      radiusSquared.eval (Point.environment secondPoint) = 1 ∧
      Transition.map.eval firstPoint = secondPoint ∧
      Sector.OnBoundary first firstPoint ∧ Sector.OnBoundary second secondPoint := by
  rewrite [position_primary, position_opposite] at same
  have firstRegion : Sector.Contains first firstPoint := by
    change Sector.Contains (quadrant (primaryFace first)) firstPoint at firstContains
    rewrite [quadrant_primary] at firstContains
    exact firstContains
  have secondRegion : Sector.Contains second secondPoint := by
    change Sector.Contains (quadrant (oppositeFace second)) secondPoint at secondContains
    rewrite [quadrant_opposite] at secondContains
    exact secondContains
  have heights := congrArg Vector3.s same
  have lower := Sector.lower_position first firstPoint firstRegion
  have upper := Sector.upper_position second secondPoint secondRegion
  have originalUpper : 0 ≤ (Stereographic.position firstPoint).s := heights.symm ▸ upper
  have equator : (Stereographic.position firstPoint).s = 0 :=
    Fraction.Order.Basic.le_antisymm _ _ lower originalUpper
  have oppositeEquator : (Opposite.position secondPoint).s = 0 := heights.symm.trans equator
  have firstCircle := (Stereographic.circle_iff_equator firstPoint).mpr equator
  have secondCircle := (Opposite.circle_iff_equator secondPoint).mpr oppositeEquator
  have overlap : Transition.Overlap firstPoint := by
    change 0 < radiusSquared.eval (Point.environment firstPoint)
    rewrite [firstCircle]
    decide
  have agreement := (Transition.position_agreement firstPoint overlap).trans same
  have coordinates := (Opposite.inverse_position (Transition.map.eval firstPoint)).symm.trans
    ((congrArg Opposite.inverse agreement).trans (Opposite.inverse_position secondPoint))
  exact ⟨firstCircle, secondCircle, coordinates,
    ⟨firstRegion, Or.inr (Or.inr firstCircle)⟩, ⟨secondRegion, Or.inr (Or.inr secondCircle)⟩⟩

/-- The face refinement retains the original supplied chart choice, its cached point and actual position agreement. -/
@[expose] def Admits {ambient : Vector3 Rational} (chart : Stereographic.Coverage ambient) (face : Fin 8) : Prop :=
  match chart with
  | .inl point => face.val < 4 ∧ Contains face point.val ∧ position face point.val = ambient
  | .inr point => ¬ face.val < 4 ∧ Contains face point.val ∧ position face point.val = ambient

/-- A certified original face index refines the supplied chart coverage and its original coordinate and domain cache.

The original ambient vector and chart coverage are indices of this subtype.
Only the selected bounded face occurrence is additional data. Its invariant
retains the chart branch, actual closed sector and original ambient position.
-/
@[expose] def Coverage {ambient : Vector3 Rational} (chart : Stereographic.Coverage ambient) : Type :=
  { face : Fin 8 // Admits chart face }

namespace Coverage

/-- Select the original curved face while retaining the same supplied original chart coverage and cached point. -/
@[expose] def ofChart {ambient : Vector3 Rational} (chart : Stereographic.Coverage ambient) : Coverage chart :=
  match chart with
  | .inl point =>
      let selected := Sector.select point.val point.property.2.2.2
      ⟨primaryFace selected.val, selected.val.isLt, by
        change Sector.Contains (quadrant (primaryFace selected.val)) point.val
        rewrite [quadrant_primary]
        exact selected.property, by
        rewrite [position_primary]
        exact point.property.2.2.1⟩
  | .inr point =>
      let selected := Sector.select point.val point.property.2.2.2
      ⟨oppositeFace selected.val, by change ¬ 4 + selected.val.val < 4; omega0, by
        change Sector.Contains (quadrant (oppositeFace selected.val)) point.val
        rewrite [quadrant_opposite]
        exact selected.property, by
        rewrite [position_opposite]
        exact point.property.2.2.1⟩

/-- The original cached chart point belongs to its selected actual curved face region. -/
theorem contains {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient} (covered : Coverage chart) :
    Contains covered.val chart.coordinates := by
  cases chart with
  | inl point => exact covered.property.2.1
  | inr point => exact covered.property.2.1

/-- The selected curved face reads its original ambient vector at the same retained coordinate cache. -/
theorem position_eq {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient} (covered : Coverage chart) :
    position covered.val chart.coordinates = ambient := by
  cases chart with
  | inl point => exact covered.property.2.2
  | inr point => exact covered.property.2.2

end Coverage

/-- Every original ambient unit point retains an actual curved face over its supplied chart coverage. -/
@[expose] def cover (ambient : Vector3 Rational) (unit : ambient.quadrance = 1) :
    Coverage (Stereographic.cover ambient unit) := Coverage.ofChart _

end Purelib.Geometry.Space.Sphere.Stereographic.Cells

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Pole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram Field)
open Purelib.Geometry.Triangles
open Purelib.Geometry.Rational.Plane.Turn (Direction Lifted)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point.Vector (displacement opposite)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Four retained metric corners use the original outgoing and inward endpoint rays at the same tangent origin. -/
abbrev Corners (form : Gram Rational) (left right : Quadrant → Canonical) :=
  DependentVector fun quadrant : Quadrant => Metric.Corner form (⟨0, 0⟩ : Point Rational)
    ⟨(left quadrant).re, (left quadrant).im⟩ ⟨(right quadrant).re, (right quadrant).im⟩

section Radials

variable (boundaries : Sector.Boundaries)
  (radials : DependentVector fun quadrant : Quadrant =>
    Differential (boundaries.curve quadrant 0) × Differential (boundaries.curve quadrant 2))
  (left right : Quadrant → Canonical)
  (leftOriginal : ∀ quadrant, left quadrant = (radials.get quadrant).1.tangent 0)
  (rightOriginal : ∀ quadrant, right quadrant = -(radials.get quadrant).2.tangent 1)

include boundaries radials leftOriginal rightOriginal

/-- The original radial first jets read the same actual outgoing and inward pole axes, including the incoming sign. -/
theorem rays_original (quadrant : Quadrant) :
    (⟨(left quadrant).re, (left quadrant).im⟩ : Point Rational) = Quadrant.axis quadrant ∧
    (⟨(right quadrant).re, (right quadrant).im⟩ : Point Rational) = Quadrant.axis (Quadrant.next quadrant) := by
  have first := (leftOriginal quadrant).trans
    (boundaries.radial_out_tangent quadrant (radials.get quadrant).1 0)
  have last := (rightOriginal quadrant).trans
    ((congrArg (fun value : Canonical => -value)
      (boundaries.radial_in_tangent quadrant (radials.get quadrant).2 1)).trans (neg_neg _))
  constructor
  · exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) first
  · exact congrArg (fun value : Canonical => (⟨value.re, value.im⟩ : Point Rational)) last

/-- The actual two retained pole rays have determinant one in their original oriented quadrant. -/
theorem orientation (quadrant : Quadrant) :
    0 < positionDeterminant
      (displacement (⟨0, 0⟩ : Point Rational) ⟨(left quadrant).re, (left quadrant).im⟩)
      (displacement (⟨0, 0⟩ : Point Rational) ⟨(right quadrant).re, (right quadrant).im⟩) := by
  have rays := rays_original boundaries radials left right leftOriginal rightOriginal quadrant
  rewrite [rays.1, rays.2]
  have first : displacement (⟨0, 0⟩ : Point Rational) (Quadrant.axis quadrant) = Quadrant.axis quadrant := by
    apply Point.ext <;> change _ - (0 : Rational) = _ <;> ring1
  have last : displacement (⟨0, 0⟩ : Point Rational) (Quadrant.axis (Quadrant.next quadrant)) =
      Quadrant.axis (Quadrant.next quadrant) := by
    apply Point.ext <;> change _ - (0 : Rational) = _ <;> ring1
  rewrite [first, last]
  have determinant : positionDeterminant (Quadrant.axis quadrant) (Quadrant.axis (Quadrant.next quadrant)) = 1 := by
    dsimp only [positionDeterminant]
    rewrite [Purelib.Data.Rat.Fraction.mul_comm (Quadrant.axis (Quadrant.next quadrant)).x
      (Quadrant.axis quadrant).y]
    exact Quadrant.axis_determinant quadrant
  exact (by decide : (0 : Rational) < 1).trans_eq determinant.symm

variable {admitted : metric.Admitted (⟨0, 0⟩ : Point Rational)}
  (data : Field.Differential metric (⟨0, 0⟩ : Point Rational) admitted)

/-- Adopt the complete original pole corner vector, or construct only its four missing original metric corner caches.

The original boundary, radial differentials, cached endpoint rays and vertex
metric remain inputs. The missing branch uses the derived actual ray
orientation; no reference charge or common global face metric is supplied.
-/
def Corners.ofRadials (saved : Option (Corners data.form left right)) : Corners data.form left right :=
  match saved with
  | some retained => retained
  | none => DependentVector.ofFn fun quadrant =>
    Metric.Corner.ofVertices data.form ⟨0, 0⟩
      ⟨(left quadrant).re, (left quadrant).im⟩ ⟨(right quadrant).re, (right quadrant).im⟩
      (orientation boundaries radials left right leftOriginal rightOriginal quadrant)

/-- A complete supplied corner vector is returned before any missing corner factory is evaluated. -/
theorem Corners.ofRadials_some (saved : Corners data.form left right) :
    Corners.ofRadials boundaries radials left right leftOriginal rightOriginal data (some saved) = saved := by rfl

/-- The missing vector has the exact original four-corner construction on its same retained metric and rays. -/
theorem Corners.ofRadials_none :
    Corners.ofRadials boundaries radials left right leftOriginal rightOriginal data none =
      DependentVector.ofFn (fun quadrant => Metric.Corner.ofVertices data.form ⟨0, 0⟩
        ⟨(left quadrant).re, (left quadrant).im⟩ ⟨(right quadrant).re, (right quadrant).im⟩
        (orientation boundaries radials left right leftOriginal rightOriginal quadrant)) := by rfl

/-- Each original corner cache retains the actual two radial jet rays rather than a replacement reference sector. -/
theorem Corners.rays (corners : Corners data.form left right) (quadrant : Quadrant) :
    (corners.get quadrant).left = Quadrant.axis quadrant ∧
      (corners.get quadrant).right = Quadrant.axis (Quadrant.next quadrant) := by
  have original := rays_original boundaries radials left right leftOriginal rightOriginal quadrant
  constructor
  · rewrite [(corners.get quadrant).left_eq, original.1]
    apply Point.ext <;> change _ - (0 : Rational) = _ <;> ring1
  · rewrite [(corners.get quadrant).right_eq, original.2]
    apply Point.ext <;> change _ - (0 : Rational) = _ <;> ring1

omit boundaries radials leftOriginal rightOriginal in
/-- The same original north-pole link retains its exact descending chart-corner occurrence order. -/
theorem north_quadrants :
    (Octahedron.orders 0).corners.map (fun original => quadrant original.face) =
      [(0 : Quadrant), 3, 2, 1] := by decide

omit boundaries radials leftOriginal rightOriginal in
/-- Every original north-link occurrence has the same actual pole coordinate in its retained primary chart. -/
theorem north_coordinates :
    (Octahedron.orders 0).corners.map cornerPoint =
      [(⟨0, 0⟩ : Point Rational), ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] := by decide

omit boundaries radials leftOriginal rightOriginal in
/-- The original north link selects precisely its four actual primary-chart face occurrences. -/
theorem north_faces :
    (Octahedron.orders 0).corners.map (fun original => original.face) =
      [primaryFace 0, primaryFace 3, primaryFace 2, primaryFace 1] := by decide

/-- The reflected tangent rays concatenate in the original descending north link without a phase reset.

Each endpoint is read from the same retained corner cache. The whole
radial jet equations supply actual equality at the four common rays;
the path retains its original first incoming ray as both endpoints.
-/
theorem Corners.reflected_ray_path (corners : Corners data.form left right) :
    PathEndpoints
      (fun original : Corner Octahedron.owner => (corners.get (quadrant original.face)).right)
      (fun original : Corner Octahedron.owner => (corners.get (quadrant original.face)).left)
      (Octahedron.orders 0).corners (corners.get 0).right (corners.get 0).right := by
  let start := fun original : Corner Octahedron.owner => (corners.get (quadrant original.face)).right
  let finish := fun original : Corner Octahedron.owner => (corners.get (quadrant original.face)).left
  let first := Corner.ofCode Octahedron.owner 0
  let second := Corner.ofCode Octahedron.owner 9
  let third := Corner.ofCode Octahedron.owner 6
  let last := Corner.ofCode Octahedron.owner 3
  have rays := Corners.rays boundaries radials left right leftOriginal rightOriginal data corners
  have firstSecond : finish first = start second := (rays 0).1.trans (rays 3).2.symm
  have secondThird : finish second = start third := (rays 3).1.trans (rays 2).2.symm
  have thirdLast : finish third = start last := (rays 2).1.trans (rays 1).2.symm
  have closing : finish last = start first := (rays 1).1.trans (rays 0).2.symm
  have terminal : PathEndpoints start finish [last]
      (start last) (start first) :=
    .cons ((PathEndpoints.nil (finish last)).castFinish closing)
  have after : PathEndpoints start finish [third, last]
      (start third) (start first) := .cons (terminal.castStart thirdLast.symm)
  have middle : PathEndpoints start finish [second, third, last]
      (start second) (start first) := .cons (after.castStart secondThird.symm)
  have whole : PathEndpoints start finish [first, second, third, last]
      (start first) (start first) := .cons (middle.castStart firstSecond.symm)
  exact whole

/-- The original pole-sector fold has a complete full turn in the retained vertex metric parameter.

The original checked link keeps its descending occurrence order. This is
a fold of its positive interior sectors, calibrated from actual antipodal
rays; it does not assert that those positive sectors concatenate in that
order. The reflected right-to-left traversal has the separate inverse law.
-/
theorem Corners.link_turn (corners : Corners data.form left right) :
    Lifted.sum data.positive.2
      (fun original : Corner Octahedron.owner => (corners.get (quadrant original.face)).lifted data.positive)
      (Octahedron.orders 0).corners = Lifted.fullTurn data.positive.2 := by
  let reading := fun selected : Quadrant => (corners.get selected).lifted data.positive
  have nonzero : ∀ selected : Quadrant, Quadrant.axis selected ≠ (⟨0, 0⟩ : Point Rational) := by decide
  have direct (selected : Quadrant) : reading selected = Lifted.positiveTurn data.positive.2
      (data.form.direction data.positive (Quadrant.axis selected) (Quadrant.axis (Quadrant.next selected))
        (nonzero selected) (nonzero (Quadrant.next selected))) := by
    have rays := Corners.rays boundaries radials left right leftOriginal rightOriginal data corners selected
    have actual : (corners.get selected).direction =
        data.form.direction data.positive (Quadrant.axis selected) (Quadrant.axis (Quadrant.next selected))
          (nonzero selected) (nonzero (Quadrant.next selected)) := by
      apply Direction.ext
      exact congrArg Direction.normalizedPair
        ((corners.get selected).turn_eq.trans (congrArg₂ data.form.turn rays.1 rays.2))
    exact congrArg (Lifted.positiveTurn data.positive.2) actual
  have firstOpposite : Quadrant.axis 2 = opposite (Quadrant.axis 0) := by decide
  have secondOpposite : Quadrant.axis 3 = opposite (Quadrant.axis 1) := by decide
  have oppositeFirst : opposite (Quadrant.axis 0) ≠ (⟨0, 0⟩ : Point Rational) := firstOpposite ▸ nonzero 2
  have oppositeSecond : opposite (Quadrant.axis 1) ≠ (⟨0, 0⟩ : Point Rational) := secondOpposite ▸ nonzero 3
  have calibrated := data.form.positiveTurn_antipodal data.positive (Quadrant.axis 0) (Quadrant.axis 1)
    (nonzero 0) (nonzero 1) oppositeFirst oppositeSecond (by decide)
  have natural : Lifted.sum data.positive.2 reading [(0 : Quadrant), 1, 2, 3] =
      Lifted.fullTurn data.positive.2 := by
    change Lifted.compose (reading 0) (Lifted.compose (reading 1)
      (Lifted.compose (reading 2) (Lifted.compose (reading 3) (Lifted.zero data.positive.2)))) = _
    rewrite [Lifted.compose_zero, ← Lifted.compose_assoc]
    rewrite [direct 0, direct 1, direct 2, direct 3]
    exact calibrated
  have arranged : Lifted.sum data.positive.2 reading [(0 : Quadrant), 3, 2, 1] =
      Lifted.sum data.positive.2 reading [(0 : Quadrant), 1, 2, 3] := by
    change Lifted.compose (reading 0) (Lifted.sum data.positive.2 reading ([(1 : Quadrant), 2, 3].reverse)) = _
    rewrite [Lifted.sum_reverse]
    rfl
  have mapped := Lifted.sum_map data.positive.2 reading
    (fun original => quadrant original.face) (Octahedron.orders 0).corners
  exact mapped.symm.trans ((congrArg (Lifted.sum data.positive.2 reading) north_quadrants).trans
    (arranged.trans natural))

/-- The same original descending link retains the inverse full turn for its reflected interior-sector displacements. -/
theorem Corners.reflected_link_turn (corners : Corners data.form left right) :
    Lifted.sum data.positive.2
      (fun original : Corner Octahedron.owner => ((corners.get (quadrant original.face)).lifted data.positive).inverse)
      (Octahedron.orders 0).corners = (Lifted.fullTurn data.positive.2).inverse :=
  (Lifted.inverse_sum data.positive.2
    (fun original : Corner Octahedron.owner => (corners.get (quadrant original.face)).lifted data.positive)
    (Octahedron.orders 0).corners).symm.trans
      (congrArg Lifted.inverse
        (Corners.link_turn boundaries radials left right leftOriginal rightOriginal data corners))

omit boundaries radials leftOriginal rightOriginal in
/-- The retained pole metric is induced by the same actual primary chart tangent bank at the original shared point. -/
theorem metric_original (quadrant : Quadrant) :
    data.form = Purelib.Geometry.Space.Face.Chart.gram
      (tangent (primaryFace quadrant) ⟨0, 0⟩ 0) (tangent (primaryFace quadrant) ⟨0, 0⟩ 1) :=
  data.form_eq.trans (metric_induced (primaryFace quadrant) ⟨0, 0⟩)

end Radials

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Pole

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Pole

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.RationalFunctions.Curve.RationalCurve (Differential)
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- The opposite pole keeps the same original descending coordinate quadrants in its distinct mesh link. -/
theorem opposite_quadrants :
    (Octahedron.orders 1).corners.map (fun original => quadrant original.face) =
      [(0 : Quadrant), 3, 2, 1] := by decide

/-- The opposite-pole link retains its own four original opposite-chart face occurrences. -/
theorem opposite_faces :
    (Octahedron.orders 1).corners.map (fun original => original.face) =
      [oppositeFace 0, oppositeFace 3, oppositeFace 2, oppositeFace 1] := by decide

/-- Every original opposite-pole occurrence uses the actual center of its own opposite coordinate chart. -/
theorem opposite_coordinates :
    (Octahedron.orders 1).corners.map cornerPoint =
      [(⟨0, 0⟩ : Point Rational), ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩] := by decide

variable (boundaries : Sector.Boundaries)
  (radials : DependentVector fun quadrant : Quadrant =>
    Differential (boundaries.curve quadrant 0) × Differential (boundaries.curve quadrant 2))
  (left right : Quadrant → Canonical)
  (leftOriginal : ∀ quadrant, left quadrant = (radials.get quadrant).1.tangent 0)
  (rightOriginal : ∀ quadrant, right quadrant = -(radials.get quadrant).2.tangent 1)
  {admitted : metric.Admitted (⟨0, 0⟩ : Point Rational)}
  (data : Field.Differential metric (⟨0, 0⟩ : Point Rational) admitted)
  (cached : Corners data.form left right)

include boundaries radials leftOriginal rightOriginal

/-- The opposite pole's original corner word has the independently calibrated full turn in its own retained metric.

The two physical chart/link owners remain distinct. Their actual coordinate
quadrant lists agree, so the existing antipodal calibration transports to
the opposite link without constructing another corner or metric bank.
-/
theorem Corners.opposite_link_turn :
    Lifted.sum data.positive.2
      (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).lifted data.positive)
      (Octahedron.orders 1).corners = Lifted.fullTurn data.positive.2 := by
  let reading := fun selected : Quadrant => (cached.get selected).lifted data.positive
  have original := Corners.link_turn boundaries radials left right leftOriginal rightOriginal data cached
  have first := Lifted.sum_map data.positive.2 reading
    (fun original : Corner Octahedron.owner => quadrant original.face) (Octahedron.orders 0).corners
  have last := Lifted.sum_map data.positive.2 reading
    (fun original : Corner Octahedron.owner => quadrant original.face) (Octahedron.orders 1).corners
  have same := opposite_quadrants.trans north_quadrants.symm
  exact last.symm.trans ((congrArg (Lifted.sum data.positive.2 reading) same).trans (first.trans original))

/-- The same retained opposite link has the negative full lift for its genuine reflected interior-sector traversal. -/
theorem Corners.opposite_reflected_link_turn :
    Lifted.sum data.positive.2
      (fun original : Corner Octahedron.owner => ((cached.get (quadrant original.face)).lifted data.positive).inverse)
      (Octahedron.orders 1).corners = (Lifted.fullTurn data.positive.2).inverse :=
  (Lifted.inverse_sum data.positive.2
    (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).lifted data.positive)
    (Octahedron.orders 1).corners).symm.trans
      (congrArg Lifted.inverse
        (Corners.opposite_link_turn boundaries radials left right leftOriginal rightOriginal data cached))

/-- The original opposite-pole radial caches form their closed reflected path in that same opposite link order.

The source path and both endpoint rays are retained. Two existing label
transports pass through the original quarter indices; no inverse chart at
the pole or endpoint-derived winding premise is introduced.
-/
theorem Corners.opposite_reflected_ray_path :
    PathEndpoints
      (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).right)
      (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).left)
      (Octahedron.orders 1).corners (cached.get 0).right (cached.get 0).right := by
  have original := Corners.reflected_ray_path boundaries radials left right leftOriginal rightOriginal data cached
  let quarter := fun original : Corner Octahedron.owner => quadrant original.face
  let opposite := fun selected : Quadrant => (⟨oppositeFace selected, 0⟩ : Corner Octahedron.owner)
  have coordinates : PathEndpoints (fun selected => (cached.get selected).right)
      (fun selected => (cached.get selected).left) ((Octahedron.orders 0).corners.map quarter)
      (cached.get 0).right (cached.get 0).right :=
    original.map quarter (fun _ => rfl) (fun _ => rfl)
  have mapped : PathEndpoints
      (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).right)
      (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).left)
      (((Octahedron.orders 0).corners.map quarter).map opposite)
      (cached.get 0).right (cached.get 0).right :=
    coordinates.map opposite
      (fun selected => congrArg (fun value => (cached.get value).right) (quadrant_opposite selected))
      (fun selected => congrArg (fun value => (cached.get value).left) (quadrant_opposite selected))
  have same : (((Octahedron.orders 0).corners.map quarter).map opposite) = (Octahedron.orders 1).corners := by rfl
  exact Eq.mp (congrArg (fun items => PathEndpoints
    (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).right)
    (fun original : Corner Octahedron.owner => (cached.get (quadrant original.face)).left)
    items (cached.get 0).right (cached.get 0).right) same) mapped

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Pole

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Equator

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Square
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation

/-- The original equatorial axis keeps its original mesh vertex label. -/
abbrev vertex (axis : Quadrant) : Fin 6 :=
  ⟨2 + axis.val, by have bound := axis.isLt; omega0⟩

/-- Read the strict physical coordinate directed toward the same original equatorial axis. -/
def facing (axis : Quadrant) (ambient : Vector3 Rational) : Rational :=
  (Quadrant.axis axis).x * ambient.t + (Quadrant.axis axis).y * ambient.r

/-- The original equator link has its same four actual ordered corner occurrences. -/
theorem length : ∀ axis : Quadrant, (Octahedron.orders (vertex axis)).corners.length = 4 := by decide

/-- The source and opposite coordinate charts keep their true reflected axis tags. -/
private def nativeAxis (axis : Quadrant) (face : Fin 8) : Quadrant :=
  if face.val < 4 then axis else Quadrant.next (Quadrant.reflected axis)

/-- Negating a genuine nonnegative rational gives its nonpositive opposite. -/
private theorem negate_nonnegative {value : Rational} (nonnegative : 0 ≤ value) : -value ≤ 0 :=
  (Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by ring1)

/-- A nonnegative opposite gives the original nonpositive rational. -/
private theorem nonpositive_of_opposite {value : Rational} (nonnegative : 0 ≤ -value) : value ≤ 0 :=
  (show value = -(-value) by ring1).trans_le (negate_nonnegative nonnegative)

/-- An original nonincident cell has a nonpositive coordinate toward that equator vertex in its own actual chart. -/
private theorem excluded_coordinate (axis : Quadrant) (face : Fin 8) (point : Point Rational)
    (excluded : ¬ face ∈ (Octahedron.orders (vertex axis)).corners.map (fun original => original.face))
    (inside : Quadrant.Contains (quadrant face) point) :
    (Quadrant.unrotate (nativeAxis axis face) point).x ≤ 0 := by
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin 4 _ (fun _ => inferInstance)) ?_
    decide +kernel
  have faces : ∀ face : Fin 8, face = 0 ∨ face = 1 ∨ face = 2 ∨ face = 3 ∨
      face = 4 ∨ face = 5 ∨ face = 6 ∨ face = 7 := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin 8 _ (fun _ => inferInstance)) ?_
    decide +kernel
  rcases axes axis with rfl | rfl | rfl | rfl <;>
    rcases faces face with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals dsimp only [Quadrant.Contains, quadrant, Quadrant.unrotate,
    nativeAxis, Quadrant.next, Quadrant.reflected] at inside ⊢
  all_goals first
    | exact negate_nonnegative inside.1
    | exact negate_nonnegative inside.2
    | exact nonpositive_of_opposite inside.1
    | exact nonpositive_of_opposite inside.2
    | exact (excluded (@of_decide_eq_true _ (Purelib.Data.List.Membership.decideEq _ _)
        (by decide +kernel))).elim

/-- The original primary position clears its strict physical axis coordinate through its actual positive denominator. -/
theorem facing_position (axis : Quadrant) (point : Point Rational) :
    facing axis (Stereographic.position point) * denominator.eval (Point.environment point) =
      2 * (Quadrant.unrotate axis point).x := by
  have original := position_coordinates_product point
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  rcases axes axis with rfl | rfl | rfl | rfl
  · change (1 * (Stereographic.position point).t + 0 * (Stereographic.position point).r) * _ = 2 * point.x
    exact (show _ = (Stereographic.position point).t * denominator.eval (Point.environment point) by ring1).trans
      original.1
  · change (0 * (Stereographic.position point).t + 1 * (Stereographic.position point).r) * _ = 2 * point.y
    exact (show _ = (Stereographic.position point).r * denominator.eval (Point.environment point) by ring1).trans
      original.2
  · change (-1 * (Stereographic.position point).t + 0 * (Stereographic.position point).r) * _ = 2 * (-point.x)
    exact (show _ = -((Stereographic.position point).t * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.1).trans (by ring1))
  · change (0 * (Stereographic.position point).t + -1 * (Stereographic.position point).r) * _ = 2 * (-point.y)
    exact (show _ = -((Stereographic.position point).r * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.2).trans (by ring1))

/-- The original opposite position keeps the true opposite-y sign in the same physical coordinate. -/
theorem facing_opposite_position (axis : Quadrant) (point : Point Rational) :
    facing axis (Opposite.position point) * denominator.eval (Point.environment point) =
      2 * (Quadrant.unrotate (Quadrant.next (Quadrant.reflected axis)) point).x := by
  have original := position_coordinates_product point
  rewrite [Opposite.position_reflection]
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  rcases axes axis with rfl | rfl | rfl | rfl
  · change (1 * (Stereographic.position point).t + 0 * (-(Stereographic.position point).r)) * _ = 2 * point.x
    exact (show _ = (Stereographic.position point).t * denominator.eval (Point.environment point) by ring1).trans
      original.1
  · change (0 * (Stereographic.position point).t + 1 * (-(Stereographic.position point).r)) * _ = 2 * (-point.y)
    exact (show _ = -((Stereographic.position point).r * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.2).trans (by ring1))
  · change (-1 * (Stereographic.position point).t + 0 * (-(Stereographic.position point).r)) * _ = 2 * (-point.x)
    exact (show _ = -((Stereographic.position point).t * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.1).trans (by ring1))
  · change (0 * (Stereographic.position point).t + -1 * (-(Stereographic.position point).r)) * _ = 2 * point.y
    exact (show _ = (Stereographic.position point).r * denominator.eval (Point.environment point) by ring1).trans
      original.2

/-- A strict original physical coordinate excludes every nonincident face from any supplied original coverage cache. -/
theorem incident {ambient : Vector3 Rational} (axis : Quadrant) (chart : Stereographic.Coverage ambient)
    (covered : Cells.Coverage chart) (positive : 0 < facing axis ambient) :
    covered.val ∈ (Octahedron.orders (vertex axis)).corners.map (fun original => original.face) := by
  rcases @Decidable.em _ (Purelib.Data.List.Membership.decideEq covered.val
      ((Octahedron.orders (vertex axis)).corners.map (fun original => original.face))) with member | member
  · exact member
  · have coordinate := excluded_coordinate axis covered.val chart.coordinates member (Coverage.contains covered).2
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct coordinate (by decide : (0 : Rational) ≤ 2)
    have physical : facing axis (position covered.val chart.coordinates) *
        denominator.eval (Point.environment chart.coordinates) =
        2 * (Quadrant.unrotate (nativeAxis axis covered.val) chart.coordinates).x := by
      dsimp only [position, nativeAxis]
      by_cases primary : covered.val.val < 4
      · rewrite [ite_eq_left primary, ite_eq_left primary]
        exact facing_position axis chart.coordinates
      · rewrite [ite_eq_right primary, ite_eq_right primary]
        exact facing_opposite_position axis chart.coordinates
    have ambientOriginal := Coverage.position_eq covered
    have scalar := congrArg (facing axis) ambientOriginal
    have actual := Arithmetic.mul_pos_direct (positive.trans_eq scalar.symm) (denominator_positive chart.coordinates)
    rewrite [physical] at actual
    have impossible : (0 : Rational) < 0 := actual.trans_le (scaled.trans_eq (by ring1))
    exact impossible.false.elim

/-- The bounded occurrence index belongs to the same original four-entry equator link. -/
abbrev Index (axis : Quadrant) := Fin (Octahedron.orders (vertex axis)).corners.length

/-- Read the first matching face in the original retained four-entry link before converting its exact length. -/
private def choose (axis : Quadrant) (face : Fin 8) : Index axis :=
  let selected : Fin 4 := match (Octahedron.orders (vertex axis)).corners with
    | first :: second :: third :: _ =>
      if face = first.face then 0 else if face = second.face then 1 else if face = third.face then 2 else 3
    | _ => 0
  Fin.cast (length axis).symm selected

/-- The actual finite original link table certifies the located face, without an alternate occurrence enumeration. -/
private theorem choose_face : ∀ (axis : Quadrant) (face : Fin 8),
    face ∈ (Octahedron.orders (vertex axis)).corners.map (fun original => original.face) →
      ((Octahedron.orders (vertex axis)).corners[(choose axis face).val]'(choose axis face).isLt).face = face := by
  have actual : ∀ (axis : Quadrant) (face : Fin 8),
      face ∉ (Octahedron.orders (vertex axis)).corners.map (fun original => original.face) ∨
        ((Octahedron.orders (vertex axis)).corners[(choose axis face).val]'(choose axis face).isLt).face =
          face := by
    refine @of_decide_eq_true _ (@Nat.decidableForallFin 4 _ (fun _ =>
      @Nat.decidableForallFin 8 _ (fun face =>
        @instDecidableOr _ _ (@instDecidableNot _ (Purelib.Data.List.Membership.decideEq face _))
          (instDecidableEqFin 8 _ _)))) ?_
    decide +kernel
  intro axis face member
  exact (actual axis face).elim (fun absent => False.elim (absent member)) id

/-- A strict physical neighborhood localizes the supplied cache to its actual original vertex-link occurrence.

The original chart choice, inverse-coordinate cache and face remain operands.
Only the bounded original link index is additional data; the actual closed
cell and strict physical coordinate derive its ownership certificate.
-/
def localize {ambient : Vector3 Rational} (axis : Quadrant) (chart : Stereographic.Coverage ambient)
    (covered : Cells.Coverage chart) (positive : 0 < facing axis ambient) :
    { index : Index axis //
      ((Octahedron.orders (vertex axis)).corners[index.val]'index.isLt).face = covered.val } :=
  ⟨choose axis covered.val, choose_face axis covered.val (incident axis chart covered positive)⟩

/-- The localized original occurrence retains exactly the face of the supplied original coverage cache. -/
theorem localize_face {ambient : Vector3 Rational} (axis : Quadrant) (chart : Stereographic.Coverage ambient)
    (covered : Cells.Coverage chart) (positive : 0 < facing axis ambient) :
    ((Octahedron.orders (vertex axis)).corners[(localize axis chart covered positive).val.val]'
      (localize axis chart covered positive).val.isLt).face = covered.val :=
  (localize axis chart covered positive).property

/-- The original finite link keeps the index of each of its own cached face entries. -/
private theorem choose_existing : ∀ (axis : Quadrant) (index : Index axis),
    choose axis ((Octahedron.orders (vertex axis)).corners[index.val]'index.isLt).face = index := by decide

/-- Any supplied original matching occurrence is the exact index returned by localization. -/
theorem localize_of_index {ambient : Vector3 Rational} (axis : Quadrant) (chart : Stereographic.Coverage ambient)
    (covered : Cells.Coverage chart) (positive : 0 < facing axis ambient) (index : Index axis)
    (original : ((Octahedron.orders (vertex axis)).corners[index.val]'index.isLt).face = covered.val) :
    (localize axis chart covered positive).val = index := by
  change choose axis covered.val = index
  exact (congrArg (choose axis) original.symm).trans (choose_existing axis index)

/-- Construct the original coordinate-axis neighborhood with the existing centered-square factory. -/
def box (axis : Quadrant) : Box :=
  let point := Quadrant.axis axis
  Centered.Affine.centeredSquare ⟨point.x, point.y⟩ (1 / 4) (by decide)

/-- The neighborhood keeps its actual axis point, radius and complete original centered-square factory. -/
theorem box_original (axis : Quadrant) : box axis =
    Centered.Affine.centeredSquare ⟨(Quadrant.axis axis).x, (Quadrant.axis axis).y⟩ (1 / 4) (by decide) := by rfl

/-- Every original equator axis is strictly inside its same retained finite coordinate neighborhood. -/
theorem box_center : ∀ axis : Quadrant,
    (box axis).StrictContains ⟨(Quadrant.axis axis).x, (Quadrant.axis axis).y⟩ := by
  intro axis
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  rcases axes axis with rfl | rfl | rfl | rfl
  all_goals dsimp only [box, Centered.Affine.centeredSquare, Box.StrictContains, Quadrant.axis, Quadrant.rotate]
  all_goals decide

/-- Every point of the actual coordinate neighborhood has a strictly positive original axis coordinate. -/
theorem box_coordinate (axis : Quadrant) (point : Point Rational)
    (inside : (box axis).Contains ⟨point.x, point.y⟩) : 0 < (Quadrant.unrotate axis point).x := by
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  rcases axes axis with rfl | rfl | rfl | rfl
  · change 1 - 1 / 4 ≤ point.x ∧ point.x ≤ 1 + 1 / 4 ∧
      0 - 1 / 4 ≤ point.y ∧ point.y ≤ 0 + 1 / 4 at inside
    exact (by decide : (0 : Rational) < 1 - 1 / 4).trans_le inside.1
  · change 0 - 1 / 4 ≤ point.x ∧ point.x ≤ 0 + 1 / 4 ∧
      1 - 1 / 4 ≤ point.y ∧ point.y ≤ 1 + 1 / 4 at inside
    exact (by decide : (0 : Rational) < 1 - 1 / 4).trans_le inside.2.2.1
  · change -1 - 1 / 4 ≤ point.x ∧ point.x ≤ -1 + 1 / 4 ∧
      0 - 1 / 4 ≤ point.y ∧ point.y ≤ 0 + 1 / 4 at inside
    have original := Arithmetic.neg_le_neg_direct inside.2.1
    exact (by decide : (0 : Rational) < -(-1 + 1 / 4)).trans_le original
  · change 0 - 1 / 4 ≤ point.x ∧ point.x ≤ 0 + 1 / 4 ∧
      -1 - 1 / 4 ≤ point.y ∧ point.y ≤ -1 + 1 / 4 at inside
    have original := Arithmetic.neg_le_neg_direct inside.2.2.2
    exact (by decide : (0 : Rational) < -(-1 + 1 / 4)).trans_le original

/-- The coordinate neighborhood gives its strict physical bound through the actual positive chart denominator. -/
theorem box_facing (axis : Quadrant) (point : Point Rational)
    (inside : (box axis).Contains ⟨point.x, point.y⟩) : 0 < facing axis (Stereographic.position point) := by
  have coordinate := box_coordinate axis point inside
  have product := Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) coordinate
  rewrite [← facing_position axis point] at product
  have reordered : 0 < denominator.eval (Point.environment point) *
      facing axis (Stereographic.position point) := product.trans_eq (by ring1)
  exact Arithmetic.pos_of_mul_pos_right_direct reordered (denominator_positive point).le

/-- Every supplied rich coverage cache over that neighborhood belongs to the same original vertex star. -/
theorem box_incident (axis : Quadrant) (point : Point Rational)
    (inside : (box axis).Contains ⟨point.x, point.y⟩)
    (chart : Stereographic.Coverage (Stereographic.position point)) (covered : Cells.Coverage chart) :
    covered.val ∈ (Octahedron.orders (vertex axis)).corners.map (fun original => original.face) :=
  incident axis chart covered (box_facing axis point inside)

/-- The original axis source point is the same original physical equator vertex. -/
theorem vertex_position (axis : Quadrant) :
    Stereographic.position (Quadrant.axis axis) = vertexPosition (vertex axis) := by
  have original := corner_position (⟨primaryFace axis, 1⟩ : Corner Octahedron.owner)
  have point : cornerPoint (⟨primaryFace axis, 1⟩ : Corner Octahedron.owner) = Quadrant.axis axis := by
    change Quadrant.axis (quadrant (primaryFace axis)) = Quadrant.axis axis
    exact congrArg Quadrant.axis (quadrant_primary axis)
  have owner := (by decide : ∀ axis : Quadrant,
    (⟨primaryFace axis, 1⟩ : Corner Octahedron.owner).vertex = vertex axis) axis
  rewrite [position_primary, point, owner] at original
  exact original

/-- The actual closed coordinate box is the local source domain, crossing the old hemisphere boundary. -/
abbrev Domain (axis : Quadrant) (point : Point Rational) : Prop := (box axis).Contains ⟨point.x, point.y⟩

/-- The local physical region retains unit and pole evidence and the same original inverse-coordinate box. -/
abbrev Region (axis : Quadrant) (ambient : Vector3 Rational) : Prop :=
  ambient.quadrance = 1 ∧ ambient.s ≠ 1 ∧ Domain axis (Stereographic.inverse ambient)

/-- The certified punctured chart restricts to the actual original equator neighborhood on both hemispheres.

The original position and inverse functions remain unchanged. Its source
region is the retained finite box, rather than the old closed unit disk.
-/
theorem chart (axis : Quadrant) : Chart Stereographic.position Stereographic.inverse (Domain axis) (Region axis) := by
  let original := Stereographic.chart_nonpole
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point inside
    have physical := original.image_mem point True.intro
    refine ⟨physical.1, physical.2, ?_⟩
    exact Eq.mp (congrArg (Domain axis) (original.coordinates_position point True.intro).symm) inside
  · intro _ member
    exact member.2.2
  · intro point _
    exact original.coordinates_position point True.intro
  · intro ambient member
    exact original.position_coordinates ambient ⟨member.1, member.2.1⟩

/-- The retained box crosses the unit disk, so its extension cannot identify the old disk chart's domain. -/
theorem box_not_disk (axis : Quadrant) : ¬ (∀ point : Point Rational, Domain axis point → InDisk point) := by
  intro included
  let point := Quadrant.rotate axis (⟨5 / 4, 0⟩ : Point Rational)
  have inside : Domain axis point := by
    have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
    rcases axes axis with rfl | rfl | rfl | rfl
    all_goals dsimp only [Domain, point, box, Centered.Affine.centeredSquare, Box.Contains,
      Quadrant.axis, Quadrant.rotate]
    all_goals decide
  have disk := included point inside
  change radiusSquared.eval (Point.environment point) ≤ 1 at disk
  have reading := radiusSquared_eval point
  have actual := Quadrant.rotate_radius axis (⟨5 / 4, 0⟩ : Point Rational)
  change point.x * point.x + point.y * point.y = (5 / 4 : Rational) * (5 / 4) + 0 * 0 at actual
  rewrite [reading, actual] at disk
  exact (by decide : ¬ ((5 / 4 : Rational) * (5 / 4) + 0 * 0 ≤ 1)) disk

set_option genInjectivity false in
/-- A localized query retains both complete original coverage caches and its same original incident index. -/
structure Query (axis : Quadrant) (ambient : Vector3 Rational) where
  /-- The complete original hemisphere-chart coverage cache. -/
  supplied : Stereographic.Coverage ambient
  /-- The complete original curved-cell coverage cache at that same chart owner. -/
  covered : Cells.Coverage supplied
  /-- The same original incident link index. -/
  index : Index axis
  /-- The retained incident corner reads the same original covered face. -/
  face_eq : ((Octahedron.orders (vertex axis)).corners[index.val]'index.isLt).face = covered.val

/-- Adopt both supplied original coverage caches and derive only their actual incident occurrence index. -/
def ofCoverage {ambient : Vector3 Rational} (axis : Quadrant) (supplied : Stereographic.Coverage ambient)
    (covered : Cells.Coverage supplied) (positive : 0 < facing axis ambient) : Query axis ambient :=
  let localized := localize axis supplied covered positive
  ⟨supplied, covered, localized.val, localized.property⟩

/-- The complete supplied-cache adopter retains both original values and its same certified index construction. -/
theorem ofCoverage_original {ambient : Vector3 Rational} (axis : Quadrant)
    (supplied : Stereographic.Coverage ambient) (covered : Cells.Coverage supplied)
    (positive : 0 < facing axis ambient) :
    ofCoverage axis supplied covered positive =
      ⟨supplied, covered, (localize axis supplied covered positive).val,
        (localize axis supplied covered positive).property⟩ := by rfl

/-- Query the original physical coverage once and retain its same chart point, face and original incident occurrence. -/
def query (axis : Quadrant) (ambient : Vector3 Rational) (member : Region axis ambient) : Query axis ambient := by
  let supplied := Stereographic.cover ambient member.1
  let covered := Coverage.ofChart supplied
  have actual := Stereographic.position_inverse ambient member.1 member.2.1
  have positive := box_facing axis (Stereographic.inverse ambient) member.2.2
  have scalar := congrArg (facing axis) actual
  exact ofCoverage axis supplied covered (positive.trans_eq scalar)

/-- The localized query adopts the original complete hemisphere-chart cache. -/
theorem query_chart_original (axis : Quadrant) (ambient : Vector3 Rational) (member : Region axis ambient) :
    (query axis ambient member).supplied = Stereographic.cover ambient member.1 := by rfl

/-- The localized query preserves the complete original curved-cell coverage value at its original chart owner. -/
theorem query_covered_original (axis : Quadrant) (ambient : Vector3 Rational) (member : Region axis ambient) :
    HEq (query axis ambient member).covered (Cells.cover ambient member.1) := by rfl

/-- The localized physical query reads its actual same original incident face in the retained link. -/
theorem query_face_original (axis : Quadrant) (ambient : Vector3 Rational) (member : Region axis ambient) :
    ((Octahedron.orders (vertex axis)).corners[(query axis ambient member).index.val]'
      (query axis ambient member).index.isLt).face = (query axis ambient member).covered.val :=
  (query axis ambient member).face_eq

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Equator

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Equator

open Purelib.Data.Rat
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Topology.Surface.Triangulation

/-- Read the same original corner occurrence at its retained link index. -/
abbrev occurrence (axis : Quadrant) (index : Index axis) : Corner Octahedron.owner :=
  (Octahedron.orders (vertex axis)).corners[index.val]'index.isLt

/-- The physical transverse coordinate uses the same original equatorial axis and ambient coordinates. -/
def transverse (axis : Quadrant) (ambient : Vector3 Rational) : Rational :=
  -(Quadrant.axis axis).y * ambient.t + (Quadrant.axis axis).x * ambient.r

/-- The actual original corner selects its primary or opposite transverse inward sign. -/
def radialSign (axis : Quadrant) (index : Index axis) : Rational :=
  if (occurrence axis index).face.val < 4 then
    if (occurrence axis index).position.val = 1 then 1 else -1
  else if (occurrence axis index).position.val = 1 then -1 else 1

/-- The actual original face selects its lower or upper hemisphere inward sign. -/
def heightSign (axis : Quadrant) (index : Index axis) : Rational :=
  if (occurrence axis index).face.val < 4 then -1 else 1

/-- The complete original transverse-sign factory retains the same original face and corner position. -/
theorem radialSign_original (axis : Quadrant) (index : Index axis) :
    radialSign axis index = if (occurrence axis index).face.val < 4 then
      if (occurrence axis index).position.val = 1 then 1 else -1
    else if (occurrence axis index).position.val = 1 then -1 else 1 := by rfl

/-- The complete original height-sign factory retains the same original face. -/
theorem heightSign_original (axis : Quadrant) (index : Index axis) :
    heightSign axis index = if (occurrence axis index).face.val < 4 then -1 else 1 := by rfl

/-- Each original equator occurrence is an endpoint of its actual radial sector boundary. -/
private theorem native_axis : ∀ (axis : Quadrant) (index : Index axis),
    nativeAxis axis (occurrence axis index).face =
      if (occurrence axis index).position.val = 1 then quadrant (occurrence axis index).face
      else Quadrant.next (quadrant (occurrence axis index).face) := by decide

/-- The same original primary position clears its true transverse coordinate with its actual denominator. -/
theorem transverse_position (axis : Quadrant) (point : Point Rational) :
    transverse axis (Stereographic.position point) * denominator.eval (Point.environment point) =
      2 * (Quadrant.unrotate axis point).y := by
  have original := position_coordinates_product point
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  rcases axes axis with rfl | rfl | rfl | rfl
  · change (-0 * (Stereographic.position point).t + 1 * (Stereographic.position point).r) * _ = 2 * point.y
    exact (show _ = (Stereographic.position point).r * denominator.eval (Point.environment point) by ring1).trans
      original.2
  · change (-1 * (Stereographic.position point).t + 0 * (Stereographic.position point).r) * _ = 2 * (-point.x)
    exact (show _ = -((Stereographic.position point).t * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.1).trans (by ring1))
  · change (-0 * (Stereographic.position point).t + -1 * (Stereographic.position point).r) * _ = 2 * (-point.y)
    exact (show _ = -((Stereographic.position point).r * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.2).trans (by ring1))
  · change (-(-1) * (Stereographic.position point).t + 0 * (Stereographic.position point).r) * _ = 2 * point.x
    exact (show _ = (Stereographic.position point).t * denominator.eval (Point.environment point) by ring1).trans
      original.1

/-- The opposite chart retains its genuine reflected transverse sign at the same physical axis. -/
theorem transverse_opposite_position (axis : Quadrant) (point : Point Rational) :
    transverse axis (Opposite.position point) * denominator.eval (Point.environment point) =
      -2 * (Quadrant.unrotate (Quadrant.next (Quadrant.reflected axis)) point).y := by
  have original := position_coordinates_product point
  rewrite [Opposite.position_reflection]
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  rcases axes axis with rfl | rfl | rfl | rfl
  · change (-0 * (Stereographic.position point).t + 1 * (-(Stereographic.position point).r)) * _ = -2 * point.y
    exact (show _ = -((Stereographic.position point).r * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.2).trans (by ring1))
  · change (-1 * (Stereographic.position point).t + 0 * (-(Stereographic.position point).r)) * _ = -2 * point.x
    exact (show _ = -((Stereographic.position point).t * denominator.eval (Point.environment point)) by ring1).trans
      ((congrArg (fun value : Rational => -value) original.1).trans (by ring1))
  · change (-0 * (Stereographic.position point).t + -1 * (-(Stereographic.position point).r)) * _ = -2 * (-point.y)
    exact (show _ = (Stereographic.position point).r * denominator.eval (Point.environment point) by ring1).trans
      (original.2.trans (by ring1))
  · change (-(-1) * (Stereographic.position point).t + 0 * (-(Stereographic.position point).r)) * _ = -2 * (-point.x)
    exact (show _ = (Stereographic.position point).t * denominator.eval (Point.environment point) by ring1).trans
      (original.1.trans (by ring1))

/-- The original radial quadrant has its genuine inward transverse sign at this retained corner. -/
private theorem native_nonnegative (axis : Quadrant) (index : Index axis) (point : Point Rational)
    (inside : Cells.Contains (occurrence axis index).face point) :
    0 ≤ (if (occurrence axis index).position.val = 1 then (1 : Rational) else -1) *
      (Quadrant.unrotate (nativeAxis axis (occurrence axis index).face) point).y := by
  have original := native_axis axis index
  by_cases first : (occurrence axis index).position.val = 1
  · rewrite [ite_eq_left first] at original ⊢
    rewrite [original]
    exact (show (0 : Rational) = 0 by rfl).trans_le
      (inside.2.2.trans_eq (by ring1))
  · rewrite [ite_eq_right first] at original ⊢
    rewrite [original, Quadrant.unrotate_next]
    exact inside.2.1.trans_eq (by ring1)

/-- A retained original cell has its actual nonnegative physical transverse inward gate. -/
theorem radial_nonnegative (axis : Quadrant) (index : Index axis) (point : Point Rational)
    (inside : Cells.Contains (occurrence axis index).face point) :
    0 ≤ radialSign axis index * transverse axis (Cells.position (occurrence axis index).face point) := by
  have native := native_nonnegative axis index point inside
  have nonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 2) native
  have actual : (radialSign axis index * transverse axis
      (Cells.position (occurrence axis index).face point)) * denominator.eval (Point.environment point) =
      2 * ((if (occurrence axis index).position.val = 1 then (1 : Rational) else -1) *
        (Quadrant.unrotate (nativeAxis axis (occurrence axis index).face) point).y) := by
    by_cases primary : (occurrence axis index).face.val < 4
    · have reading := transverse_position axis point
      dsimp only [radialSign, Cells.position, nativeAxis]
      simp only [-eq_self, -iff_self, ite_eq_left primary]
      by_cases first : (occurrence axis index).position.val = 1
      · simp only [-eq_self, -iff_self, ite_eq_left first]
        exact (show _ = transverse axis (Stereographic.position point) *
          denominator.eval (Point.environment point) by ring1).trans (reading.trans (by ring1))
      · simp only [-eq_self, -iff_self, ite_eq_right first]
        exact (show _ = -(transverse axis (Stereographic.position point) *
          denominator.eval (Point.environment point)) by ring1).trans
          ((congrArg (fun value : Rational => -value) reading).trans (by ring1))
    · have reading := transverse_opposite_position axis point
      dsimp only [radialSign, Cells.position, nativeAxis]
      simp only [-eq_self, -iff_self, ite_eq_right primary]
      by_cases first : (occurrence axis index).position.val = 1
      · simp only [-eq_self, -iff_self, ite_eq_left first]
        exact (show _ = -(transverse axis (Opposite.position point) *
          denominator.eval (Point.environment point)) by ring1).trans
          ((congrArg (fun value : Rational => -value) reading).trans (by ring1))
      · simp only [-eq_self, -iff_self, ite_eq_right first]
        exact (show _ = transverse axis (Opposite.position point) *
          denominator.eval (Point.environment point) by ring1).trans (reading.trans (by ring1))
  apply Arithmetic.le_of_mul_le_mul_right_direct (c := denominator.eval (Point.environment point))
    (show 0 * denominator.eval (Point.environment point) ≤ _ from
      (show 0 * denominator.eval (Point.environment point) = (0 : Rational) by ring1).trans_le
        (nonnegative.trans_eq actual.symm)) (denominator_positive point)

/-- A retained original cell has its actual lower or upper physical height inward gate. -/
theorem height_nonnegative (axis : Quadrant) (index : Index axis) (point : Point Rational)
    (inside : Cells.Contains (occurrence axis index).face point) :
    0 ≤ heightSign axis index * (Cells.position (occurrence axis index).face point).s := by
  dsimp only [heightSign, Cells.position]
  by_cases primary : (occurrence axis index).face.val < 4
  · simp only [-eq_self, -iff_self, ite_eq_left primary]
    have original := Arithmetic.neg_le_neg_direct
      (Sector.lower_position (quadrant (occurrence axis index).face) point inside)
    exact (show (0 : Rational) = -0 by ring1).trans_le (original.trans_eq (by ring1))
  · simp only [-eq_self, -iff_self, ite_eq_right primary]
    exact (Sector.upper_position (quadrant (occurrence axis index).face) point inside).trans_eq (by ring1)

/-- An original closed cell is read at the same physical point and original retained occurrence. -/
abbrev CellRegion (axis : Quadrant) (index : Index axis) (ambient : Vector3 Rational) : Prop :=
  ∃ point : Point Rational, Cells.Contains (occurrence axis index).face point ∧
    Cells.position (occurrence axis index).face point = ambient

/-- Any retained rich localization payload supplies its actual original closed-cell image. -/
theorem covered_region (axis : Quadrant) (ambient : Vector3 Rational) (value : Query axis ambient) :
    CellRegion axis value.index ambient := by
  let supplied := value.supplied
  let covered := value.covered
  have original := value.face_eq
  have contains := Coverage.contains covered
  have position := Coverage.position_eq covered
  refine ⟨supplied.coordinates, ?_, ?_⟩
  · exact Eq.mpr (congrArg (fun face => Cells.Contains face supplied.coordinates) original) contains
  · exact (congrArg (fun face => Cells.position face supplied.coordinates) original).trans position

/-- The two actual physical inward gates retain the original occurrence's distinct signs. -/
def gates (axis : Quadrant) (index : Index axis) (side : Fin 2) (ambient : Vector3 Rational) : Rational :=
  if side.val = 0 then radialSign axis index * transverse axis ambient
  else heightSign axis index * ambient.s

/-- Actual membership in the same original physical cell makes both genuine inward gates nonnegative. -/
theorem gates_nonnegative (axis : Quadrant) (index : Index axis) (ambient : Vector3 Rational)
    (inside : CellRegion axis index ambient) :
    0 ≤ gates axis index 0 ambient ∧ 0 ≤ gates axis index 1 ambient := by
  rcases inside with ⟨point, contains, original⟩
  constructor
  · change 0 ≤ radialSign axis index * transverse axis ambient
    exact (radial_nonnegative axis index point contains).trans_eq
      (congrArg (fun value => radialSign axis index * transverse axis value) original)
  · change 0 ≤ heightSign axis index * ambient.s
    exact (height_nonnegative axis index point contains).trans_eq
      (congrArg (fun value : Vector3 Rational => heightSign axis index * value.s) original)

/-- The same original source axis and supplied vector determine the actual affine ray. -/
def ray (axis : Quadrant) (direction : Point Rational) (time : Rational) : Point Rational :=
  ⟨(Quadrant.axis axis).x + time * direction.x, (Quadrant.axis axis).y + time * direction.y⟩

/-- The complete affine-ray factory retains its original base point and supplied direction. -/
theorem ray_original (axis : Quadrant) (direction : Point Rational) (time : Rational) :
    ray axis direction time =
      ⟨(Quadrant.axis axis).x + time * direction.x, (Quadrant.axis axis).y + time * direction.y⟩ := by rfl

/-- Read the radial first-jet coordinate of the same original supplied vector. -/
def radial (axis : Quadrant) (direction : Point Rational) : Rational :=
  (Quadrant.axis axis).x * direction.x + (Quadrant.axis axis).y * direction.y

/-- Read the transverse first-jet coordinate of that same original vector. -/
def across (axis : Quadrant) (direction : Point Rational) : Rational :=
  -(Quadrant.axis axis).y * direction.x + (Quadrant.axis axis).x * direction.y

/-- The radial coordinate reads the supplied vector against the same actual original axis. -/
theorem radial_original (axis : Quadrant) (direction : Point Rational) : radial axis direction =
    (Quadrant.axis axis).x * direction.x + (Quadrant.axis axis).y * direction.y := by rfl

/-- The transverse coordinate reads that same supplied vector against the actual oriented original axis. -/
theorem across_original (axis : Quadrant) (direction : Point Rational) : across axis direction =
    -(Quadrant.axis axis).y * direction.x + (Quadrant.axis axis).x * direction.y := by rfl

/-- The supplied source direction keeps its actual coordinate quadrance. -/
def directionSq (direction : Point Rational) : Rational := direction.x * direction.x + direction.y * direction.y

/-- Both signed polynomial gate restrictions keep the actual source ray and chart clearing.

The denominator remains the genuine positive stereographic clearing. The
polynomial gates are its products with the two original physical gates;
no physical position or tangent owner is replaced by this scalar reading.
-/
def numerator (axis : Quadrant) (direction : Point Rational) (index : Index axis) (side : Fin 2) :
    CoordinatePolynomial :=
  if side.val = 0 then ⟨[2 * radialSign axis index * across axis direction, 0]⟩
  else ⟨[heightSign axis index * directionSq direction, 2 * heightSign axis index * radial axis direction, 0]⟩

/-- Each literal retained polynomial gate reads its original signed transverse or height expression. -/
theorem numerator_eval (axis : Quadrant) (direction : Point Rational) (index : Index axis)
    (side : Fin 2) (time : Rational) :
    (numerator axis direction index side).eval time =
      if side.val = 0 then 2 * radialSign axis index * across axis direction * time
      else heightSign axis index * (2 * radial axis direction * time + directionSq direction * time * time) := by
  dsimp only [numerator]
  by_cases first : side.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first]
    change (0 * time + 2 * radialSign axis index * across axis direction) * time + 0 = _
    ring1
  · simp only [-eq_self, -iff_self, ite_eq_right first]
    change ((0 * time + heightSign axis index * directionSq direction) * time +
      2 * heightSign axis index * radial axis direction) * time + 0 = _
    ring1

/-- The positive original chart clearing converts each physical gate into its exact polynomial restriction. -/
theorem gates_cleared (axis : Quadrant) (direction : Point Rational) (index : Index axis)
    (side : Fin 2) (time : Rational) :
    gates axis index side (Stereographic.position (ray axis direction time)) *
      denominator.eval (Point.environment (ray axis direction time)) =
        (numerator axis direction index side).eval time := by
  have transverseReading := transverse_position axis (ray axis direction time)
  have heightReading := position_height_product (ray axis direction time)
  rewrite [numerator_eval]
  by_cases first : side.val = 0
  · dsimp only [gates]
    simp only [-eq_self, -iff_self, ite_eq_left first]
    have same := congrArg (fun value : Rational => radialSign axis index * value) transverseReading
    apply (show _ = radialSign axis index *
      (transverse axis (Stereographic.position (ray axis direction time)) *
        denominator.eval (Point.environment (ray axis direction time))) by ring1).trans
    apply same.trans
    have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
    rcases axes axis with rfl | rfl | rfl | rfl
    · change radialSign 0 index * (2 * (0 + time * direction.y)) =
        2 * radialSign 0 index * (-0 * direction.x + 1 * direction.y) * time
      ring1
    · change radialSign 1 index * (2 * (-(0 + time * direction.x))) =
        2 * radialSign 1 index * (-1 * direction.x + 0 * direction.y) * time
      ring1
    · change radialSign 2 index * (2 * (-(0 + time * direction.y))) =
        2 * radialSign 2 index * (-0 * direction.x + -1 * direction.y) * time
      ring1
    · change radialSign 3 index * (2 * (0 + time * direction.x)) =
        2 * radialSign 3 index * (-(-1) * direction.x + 0 * direction.y) * time
      ring1
  · dsimp only [gates]
    simp only [-eq_self, -iff_self, ite_eq_right first]
    have same := congrArg (fun value : Rational => heightSign axis index * value) heightReading
    apply (show _ = heightSign axis index *
      ((Stereographic.position (ray axis direction time)).s *
        denominator.eval (Point.environment (ray axis direction time))) by ring1).trans
    apply same.trans
    rewrite [radiusSquared_eval]
    have radius := Quadrant.axis_radius axis
    dsimp only [ray, radial, directionSq]
    calc
      _ = heightSign axis index *
          ((Quadrant.axis axis).x * (Quadrant.axis axis).x +
            (Quadrant.axis axis).y * (Quadrant.axis axis).y - 1 +
            2 * ((Quadrant.axis axis).x * direction.x + (Quadrant.axis axis).y * direction.y) * time +
            (direction.x * direction.x + direction.y * direction.y) * time * time) := by ring1
      _ = _ := by rewrite [radius]; ring1

/-- The actual original chart's first jets give the two signed physical gate derivatives at the same base. -/
theorem gates_first_jet (axis : Quadrant) (direction : Point Rational) (index : Index axis) :
    gates axis index 0 (Stereographic.pushforward (Quadrant.axis axis) direction) =
      radialSign axis index * across axis direction ∧
    gates axis index 1 (Stereographic.pushforward (Quadrant.axis axis) direction) =
      heightSign axis index * radial axis direction := by
  have unit : radiusSquared.eval (Point.environment (Quadrant.axis axis)) = (1 : Rational) := by
    rewrite [radiusSquared_eval]
    exact (Quadrant.axis_radius axis)
  have original := pushforward_on_circle (Quadrant.axis axis) direction unit
  constructor
  · change radialSign axis index * transverse axis _ = _
    rewrite [original]
    dsimp only [transverse, across]
    ring1
  · change heightSign axis index * _ = _
    rewrite [original]
    rfl

/-- The polynomial gate's derivative is twice the actual signed physical first jet at the same source point. -/
def slopes (axis : Quadrant) (direction : Point Rational) (index : Index axis) (side : Fin 2) : Rational :=
  if side.val = 0 then 2 * radialSign axis index * across axis direction
  else 2 * heightSign axis index * radial axis direction

/-- The complete signed-slope factory retains both actual original inward first-jet factors. -/
theorem slopes_original (axis : Quadrant) (direction : Point Rational) (index : Index axis) (side : Fin 2) :
    slopes axis direction index side = if side.val = 0 then 2 * radialSign axis index * across axis direction
      else 2 * heightSign axis index * radial axis direction := by rfl

/-- The literal finite coefficient table has its actual cached derivative reading at zero. -/
theorem numerator_derivative_zero (axis : Quadrant) (direction : Point Rational) (index : Index axis)
    (side : Fin 2) :
    (Derivative.derivative (numerator axis direction index side)).eval 0 = slopes axis direction index side := by
  rewrite [Derivative.eval_derivative]
  dsimp only [numerator, slopes]
  by_cases first : side.val = 0
  · simp only [-eq_self, -iff_self, ite_eq_left first]
    change (0 * 0 + (0 * 0 + 2 * radialSign axis index * across axis direction)) = _
    ring1
  · simp only [-eq_self, -iff_self, ite_eq_right first]
    change ((0 * 0 + (0 * 0 + heightSign axis index * directionSq direction)) * 0 +
      ((0 * 0 + heightSign axis index * directionSq direction) * 0 +
        2 * heightSign axis index * radial axis direction)) = _
    ring1

/-- The actual source direction determines a positive finite coordinate-step radius. -/
def rayRadius (direction : Point Rational) : Rational := (1 / 8) / (directionSq direction + 1)

/-- The source direction's actual squared coordinate size is nonnegative. -/
private theorem directionSq_nonnegative (direction : Point Rational) : 0 ≤ directionSq direction :=
  (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct direction.x)
    (Arithmetic.sq_nonneg_direct direction.y)).trans_eq (by dsimp only [directionSq]; ring1)

/-- The retained coordinate-step radius is genuinely positive for every original direction, including zero. -/
theorem rayRadius_positive (direction : Point Rational) : 0 < rayRadius direction :=
  Field.div_pos_direct (by decide)
    (Arithmetic.add_pos_of_nonneg_of_pos_direct (directionSq_nonnegative direction) (by decide))

/-- Each coordinate is bounded by its finite squared-size budget without a sign decision. -/
private theorem coordinate_bounds (coordinate other : Rational) :
    -(coordinate * coordinate + other * other + 1) ≤ coordinate ∧
      coordinate ≤ coordinate * coordinate + other * other + 1 := by
  have extra : 0 ≤ 4 * (other * other) + 3 :=
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4) (Arithmetic.sq_nonneg_direct other))
      (by decide : (0 : Rational) ≤ 3)).trans_eq (by ring1)
  constructor
  · apply Arithmetic.le_of_sub_nonneg_direct
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Rational)) _ (by decide)
    exact (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (2 * coordinate + 1)) extra).trans_eq
      (by ring1)
  · apply Arithmetic.le_of_sub_nonneg_direct
    apply Arithmetic.le_of_mul_le_mul_right_direct (c := (4 : Rational)) _ (by decide)
    exact (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct (2 * coordinate - 1)) extra).trans_eq
      (by ring1)

/-- The computed finite ray step remains inside the same actual original equator box. -/
theorem ray_inside (axis : Quadrant) (direction : Point Rational) (time : Rational)
    (nonnegative : 0 ≤ time) (small : time ≤ rayRadius direction) :
    (box axis).Contains ⟨(ray axis direction time).x, (ray axis direction time).y⟩ := by
  let size := directionSq direction + 1
  have positive : 0 < size :=
    Arithmetic.add_pos_of_nonneg_of_pos_direct (directionSq_nonnegative direction) (by decide)
  have width : time * size ≤ 1 / 8 :=
    (Arithmetic.mul_le_mul_of_nonneg_right_direct small positive.le).trans_eq
      (Fraction.Field.div_mul_cancel_of_ne (1 / 8) size positive.ne')
  have coordinate (value : Rational) (bounds : -size ≤ value ∧ value ≤ size) :
      -(1 / 4 : Rational) ≤ time * value ∧ time * value ≤ 1 / 4 := by
    have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.1 nonnegative
    have upper := Arithmetic.mul_le_mul_of_nonneg_left_direct bounds.2 nonnegative
    have opposite := Arithmetic.neg_le_neg_direct width
    constructor
    · exact (by decide : -(1 / 4 : Rational) ≤ -(1 / 8)).trans
        (opposite.trans ((show -(time * size) = time * (-size) by ring1).trans_le lower))
    · exact upper.trans (width.trans (by decide : (1 / 8 : Rational) ≤ 1 / 4))
  have x := coordinate direction.x (coordinate_bounds direction.x direction.y)
  have yBounds : -size ≤ direction.y ∧ direction.y ≤ size := by
    have original := coordinate_bounds direction.y direction.x
    constructor
    · exact (show -size = -(direction.y * direction.y + direction.x * direction.x + 1) by
        dsimp only [size, directionSq]; ring1).trans_le original.1
    · exact original.2.trans_eq (by dsimp only [size, directionSq]; ring1)
  have y := coordinate direction.y yBounds
  change (Quadrant.axis axis).x - 1 / 4 ≤ (Quadrant.axis axis).x + time * direction.x ∧
    (Quadrant.axis axis).x + time * direction.x ≤ (Quadrant.axis axis).x + 1 / 4 ∧
    (Quadrant.axis axis).y - 1 / 4 ≤ (Quadrant.axis axis).y + time * direction.y ∧
    (Quadrant.axis axis).y + time * direction.y ≤ (Quadrant.axis axis).y + 1 / 4
  exact ⟨(show (Quadrant.axis axis).x - 1 / 4 = -(1 / 4) + (Quadrant.axis axis).x by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct x.1 _).trans_eq (by ring1)),
    (Arithmetic.add_le_add_direct (Basic.le_refl _) x.2),
    (show (Quadrant.axis axis).y - 1 / 4 = -(1 / 4) + (Quadrant.axis axis).y by ring1).trans_le
      ((Arithmetic.add_le_add_right_direct y.1 _).trans_eq (by ring1)),
    (Arithmetic.add_le_add_direct (Basic.le_refl _) y.2)⟩

/-- The actual positive coordinate-step radius supplies the retained finite Taylor interval. -/
def gateInterval (direction : Point Rational) : Interval.Bounds :=
  ⟨0, rayRadius direction, (rayRadius_positive direction).le⟩

/-- Polynomial gates use the literal unit quotient denominator after their positive original chart clearing. -/
def unitDenominator : CoordinatePolynomial := ⟨[1]⟩

/-- The literal unit table reads one at every retained parameter. -/
theorem unitDenominator_eval (time : Rational) : unitDenominator.eval time = 1 := by
  change 0 * time + 1 = 1
  ring1

/-- The same literal unit table has zero formal derivative at every retained parameter. -/
theorem unitDenominator_derivative (time : Rational) :
    (Derivative.derivative unitDenominator).eval time = 0 := by
  rewrite [Derivative.eval_derivative]
  change 0 * time + 0 = 0
  ring1

/-- Division by the actual rational unit preserves the same scalar. -/
private theorem divide_one (value : Rational) : value / 1 = value :=
  (Fraction.Field.mul_one_direct (value / 1)).symm.trans
    (Fraction.Field.div_mul_cancel_of_ne value 1 (by decide))

/-- Both original signed restrictions vanish at the same retained source vertex. -/
theorem numerator_zero (axis : Quadrant) (direction : Point Rational) (index : Index axis) (side : Fin 2) :
    (numerator axis direction index side).eval 0 = 0 := by
  rewrite [numerator_eval]
  by_cases first : side.val = 0
  · rewrite [ite_eq_left first]
    ring1
  · rewrite [ite_eq_right first]
    ring1

/-- The actual gate polynomials retain their original finite Horner and Taylor caches at every occurrence. -/
abbrev Bounds (axis : Quadrant) (direction : Point Rational) :=
  DependentVector fun index : Index axis => DependentVector fun side : Fin 2 =>
    Quotient.Values (numerator axis direction index side) unitDenominator
      (Derivative.derivative (numerator axis direction index side))
      (Derivative.derivative unitDenominator) (gateInterval direction)

/-- Prepare only the genuinely missing finite gate bounds, sharing all unit-denominator caches.

Each numerator table and its derivative are evaluated by the original
finite Horner/Taylor factories once. The common denominator bounds,
derivative bounds and Taylor scalar are computed outside both entry loops.
-/
def prepareBounds (axis : Quadrant) (direction : Point Rational) : Bounds axis direction :=
  let interval := gateInterval direction
  let denominatorDerivative := Derivative.derivative unitDenominator
  let denominatorBounds := Lipschitz.denseHornerSqBounds unitDenominator interval
  let denominatorDerivativeBounds := Lipschitz.denseHornerSqBounds denominatorDerivative interval
  let denominatorTaylor := Taylor.taylorRemainderBound unitDenominator interval
  DependentVector.ofFn fun index => DependentVector.ofFn fun side =>
    let polynomial := numerator axis direction index side
    let derivative := Derivative.derivative polynomial
    let polynomialBounds := Lipschitz.denseHornerSqBounds polynomial interval
    let derivativeBounds := Lipschitz.denseHornerSqBounds derivative interval
    let polynomialTaylor := Taylor.taylorRemainderBound polynomial interval
    Quotient.Values.ofBounds polynomialBounds denominatorBounds derivativeBounds denominatorDerivativeBounds
      rfl rfl rfl rfl polynomialTaylor denominatorTaylor rfl rfl

/-- The complete bounds factory keeps the actual tables and all shared original denominator caches. -/
theorem prepareBounds_original (axis : Quadrant) (direction : Point Rational) :
    prepareBounds axis direction =
      let interval := gateInterval direction
      let denominatorDerivative := Derivative.derivative unitDenominator
      let denominatorBounds := Lipschitz.denseHornerSqBounds unitDenominator interval
      let denominatorDerivativeBounds := Lipschitz.denseHornerSqBounds denominatorDerivative interval
      let denominatorTaylor := Taylor.taylorRemainderBound unitDenominator interval
      DependentVector.ofFn fun index => DependentVector.ofFn fun side =>
        let polynomial := numerator axis direction index side
        let derivative := Derivative.derivative polynomial
        let polynomialBounds := Lipschitz.denseHornerSqBounds polynomial interval
        let derivativeBounds := Lipschitz.denseHornerSqBounds derivative interval
        let polynomialTaylor := Taylor.taylorRemainderBound polynomial interval
        Quotient.Values.ofBounds polynomialBounds denominatorBounds derivativeBounds denominatorDerivativeBounds
          rfl rfl rfl rfl polynomialTaylor denominatorTaylor rfl rfl
    := by rfl

/-- Read the actual finite quotient remainder ceiling from the same original retained six-cache entry. -/
def errors (axis : Quadrant) (direction : Point Rational) (saved : Bounds axis direction)
    (index : Index axis) (side : Fin 2) : Rational :=
  let original := (saved.get index).get side
  Quotient.remainderBound original.numeratorBounds original.denominatorBounds
    original.numeratorDerivativeBounds original.denominatorDerivativeBounds
    original.numeratorTaylor original.denominatorTaylor 1

/-- Actual physical coverage and the original finite quotient caches construct an original incident closed tangent cone.

The finite step is computed by the existing chart tangent-cover operation.
Its one rich physical coverage payload is retained at that same affine ray
step. Its signs are derived from the actual original cell regions and the
same original chart first jets; neither tangent coverage nor a turn sum is
an input.
-/
def tangentCover (axis : Quadrant) (direction : Point Rational) (saved : Bounds axis direction) :
    Chart.TangentCoverage Stereographic.position (Region axis) (CellRegion axis) (ray axis direction)
      (Quadrant.axis axis) (slopes axis direction) (errors axis direction saved) (rayRadius direction)
      (Query axis) (query axis) (fun _ value => value.index) := by
  refine Chart.tangentCover (chart axis) (box axis) (fun _ inside => inside)
    (Quadrant.axis axis) direction (box_center axis) (ray axis direction) (ray_original axis direction)
    (rayRadius direction) (rayRadius_positive direction) (ray_inside axis direction)
    (CellRegion axis) (Query axis) (query axis) (fun _ value => value.index) (covered_region axis)
    (numerator axis direction) (fun _ _ => unitDenominator)
    (fun index side => Derivative.derivative (numerator axis direction index side))
    (fun _ _ => Derivative.derivative unitDenominator)
    (gateInterval direction) ⟨Basic.le_refl _, (rayRadius_positive direction).le⟩ (fun _ lower upper => ⟨lower, upper⟩)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun index side => (saved.get index).get side)
    (fun _ _ => 1) (fun _ _ => by decide) ?_
    (slopes axis direction) (errors axis direction saved) ?_ (fun _ _ => rfl) (numerator_zero axis direction) ?_
  · intro _ _ time _
    rewrite [unitDenominator_eval]
    decide
  · intro index side
    rewrite [numerator_derivative_zero, unitDenominator_eval, unitDenominator_derivative, numerator_zero]
    rewrite [show (1 : Rational) ^ 2 = 1 by decide, divide_one]
    ring1
  · intro index time _ _ inside
    have original := gates_nonnegative axis index (Stereographic.position (ray axis direction time)) inside
    constructor
    · rewrite [unitDenominator_eval, divide_one]
      exact (Arithmetic.mul_nonneg_direct original.1
        (denominator_positive (ray axis direction time)).le).trans_eq (gates_cleared axis direction index 0 time)
    · rewrite [unitDenominator_eval, divide_one]
      exact (Arithmetic.mul_nonneg_direct original.2
        (denominator_positive (ray axis direction time)).le).trans_eq (gates_cleared axis direction index 1 time)

/-- The selected original physical occurrence contains the genuine manifold first jet in its closed tangent cone. -/
theorem tangentCover_first_jet (axis : Quadrant) (direction : Point Rational) (saved : Bounds axis direction) :
    let original := tangentCover axis direction saved
    let index := original.cached.index
    0 ≤ gates axis index 0 (pushforward (Quadrant.axis axis) direction) ∧
      0 ≤ gates axis index 1 (pushforward (Quadrant.axis axis) direction) := by
  let original := tangentCover axis direction saved
  let index := original.cached.index
  have closed := original.closed_gates
  have jets := gates_first_jet axis direction index
  have first : slopes axis direction index 0 =
      gates axis index 0 (pushforward (Quadrant.axis axis) direction) * 2 := by
    change 2 * radialSign axis index * across axis direction = _
    rewrite [jets.1]
    ring1
  have last : slopes axis direction index 1 =
      gates axis index 1 (pushforward (Quadrant.axis axis) direction) * 2 := by
    change 2 * heightSign axis index * radial axis direction = _
    rewrite [jets.2]
    ring1
  constructor
  · exact Arithmetic.le_of_mul_le_mul_right_direct
      ((show (0 : Rational) * 2 = 0 by ring1).trans_le (closed.1.trans_eq first)) (by decide : (0 : Rational) < 2)
  · exact Arithmetic.le_of_mul_le_mul_right_direct
      ((show (0 : Rational) * 2 = 0 by ring1).trans_le (closed.2.trans_eq last)) (by decide : (0 : Rational) < 2)

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Equator

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point.Vector (scale)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Read the two actual ambient coordinates with the original face's true opposite-chart reflection. -/
def projection (face : Fin 8) (ambient : Vector3 Rational) : Point Rational :=
  if face.val < 4 then ⟨ambient.t, ambient.r⟩ else ⟨ambient.t, -ambient.r⟩

/-- The complete ambient projection retains the original face and its genuine opposite-y sign. -/
theorem projection_original (face : Fin 8) (ambient : Vector3 Rational) : projection face ambient =
    if face.val < 4 then ⟨ambient.t, ambient.r⟩ else ⟨ambient.t, -ambient.r⟩ := by rfl

/-- An original physical cell interior is its actual open spherical octant.

The unit sphere, original hemisphere and both strict projected quadrant
coordinates are retained. This region is defined from the original ambient
coordinates, independently of a tangent, coverage selector or turn sum.
-/
abbrev Interior (face : Fin 8) (ambient : Vector3 Rational) : Prop :=
  ambient.quadrance = 1 ∧ (if face.val < 4 then ambient.s < 0 else 0 < ambient.s) ∧
    0 < (Quadrant.unrotate (quadrant face) (projection face ambient)).x ∧
    0 < (Quadrant.unrotate (quadrant face) (projection face ambient)).y

/-- Both actual face charts project to the same original primary formula before positive clearing. -/
theorem projection_position (face : Fin 8) (point : Point Rational) :
    projection face (position face point) = ⟨(Stereographic.position point).t, (Stereographic.position point).r⟩ := by
  dsimp only [projection, position]
  by_cases primary : face.val < 4
  · simp only [-eq_self, -iff_self, ite_eq_left primary]
    rfl
  · simp only [-eq_self, -iff_self, ite_eq_right primary]
    rewrite [Opposite.position_reflection]
    apply Point.ext
    · rfl
    · change -(-(Stereographic.position point).r) = (Stereographic.position point).r
      ring1

/-- The actual projected face coordinates clear through the same original positive stereographic denominator. -/
theorem projection_scaled (face : Fin 8) (point : Point Rational) :
    scale (denominator.eval (Point.environment point)) (projection face (position face point)) = scale 2 point := by
  have original := position_coordinates_product point
  rewrite [projection_position]
  apply Point.ext
  · exact (show _ = (Stereographic.position point).t * denominator.eval (Point.environment point) by
      dsimp only [scale]; ring1).trans original.1
  · exact (show _ = (Stereographic.position point).r * denominator.eval (Point.environment point) by
      dsimp only [scale]; ring1).trans original.2

/-- Both original quadrant coordinates have their genuine positive chart-clearing products. -/
theorem projection_quadrant_products (face : Fin 8) (point : Point Rational) :
    (Quadrant.unrotate (quadrant face) (projection face (position face point))).x *
        denominator.eval (Point.environment point) = 2 * (Quadrant.unrotate (quadrant face) point).x ∧
      (Quadrant.unrotate (quadrant face) (projection face (position face point))).y *
        denominator.eval (Point.environment point) = 2 * (Quadrant.unrotate (quadrant face) point).y := by
  have original := congrArg (Quadrant.unrotate (quadrant face)) (projection_scaled face point)
  rewrite [Quadrant.unrotate_scale, Quadrant.unrotate_scale] at original
  constructor
  · exact (show _ = (scale (denominator.eval (Point.environment point))
      (Quadrant.unrotate (quadrant face) (projection face (position face point)))).x by
        dsimp only [scale]; ring1).trans (congrArg (fun value : Point Rational => value.x) original)
  · exact (show _ = (scale (denominator.eval (Point.environment point))
      (Quadrant.unrotate (quadrant face) (projection face (position face point)))).y by
        dsimp only [scale]; ring1).trans (congrArg (fun value : Point Rational => value.y) original)

/-- Strict original hemisphere membership is precisely the actual strict native disk condition. -/
theorem hemisphere_position (face : Fin 8) (point : Point Rational) :
    (if face.val < 4 then (position face point).s < 0 else 0 < (position face point).s) ↔
      radiusSquared.eval (Point.environment point) < 1 := by
  have lower : (Stereographic.position point).s < 0 ↔ radiusSquared.eval (Point.environment point) < 1 := by
    constructor
    · intro negative
      have actual := (position_height_product point).symm.trans_lt
        (Arithmetic.mul_neg_of_neg_of_pos_direct negative (denominator_positive point))
      exact Arithmetic.lt_of_sub_neg_direct actual
    · intro disk
      apply Arithmetic.lt_of_mul_lt_mul_right_direct (c := denominator.eval (Point.environment point)) _
        (denominator_positive point)
      exact ((position_height_product point).trans_lt (Arithmetic.sub_neg_direct disk)).trans_eq (by ring1)
  dsimp only [position]
  by_cases primary : face.val < 4
  · simp only [-eq_self, -iff_self, ite_eq_left primary]
    exact lower
  · simp only [-eq_self, -iff_self, ite_eq_right primary]
    rewrite [Opposite.position_reflection]
    constructor
    · intro positive
      exact lower.mp ((show (Stereographic.position point).s = -(-(Stereographic.position point).s) by
        ring1).trans_lt ((Arithmetic.neg_lt_neg_direct positive).trans_eq (by ring1)))
    · intro disk
      exact (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct (lower.mpr disk))

/-- Actual physical cell interior membership equals genuine native strict disk and quadrant membership.

Both directions use the original chart's unit reading and positive clearing.
No inverse-law argument or supplied tangent-sector membership replaces
these strict inequalities.
-/
theorem position_interior_iff (face : Fin 8) (point : Point Rational) :
    Interior face (position face point) ↔ Sector.StrictContains (quadrant face) point := by
  have products := projection_quadrant_products face point
  have coordinate (physical native : Rational)
      (original : physical * denominator.eval (Point.environment point) = 2 * native) :
      0 < physical ↔ 0 < native := by
    constructor
    · intro positive
      have actual := (Arithmetic.mul_pos_direct positive (denominator_positive point)).trans_eq original
      exact Arithmetic.pos_of_mul_pos_right_direct actual (by decide : (0 : Rational) ≤ 2)
    · intro positive
      have actual : 0 < denominator.eval (Point.environment point) * physical :=
        ((Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) positive).trans_eq original.symm).trans_eq
          (by ring1)
      exact Arithmetic.pos_of_mul_pos_right_direct actual (denominator_positive point).le
  constructor
  · intro physical
    exact ⟨(hemisphere_position face point).mp physical.2.1,
      (coordinate _ _ products.1).mp physical.2.2.1, (coordinate _ _ products.2).mp physical.2.2.2⟩
  · intro native
    exact ⟨position_unit face point, (hemisphere_position face point).mpr native.1,
      (coordinate _ _ products.1).mpr native.2.1, (coordinate _ _ products.2).mpr native.2.2⟩

/-- The same original hemisphere and quadrant tags identify the same original face. -/
private theorem face_unique : ∀ first last : Fin 8,
    (first.val < 4 ↔ last.val < 4) → quadrant first = quadrant last → first = last := by decide

/-- Distinct original physical cell interiors are genuinely disjoint.

Opposite hemispheres have incompatible strict heights. Within either
original hemisphere the same actual projected point cannot lie in two
strict coordinate quadrants. Unit-sphere membership remains an operand;
no tangent sector or winding assertion is used.
-/
theorem interior_disjoint (first last : Fin 8) (different : first ≠ last) (ambient : Vector3 Rational) :
    ¬ (Interior first ambient ∧ Interior last ambient) := by
  intro overlap
  have sameHemisphere (same : first.val < 4 ↔ last.val < 4)
      (sameProjection : projection last ambient = projection first ambient) : False := by
    have quadrants : quadrant first ≠ quadrant last := fun equal => different (face_unique first last same equal)
    let point := projection first ambient
    have before : Quadrant.Contains (quadrant first) point :=
      ⟨overlap.1.2.2.1.le, overlap.1.2.2.2.le⟩
    have after : Quadrant.Contains (quadrant last) point :=
      Eq.mp (congrArg (Quadrant.Contains (quadrant last)) sameProjection)
        ⟨overlap.2.2.2.1.le, overlap.2.2.2.2.le⟩
    have axes := Quadrant.intersection_axes (quadrant first) (quadrant last) point quadrants before after
    rcases (Quadrant.unrotate_axes (quadrant first) point).mpr axes with xZero | yZero
    · exact overlap.1.2.2.1.ne' xZero
    · exact overlap.1.2.2.2.ne' yZero
  have firstHeight := overlap.1.2.1
  have lastHeight := overlap.2.2.1
  by_cases firstPrimary : first.val < 4
  · simp only [-eq_self, -iff_self, ite_eq_left firstPrimary] at firstHeight
    by_cases lastPrimary : last.val < 4
    · exact sameHemisphere ⟨fun _ => lastPrimary, fun _ => firstPrimary⟩ (by
        dsimp only [projection]
        simp only [-eq_self, -iff_self, ite_eq_left firstPrimary, ite_eq_left lastPrimary]
        rfl)
    · simp only [-eq_self, -iff_self, ite_eq_right lastPrimary] at lastHeight
      exact (by decide : ¬ ((0 : Rational) < 0)) (lastHeight.trans firstHeight)
  · simp only [-eq_self, -iff_self, ite_eq_right firstPrimary] at firstHeight
    by_cases lastPrimary : last.val < 4
    · simp only [-eq_self, -iff_self, ite_eq_left lastPrimary] at lastHeight
      exact (by decide : ¬ ((0 : Rational) < 0)) (firstHeight.trans lastHeight)
    · exact sameHemisphere
        ⟨fun member => False.elim (firstPrimary member), fun member => False.elim (lastPrimary member)⟩ (by
          dsimp only [projection]
          simp only [-eq_self, -iff_self, ite_eq_right firstPrimary, ite_eq_right lastPrimary]
          rfl)

end Purelib.Geometry.Space.Sphere.Stereographic.Cells

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells.Equator

open Purelib.Data.Rat
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Dense
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Topology.Surface.Triangulation
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Distinct original incident occurrences differ in a genuine inward physical coordinate sign. -/
private theorem signs_separate : ∀ (axis : Quadrant) (first last : Index axis), first ≠ last →
    radialSign axis last = -radialSign axis first ∨ heightSign axis last = -heightSign axis first := by decide

/-- Strict physical gates identify the original occurrence retained by an arbitrary supplied rich query.

The query's actual original closed-cell membership gives its two weak
gates. A different original occurrence has the opposite transverse or
height sign, contradicting the supplied strict gate. Neither the query nor
its original inverse-coordinate payload is reconstructed.
-/
theorem strict_localize (axis : Quadrant) (ambient : Vector3 Rational) (value : Query axis ambient)
    (index : Index axis) (strict : 0 < gates axis index 0 ambient ∧ 0 < gates axis index 1 ambient) :
    value.index = index := by
  let selected := value.index
  have weak := gates_nonnegative axis selected ambient (covered_region axis ambient value)
  by_cases same : selected = index
  · exact same
  · have different : index ≠ selected := fun equal => same equal.symm
    rcases signs_separate axis index selected different with radial | height
    · have actual : gates axis selected 0 ambient = -gates axis index 0 ambient := by
        change radialSign axis selected * transverse axis ambient = -(radialSign axis index * transverse axis ambient)
        rewrite [radial]
        ring1
      have negative : gates axis selected 0 ambient < 0 := actual.trans_lt
        ((Arithmetic.neg_lt_neg_direct strict.1).trans_eq (show -(0 : Rational) = 0 by ring1))
      exact False.elim ((by decide : ¬ ((0 : Rational) < 0)) (weak.1.trans_lt negative))
    · have actual : gates axis selected 1 ambient = -gates axis index 1 ambient := by
        change heightSign axis selected * ambient.s = -(heightSign axis index * ambient.s)
        rewrite [height]
        ring1
      have negative : gates axis selected 1 ambient < 0 := actual.trans_lt
        ((Arithmetic.neg_lt_neg_direct strict.2).trans_eq (show -(0 : Rational) = 0 by ring1))
      exact False.elim ((by decide : ¬ ((0 : Rational) < 0)) (weak.2.trans_lt negative))

/-- The actual projected face coordinates read the same physical facing direction in its native axis. -/
private theorem facing_projection (axis : Quadrant) (face : Fin 8) (ambient : Vector3 Rational) :
    (Quadrant.unrotate (nativeAxis axis face) (projection face ambient)).x = facing axis ambient := by
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  dsimp only [nativeAxis, projection]
  by_cases primary : face.val < 4
  · simp only [-eq_self, -iff_self, ite_eq_left primary]
    rcases axes axis with rfl | rfl | rfl | rfl
    · change ambient.t = 1 * ambient.t + 0 * ambient.r
      ring1
    · change ambient.r = 0 * ambient.t + 1 * ambient.r
      ring1
    · change -ambient.t = -1 * ambient.t + 0 * ambient.r
      ring1
    · change -ambient.r = 0 * ambient.t + -1 * ambient.r
      ring1
  · simp only [-eq_self, -iff_self, ite_eq_right primary]
    rcases axes axis with rfl | rfl | rfl | rfl
    · change ambient.t = 1 * ambient.t + 0 * ambient.r
      ring1
    · change -(-ambient.r) = 0 * ambient.t + 1 * ambient.r
      ring1
    · change -ambient.t = -1 * ambient.t + 0 * ambient.r
      ring1
    · change -ambient.r = 0 * ambient.t + -1 * ambient.r
      ring1

/-- The native projected transverse coordinate retains the true opposite-chart reflection. -/
private theorem transverse_projection (axis : Quadrant) (face : Fin 8) (ambient : Vector3 Rational) :
    (Quadrant.unrotate (nativeAxis axis face) (projection face ambient)).y =
      if face.val < 4 then transverse axis ambient else -transverse axis ambient := by
  have axes : ∀ axis : Quadrant, axis = 0 ∨ axis = 1 ∨ axis = 2 ∨ axis = 3 := by decide
  dsimp only [nativeAxis, projection]
  by_cases primary : face.val < 4
  · simp only [-eq_self, -iff_self, ite_eq_left primary]
    rcases axes axis with rfl | rfl | rfl | rfl
    · change ambient.r = -0 * ambient.t + 1 * ambient.r
      ring1
    · change -ambient.t = -1 * ambient.t + 0 * ambient.r
      ring1
    · change -ambient.r = -0 * ambient.t + -1 * ambient.r
      ring1
    · change ambient.t = -(-1) * ambient.t + 0 * ambient.r
      ring1
  · simp only [-eq_self, -iff_self, ite_eq_right primary]
    rcases axes axis with rfl | rfl | rfl | rfl
    · change -ambient.r = -(-0 * ambient.t + 1 * ambient.r)
      ring1
    · change ambient.t = -(-1 * ambient.t + 0 * ambient.r)
      ring1
    · change -(-ambient.r) = -(-0 * ambient.t + -1 * ambient.r)
      ring1
    · change -ambient.t = -(-(-1) * ambient.t + 0 * ambient.r)
      ring1

/-- The same original corner reads its actual physical quadrant inequalities from facing and radial gates. -/
private theorem interior_coordinates (axis : Quadrant) (index : Index axis) (ambient : Vector3 Rational) :
    let point := projection (occurrence axis index).face ambient
    (Quadrant.unrotate (quadrant (occurrence axis index).face) point).x =
        (if (occurrence axis index).position.val = 1 then facing axis ambient else gates axis index 0 ambient) ∧
      (Quadrant.unrotate (quadrant (occurrence axis index).face) point).y =
        (if (occurrence axis index).position.val = 1 then gates axis index 0 ambient else facing axis ambient) := by
  dsimp only
  have first := facing_projection axis (occurrence axis index).face ambient
  have last := transverse_projection axis (occurrence axis index).face ambient
  have original := native_axis axis index
  by_cases initial : (occurrence axis index).position.val = 1
  · simp only [-eq_self, -iff_self, ite_eq_left initial] at original ⊢
    rewrite [original] at first last
    refine ⟨first, ?_⟩
    change _ = radialSign axis index * transverse axis ambient
    dsimp only [radialSign]
    by_cases primary : (occurrence axis index).face.val < 4
    · simp only [-eq_self, -iff_self, ite_eq_left primary, ite_eq_left initial] at last ⊢
      exact last.trans (by ring1)
    · simp only [-eq_self, -iff_self, ite_eq_right primary, ite_eq_left initial] at last ⊢
      exact last.trans (by ring1)
  · simp only [-eq_self, -iff_self, ite_eq_right initial] at original ⊢
    rewrite [original, Quadrant.unrotate_next] at first last
    refine ⟨?_, first⟩
    change _ = radialSign axis index * transverse axis ambient
    have actual := congrArg (fun scalar : Rational => -scalar) last
    apply (show _ = -(-((Quadrant.unrotate (quadrant (occurrence axis index).face)
      (projection (occurrence axis index).face ambient)).x)) by ring1).trans
    apply actual.trans
    dsimp only [radialSign]
    by_cases primary : (occurrence axis index).face.val < 4
    · simp only [-eq_self, -iff_self, ite_eq_left primary, ite_eq_right initial]
      ring1
    · simp only [-eq_self, -iff_self, ite_eq_right primary, ite_eq_right initial]
      ring1

/-- Strict original physical gates and the actual facing bound give the real original open spherical cell. -/
theorem interior_of_gates (axis : Quadrant) (index : Index axis) (ambient : Vector3 Rational)
    (unit : ambient.quadrance = 1) (positive : 0 < facing axis ambient)
    (strict : 0 < gates axis index 0 ambient ∧ 0 < gates axis index 1 ambient) :
    Cells.Interior (occurrence axis index).face ambient := by
  have coordinates := interior_coordinates axis index ambient
  have height : (if (occurrence axis index).face.val < 4 then ambient.s < 0 else 0 < ambient.s) := by
    have actual := strict.2
    change 0 < heightSign axis index * ambient.s at actual
    dsimp only [heightSign] at actual
    by_cases primary : (occurrence axis index).face.val < 4
    · simp only [-eq_self, -iff_self, ite_eq_left primary] at actual ⊢
      exact Arithmetic.lt_of_sub_pos_direct (actual.trans_eq (by ring1))
    · simp only [-eq_self, -iff_self, ite_eq_right primary] at actual ⊢
      exact actual.trans_eq (by ring1)
  refine ⟨unit, height, ?_, ?_⟩
  · rewrite [coordinates.1]
    by_cases initial : (occurrence axis index).position.val = 1
    · rewrite [ite_eq_left initial]
      exact positive
    · rewrite [ite_eq_right initial]
      exact strict.1
  · rewrite [coordinates.2]
    by_cases initial : (occurrence axis index).position.val = 1
    · rewrite [ite_eq_left initial]
      exact strict.1
    · rewrite [ite_eq_right initial]
      exact positive

/-- The arbitrary supplied original rich query retains genuine strict native disk and quadrant membership. -/
theorem strict_native (axis : Quadrant) (ambient : Vector3 Rational) (value : Query axis ambient)
    (index : Index axis) (positive : 0 < facing axis ambient)
    (strict : 0 < gates axis index 0 ambient ∧ 0 < gates axis index 1 ambient) :
    Sector.StrictContains (quadrant (occurrence axis index).face) value.supplied.coordinates := by
  let supplied := value.supplied
  let covered := value.covered
  have selected := strict_localize axis ambient value index strict
  have face : (occurrence axis index).face = covered.val :=
    (congrArg (fun original => (occurrence axis original).face) selected.symm).trans value.face_eq
  have actual := Coverage.position_eq covered
  have original : position (occurrence axis index).face supplied.coordinates = ambient :=
    (congrArg (fun face => position face supplied.coordinates) face).trans actual
  have unit : ambient.quadrance = 1 :=
    Eq.mp (congrArg (fun point : Vector3 Rational => point.quadrance = 1) actual)
      (position_unit covered.val supplied.coordinates)
  have physical := interior_of_gates axis index ambient unit positive strict
  exact (position_interior_iff (occurrence axis index).face supplied.coordinates).mp
    (Eq.mpr (congrArg (Cells.Interior (occurrence axis index).face) original) physical)

/-- Equal original incident face labels recover the same original bounded occurrence. -/
theorem occurrence_face_injective (axis : Quadrant) (first last : Index axis)
    (same : (occurrence axis first).face = (occurrence axis last).face) : first = last :=
  (choose_existing axis first).symm.trans ((congrArg (choose axis) same).trans (choose_existing axis last))

/-- Distinct original incident occurrences have independently disjoint physical cell interiors. -/
theorem interiors_disjoint (axis : Quadrant) (first last : Index axis) (different : first ≠ last)
    (ambient : Vector3 Rational) :
    ¬ (Cells.Interior (occurrence axis first).face ambient ∧ Cells.Interior (occurrence axis last).face ambient) :=
  Cells.interior_disjoint _ _ (fun same => different (occurrence_face_injective axis first last same)) ambient

/-- Positive original cleared quotient gates give the actual original physical cell interior.

The original positive chart denominator is retained when clearing each
literal gate. The actual source box supplies the independent facing bound;
no physical coverage query, inverse cache or selector is called here.
-/
theorem interior_of_quotient_gates (axis : Quadrant) (direction : Point Rational) (index : Index axis)
    (time : Rational) (inside : Domain axis (ray axis direction time))
    (strict : 0 < (numerator axis direction index 0).eval time / unitDenominator.eval time ∧
      0 < (numerator axis direction index 1).eval time / unitDenominator.eval time) :
    Cells.Interior (occurrence axis index).face (Stereographic.position (ray axis direction time)) := by
  have gatesStrict (side : Fin 2)
      (positive : 0 < (numerator axis direction index side).eval time / unitDenominator.eval time) :
      0 < gates axis index side (Stereographic.position (ray axis direction time)) := by
    rewrite [unitDenominator_eval, divide_one] at positive
    have cleared : 0 < denominator.eval (Point.environment (ray axis direction time)) *
        gates axis index side (Stereographic.position (ray axis direction time)) :=
      (positive.trans_eq (gates_cleared axis direction index side time).symm).trans_eq (by ring1)
    exact Arithmetic.pos_of_mul_pos_right_direct cleared (denominator_positive (ray axis direction time)).le
  exact interior_of_gates axis index _ (Stereographic.position_unit _)
    (box_facing axis _ inside) ⟨gatesStrict 0 strict.1, gatesStrict 1 strict.2⟩

/-- The same retained quotient caches and common-step radius bank exclude overlapping strict tangent gates.

Both physical interiors would occur at the single original chart-ray point
computed by the existing Atlas operation. Actual physical cell separation
excludes that overlap. The original numerator, derivative, denominator,
floor, six-cache entries and radius-bank equality remain operands.
-/
theorem strict_slopes_disjoint (axis : Quadrant) (direction : Point Rational) (saved : Bounds axis direction)
    (radii : VectorData Rational (Octahedron.orders (vertex axis)).corners.length)
    (radiiOriginal : radii = Chart.interiorRadii (slopes axis direction) (errors axis direction saved))
    (first last : Index axis) (different : first ≠ last) :
    ¬ ((0 < slopes axis direction first 0 ∧ 0 < slopes axis direction first 1) ∧
      (0 < slopes axis direction last 0 ∧ 0 < slopes axis direction last 1)) := by
  apply Chart.strict_gates_disjoint (chart axis) (ray axis direction) (rayRadius direction)
    (rayRadius_positive direction) (fun time positive small => ray_inside axis direction time positive.le small.le)
    (numerator axis direction) (fun _ _ => unitDenominator)
    (fun index side => Derivative.derivative (numerator axis direction index side))
    (fun _ _ => Derivative.derivative unitDenominator)
    (gateInterval direction) ⟨Basic.le_refl _, (rayRadius_positive direction).le⟩
    (fun _ positive small => ⟨positive.le, small.le⟩) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun index side => (saved.get index).get side) (fun _ _ => 1) (fun _ _ => by decide) ?_
    (slopes axis direction) (errors axis direction saved) ?_ (fun _ _ => rfl) (numerator_zero axis direction)
    radii radiiOriginal (fun index => Cells.Interior (occurrence axis index).face)
    (fun index time positive small before after =>
      interior_of_quotient_gates axis direction index time
        (ray_inside axis direction time positive.le small.le) ⟨before, after⟩)
    first last (interiors_disjoint axis first last different)
  · intro _ _ time _
    rewrite [unitDenominator_eval]
    decide
  · intro index side
    rewrite [numerator_derivative_zero, unitDenominator_eval, unitDenominator_derivative, numerator_zero]
    rewrite [show (1 : Rational) ^ 2 = 1 by decide, divide_one]
    ring1

end Purelib.Geometry.Space.Sphere.Stereographic.Cells.Equator

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- A reference coordinate retains its original native chart, covered face and supplied forward map.

Only the genuinely missing affine reference coordinate is additional data.
Its original triangle admission and exact native-point recovery relate it
to the same completed coverage tuple. This view carries no new chart,
physical coverage procedure, area programme or observation.
-/
abbrev ReferenceCoordinate {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient}
    (covered : Coverage chart) (forward : RationalMap) :=
  { point : Point Rational // Sector.Triangle.Contains (quadrant covered.val) point ∧
    forward.eval point = chart.coordinates }

namespace ReferenceCoordinate

variable {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient}
  (covered : Coverage chart) (forward inverse : RationalMap)
  (forwardOriginal : forward = Sector.Triangle.toSector (quadrant covered.val))
  (inverseOriginal : inverse = Sector.Triangle.fromSector (quadrant covered.val))

include inverseOriginal in
/-- The retained inverse map sends the same covered native point into its original affine reference triangle. -/
theorem inverse_contains : Sector.Triangle.Contains (quadrant covered.val) (inverse.eval chart.coordinates) := by
  have same := congrArg (fun map : RationalMap => map.eval chart.coordinates) inverseOriginal
  exact Eq.mpr (congrArg (Sector.Triangle.Contains (quadrant covered.val)) same)
    (Sector.Triangle.fromSector_contains (quadrant covered.val) chart.coordinates covered.contains)

include forwardOriginal inverseOriginal in
/-- The supplied original forward and inverse map values recover this same cached native coordinate. -/
theorem inverse_recovers : forward.eval (inverse.eval chart.coordinates) = chart.coordinates := by
  have first := congrArg (fun map : RationalMap => map.eval (inverse.eval chart.coordinates)) forwardOriginal
  have last := congrArg
    (fun map : RationalMap => (Sector.Triangle.toSector (quadrant covered.val)).eval (map.eval chart.coordinates))
    inverseOriginal
  exact first.trans (last.trans
    (Sector.Triangle.toSector_fromSector (quadrant covered.val) chart.coordinates covered.contains))

/-- Compute only the missing reference point using the supplied retained inverse map and original native cache. -/
def ofInverse : ReferenceCoordinate covered forward :=
  let original := chart.coordinates
  let point := inverse.eval original
  ⟨point, inverse_contains covered inverse inverseOriginal,
    inverse_recovers covered forward inverse forwardOriginal inverseOriginal⟩

/-- The complete missing-coordinate factory keeps its exact old parents and the same two map certificates. -/
theorem ofInverse_factory :
    ofInverse covered forward inverse forwardOriginal inverseOriginal =
      ⟨inverse.eval chart.coordinates, inverse_contains covered inverse inverseOriginal,
        inverse_recovers covered forward inverse forwardOriginal inverseOriginal⟩ := by rfl

/-- The new coordinate is exactly one evaluation of the retained inverse at the same stored native point. -/
theorem ofInverse_point :
    (ofInverse covered forward inverse forwardOriginal inverseOriginal).val = inverse.eval chart.coordinates := by rfl

/-- Any completed reference coordinate retains the original native chart's same ambient position. -/
theorem position (value : ReferenceCoordinate covered forward) :
    Cells.position covered.val (forward.eval value.val) = ambient :=
  (congrArg (Cells.position covered.val) value.property.2).trans covered.position_eq

end ReferenceCoordinate

/-- Adopt a complete saved reference coordinate before projecting any missing inverse-map work.

The supplied forward and inverse arrays retain their original quadrant
indices. A present whole coordinate cache is returned immediately. Only
the missing branch reads the original covered face, retained inverse row
and stored native coordinate. No original coverage, chart inverse,
dissection or programme constructor is invoked.
-/
def referenceOfCoverage (forward inverse : VectorData RationalMap 4)
    (forwardOriginal : ∀ index, forward.get index = Sector.Triangle.toSector index)
    (inverseOriginal : ∀ index, inverse.get index = Sector.Triangle.fromSector index)
    {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient} (covered : Coverage chart)
    (saved : Option (ReferenceCoordinate covered (forward.get (quadrant covered.val)))) :
    ReferenceCoordinate covered (forward.get (quadrant covered.val)) :=
  match saved with
  | some retained => retained
  | none =>
      let index := quadrant covered.val
      ReferenceCoordinate.ofInverse covered (forward.get index) (inverse.get index)
        (forwardOriginal index) (inverseOriginal index)

/-- Whole-cache adoption returns the supplied original coordinate without a face, map-row or native-point projection. -/
theorem referenceOfCoverage_some (forward inverse : VectorData RationalMap 4)
    (forwardOriginal : ∀ index, forward.get index = Sector.Triangle.toSector index)
    (inverseOriginal : ∀ index, inverse.get index = Sector.Triangle.fromSector index)
    {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient} (covered : Coverage chart)
    (retained : ReferenceCoordinate covered (forward.get (quadrant covered.val))) :
    referenceOfCoverage forward inverse forwardOriginal inverseOriginal covered (some retained) = retained := by rfl

/-- A missing reference cache uses the one retained inverse row at its same actual original face quadrant. -/
theorem referenceOfCoverage_none (forward inverse : VectorData RationalMap 4)
    (forwardOriginal : ∀ index, forward.get index = Sector.Triangle.toSector index)
    (inverseOriginal : ∀ index, inverse.get index = Sector.Triangle.fromSector index)
    {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient} (covered : Coverage chart) :
    referenceOfCoverage forward inverse forwardOriginal inverseOriginal covered none =
      ReferenceCoordinate.ofInverse covered (forward.get (quadrant covered.val))
        (inverse.get (quadrant covered.val)) (forwardOriginal _) (inverseOriginal _) := by rfl

end Purelib.Geometry.Space.Sphere.Stereographic.Cells

end

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Cells

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- Read the original primary or opposite physical inverse for the same bounded face occurrence. -/
def coordinates (face : Fin 8) (point : Vector3 Rational) : Point Rational :=
  if face.val < 4 then Stereographic.inverse point else Opposite.inverse point

/-- The complete inverse reader preserves the original face branch and original inverse functions. -/
theorem coordinates_original (face : Fin 8) (point : Vector3 Rational) :
    coordinates face point =
      if face.val < 4 then Stereographic.inverse point else Opposite.inverse point := by rfl

/-- The same original selected inverse recovers every native point at its original face position. -/
theorem coordinates_position (face : Fin 8) (point : Point Rational) :
    coordinates face (position face point) = point := by
  dsimp only [coordinates, position]
  by_cases primary : face.val < 4
  · rewrite [ite_eq_left primary, ite_eq_left primary]
    exact Stereographic.inverse_position point
  · rewrite [ite_eq_right primary, ite_eq_right primary]
    exact Opposite.inverse_position point

/-- A physical closed face retains its original hemisphere and original native sector membership.

The same original inverse is used only to state the native-cell condition.
This is a restriction of the actual hemisphere chart, not a new coverage
choice or a replacement of the original closed disk by a larger domain.
-/
abbrev Region (face : Fin 8) (point : Vector3 Rational) : Prop :=
  (if face.val < 4 then point.quadrance = 1 ∧ point.s ≤ 0
    else point.quadrance = 1 ∧ 0 ≤ point.s) ∧ Contains face (coordinates face point)

/-- Each original hemisphere chart restricts to its same actual closed native face.

The original primary/opposite position and inverse functions, original
hemisphere signs and original bounded face index remain the chart parents.
The domain is the original native cell, with no chart openness assumption.
-/
theorem chart (face : Fin 8) : Chart (position face) (coordinates face) (Contains face) (Region face) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point inside
    refine ⟨?_, ?_⟩
    · by_cases primary : face.val < 4
      · rewrite [ite_eq_left primary]
        have original := Stereographic.chart.image_mem point inside.1
        dsimp only [position]
        rewrite [ite_eq_left primary]
        exact original
      · rewrite [ite_eq_right primary]
        have original := Opposite.chart.image_mem point inside.1
        dsimp only [position]
        rewrite [ite_eq_right primary]
        exact original
    · exact Eq.mp (congrArg (Contains face) (coordinates_position face point).symm) inside
  · intro _ inside
    exact inside.2
  · intro point _
    exact coordinates_position face point
  · intro point inside
    by_cases primary : face.val < 4
    · have original := inside.1
      change (if face.val < 4 then point.quadrance = 1 ∧ point.s ≤ 0
        else point.quadrance = 1 ∧ 0 ≤ point.s) at original
      rewrite [ite_eq_left primary] at original
      dsimp only [position, coordinates]
      rewrite [ite_eq_left primary, ite_eq_left primary]
      exact Stereographic.chart.position_coordinates point original
    · have original := inside.1
      change (if face.val < 4 then point.quadrance = 1 ∧ point.s ≤ 0
        else point.quadrance = 1 ∧ 0 ≤ point.s) at original
      rewrite [ite_eq_right primary] at original
      dsimp only [position, coordinates]
      rewrite [ite_eq_right primary, ite_eq_right primary]
      exact Opposite.chart.position_coordinates point original

/-- The actual reference face chart composes the retained rational map with its same original physical cell chart. -/
theorem reference_chart (face : Fin 8) :
    Chart (fun point => position face ((Sector.Triangle.toSector (quadrant face)).eval point))
      (fun point => (Sector.Triangle.fromSector (quadrant face)).eval (coordinates face point))
      (Sector.Triangle.Contains (quadrant face)) (Region face) :=
  (chart face).compose (Sector.Triangle.chart (quadrant face))

namespace Coverage

/-- The face-selected physical inverse agrees with the same already retained native coordinate cache.

The original position equation and native inverse law prove this readback.
No coverage procedure, physical inverse or native selector is evaluated to
obtain another coordinate value.
-/
theorem coordinates_original {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient}
    (covered : Coverage chart) : Cells.coordinates covered.val ambient = chart.coordinates :=
  (congrArg (Cells.coordinates covered.val) covered.position_eq).symm.trans
    (Cells.coordinates_position covered.val chart.coordinates)

/-- The original completed face coverage tuple certifies that same original physical closed-cell region. -/
theorem region {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient}
    (covered : Coverage chart) : Region covered.val ambient :=
  Eq.mp (congrArg (Region covered.val) covered.position_eq)
    ((Cells.chart covered.val).image_mem chart.coordinates covered.contains)

end Coverage

namespace ReferenceCoordinate

/-- A retained reference coordinate is the actual composed chart inverse of its same original ambient point.

The existing whole reference cache, original native coverage coordinate and
supplied forward-map equation establish the composed inverse readback.
All coordinate evaluations occur in this proof only; no old query or
physical inverse is replayed by the cache adopter.
-/
theorem chart_coordinates {ambient : Vector3 Rational} {chart : Stereographic.Coverage ambient}
    (covered : Coverage chart) (forward : RationalMap)
    (forwardOriginal : forward = Sector.Triangle.toSector (quadrant covered.val))
    (retained : ReferenceCoordinate covered forward) :
    (Sector.Triangle.fromSector (quadrant covered.val)).eval
      (Cells.coordinates covered.val ambient) = retained.val := by
  have output : (Sector.Triangle.toSector (quadrant covered.val)).eval retained.val = chart.coordinates :=
    (congrArg (fun map : RationalMap => map.eval retained.val) forwardOriginal).symm.trans retained.property.2
  have recovered := Sector.Triangle.fromSector_toSector (quadrant covered.val) retained.val retained.property.1
  exact (congrArg (Sector.Triangle.fromSector (quadrant covered.val)).eval covered.coordinates_original).trans
    ((congrArg (Sector.Triangle.fromSector (quadrant covered.val)).eval output).symm.trans recovered)

end ReferenceCoordinate

end Purelib.Geometry.Space.Sphere.Stereographic.Cells

end
