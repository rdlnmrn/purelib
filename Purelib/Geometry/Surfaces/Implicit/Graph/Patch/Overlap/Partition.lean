module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Area
public import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability

/-! # Finite curvature transport on the original common triangle incidences -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_add sumFin_congr sumFin_mul_right sumFin_sub)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum le_maximum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data renaming Vector → FiniteEntries
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_neg_direct)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {triangles : List CoordinateTriangle}

set_option genInjectivity false in
/-- The ambient bracket lifts at the original shared vertices of a displayed triangle partition.

Both chart projections use this same cache and the same oriented
triangle incidences. Each shared vertex is lifted once at the specified
depth of the original source graph.
-/
public structure VertexLifts (patch : Patch equation sourceBox source)
    (mesh : CoordinateTriangulation triangles) (depth : Nat) where
  /-- The original ambient lifts in the shared vertex order. -/
  points : FiniteEntries (Fin 3 → Rational) mesh.vertices.length
  /-- Each vertex is in the source patch's original transverse parameter box. -/
  parameters : ∀ index, patch.parameterBox.Contains (mesh.coordinate index)
  /-- Each retained ambient lift is the source bracket at its same original parameter. -/
  points_eq : ∀ index, points index = patch.taggedLift depth (mesh.coordinate index)

namespace VertexLifts

variable {patch : Patch equation sourceBox source} {mesh : CoordinateTriangulation triangles} {depth : Nat}

/-- Lift every original vertex exactly once at the chosen depth into the same source patch. -/
public def prepare (patch : Patch equation sourceBox source) (mesh : CoordinateTriangulation triangles)
    (depth : Nat) (parameters : ∀ index, patch.parameterBox.Contains (mesh.coordinate index)) :
    VertexLifts patch mesh depth :=
  let saved := fun index => patch.prepareTaggedLift depth (mesh.coordinate index)
  ⟨vectorOfFn (fun index => (saved index).val), parameters, fun index =>
    (vectorOfFn_apply (fun index => (saved index).val) index).trans (saved index).property⟩

/-- Every retained vertex is an actual in-box point of the source graph's original ambient bracket. -/
public theorem inside (saved : VertexLifts patch mesh depth) (index : Fin mesh.vertices.length) :
    sourceBox.Contains (saved.points index) := by
  rw [saved.points_eq, patch.taggedLift_eq _ _ (saved.parameters index)]
  exact patch.liftAt_inside _ _ _

/-- The lift projects to the same retained original source vertex. -/
public theorem project (saved : VertexLifts patch mesh depth) (index : Fin mesh.vertices.length) :
    patch.project (saved.points index) = ⟨(mesh.coordinate index).re, (mesh.coordinate index).im⟩ := by
  rw [saved.points_eq, patch.taggedLift_eq _ _ (saved.parameters index), patch.liftAt_project]

/-- Project the retained original triangle occurrence into the specified original chart. -/
public def projectedFace (saved : VertexLifts patch mesh depth) (chart : Patch equation targetBox target)
    (face : Fin triangles.length) : CoordinateTriangle :=
  let slots := mesh.triangulation.faces face
  chart.projectedTriangle (saved.points slots.first) (saved.points slots.second) (saved.points slots.third)

/-- In the source chart the projected triangle is precisely the original displayed triangle. -/
public theorem projectedFace_source (saved : VertexLifts patch mesh depth) (face : Fin triangles.length) :
    saved.projectedFace patch face = triangles[face.val]'face.isLt := by
  have coordinates := mesh.face_coordinates face
  unfold projectedFace
  rw [projectedTriangle_eq, saved.project, saved.project, saved.project,
    coordinates.1, coordinates.2.1, coordinates.2.2]

/-- Read the oriented curvature term at the original source triangle's anchor. -/
public def sourceTerm (saved : VertexLifts patch mesh depth) {ranges : DerivativeRanges equation sourceBox}
    (jet : PolynomialJet ranges) (grid : QuarterPeriod.Quadrature) (face : Fin triangles.length) : Rational :=
  triangleArea (saved.projectedFace patch face) * patch.orientedFullTurnAt jet grid
    (saved.points (mesh.triangulation.faces face).first)

/-- Read the oriented term at the actual moved tag of the corresponding target triangle. -/
public def targetTerm (saved : VertexLifts patch mesh depth) (chart : Patch equation targetBox target)
    {ranges : DerivativeRanges equation targetBox} (jet : PolynomialJet ranges)
    (grid : QuarterPeriod.Quadrature) (face : Fin triangles.length) (targetDepth : Nat)
    (inside : targetBox.Contains (saved.points (mesh.triangulation.faces face).first)) : Rational :=
  let anchor := saved.points (mesh.triangulation.faces face).first
  let moved := chart.liftAt (chart.project anchor) (chart.project_inside inside) targetDepth
  triangleArea (saved.projectedFace chart face) * chart.orientedFullTurnAt jet grid moved

/-- The signed reading coefficient is the original source vertex lift with the original triangle area. -/
public theorem sourceTerm_eq (saved : VertexLifts patch mesh depth) {ranges : DerivativeRanges equation sourceBox}
    (jet : PolynomialJet ranges) (grid : QuarterPeriod.Quadrature) (face : Fin triangles.length) :
    saved.sourceTerm jet grid face = triangleArea (triangles[face.val]'face.isLt) *
      patch.orientedFullTurnAt jet grid (saved.points (mesh.triangulation.faces face).first) := by
  unfold sourceTerm
  rw [saved.projectedFace_source]

/-- The projected reading uses the target lift of the same original source anchor. -/
public theorem targetTerm_eq (saved : VertexLifts patch mesh depth) (chart : Patch equation targetBox target)
    {ranges : DerivativeRanges equation targetBox} (jet : PolynomialJet ranges)
    (grid : QuarterPeriod.Quadrature) (face : Fin triangles.length) (targetDepth : Nat)
    (inside : targetBox.Contains (saved.points (mesh.triangulation.faces face).first)) :
    let anchor := saved.points (mesh.triangulation.faces face).first
    let moved := chart.liftAt (chart.project anchor) (chart.project_inside inside) targetDepth
    saved.targetTerm chart jet grid face targetDepth inside =
      triangleArea (saved.projectedFace chart face) * chart.orientedFullTurnAt jet grid moved := (rfl)

/-- The original polynomial supplies a rational quadratic height error from two retained vertices. -/
public def heightAllowance (saved : VertexLifts patch mesh depth) (anchor tip : Fin mesh.vertices.length) :
    Rational :=
  let first := saved.points anchor
  let last := saved.points tip
  let radius := maximum (fun axis => (sourceBox.axis axis).magnitude)
  let diameter := maximum (fun axis => Fraction.abs (last axis - first axis))
  let coefficient := equation.secantWidthCoefficient radius
  (Fraction.abs (equation.eval last) + Fraction.abs (equation.eval first) +
    (coefficient 0 + coefficient 1 + coefficient 2) * diameter ^ 2) / patch.orientation.margin

/-- The original graph's finite Taylor estimate pays the retained vertices' height remainder. -/
public theorem abs_heightError_le (saved : VertexLifts patch mesh depth)
    (ranges : DerivativeRanges equation sourceBox) (anchor tip : Fin mesh.vertices.length) :
    Fraction.abs (sampleError ranges source (saved.points anchor) (saved.points tip)) ≤
      saved.heightAllowance anchor tip := by
  unfold heightAllowance
  exact abs_sampleError_le_quadratic ranges source (saved.inside anchor) (saved.inside tip)
    (le_maximum _) (le_maximum _) patch.orientation.margin_pos
    (patch.orientation.margin_le_abs (patch.gradient_pivot_mem ranges (saved.inside anchor))) le_rfl le_rfl

/-- Pay one actual common face using both finite height remainders and the independent target tag budget. -/
public theorem abs_face_sub_le (saved : VertexLifts patch mesh depth) (chart : Patch equation targetBox target)
    {sourceRanges : DerivativeRanges equation sourceBox} {targetRanges : DerivativeRanges equation targetBox}
    (firstJet : PolynomialJet sourceRanges) (lastJet : PolynomialJet targetRanges)
    (variation : PolynomialJet.PeriodVariation lastJet target) (grid : QuarterPeriod.Quadrature)
    (face : Fin triangles.length) (targetDepth : Nat)
    (inside : targetBox.Contains (saved.points (mesh.triangulation.faces face).first))
    {movement : Rational} (movementNonnegative : 0 ≤ movement)
    (movementPaid : let anchor := saved.points (mesh.triangulation.faces face).first
      variation.spatial * chart.liftAtAllowance (Fraction.abs (equation.eval anchor)) targetDepth target ^ 2 ≤
        (grid.fullTurnDenominator * movement) ^ 2) :
    let slots := mesh.triangulation.faces face
    let anchor := saved.points slots.first
    let left := saved.points slots.second
    let right := saved.points slots.third
    let firstArea := triangleArea (saved.projectedFace patch face)
    let lastArea := triangleArea (saved.projectedFace chart face)
    let firstDefect := (patch.orientedFullTurnDefectAt firstJet anchor (saved.inside slots.first) grid).val
    let lastDefect := (chart.orientedFullTurnDefectAt lastJet anchor inside grid).val
    let lastValue := chart.orientedFullTurnAt lastJet grid anchor
    let areaFee := patch.transitionChordAllowance chart sourceRanges anchor left right
      (saved.heightAllowance slots.first slots.second) (saved.heightAllowance slots.first slots.third)
    Fraction.abs (saved.targetTerm chart lastJet grid face targetDepth inside - saved.sourceTerm firstJet grid face) ≤
      Fraction.abs lastArea * (movement + Fraction.abs lastDefect) +
        areaFee * Fraction.abs (lastValue - lastDefect) + Fraction.abs firstArea * Fraction.abs firstDefect := by
  let slots := mesh.triangulation.faces face
  exact abs_projectedTriangle_curvature_sub_le patch chart firstJet lastJet variation grid
    (saved.points slots.first) (saved.points slots.second) (saved.points slots.third) (saved.inside slots.first) inside
    (saved.abs_heightError_le sourceRanges slots.first slots.second)
    (saved.abs_heightError_le sourceRanges slots.first slots.third)
    le_rfl targetDepth movementNonnegative movementPaid

/-- The omitted original face slots retain their original absolute signed area in each chart plane. -/
public def boundaryArea (saved : VertexLifts patch mesh depth) (chart : Patch equation targetBox target)
    (keep : Fin triangles.length → Bool) : Rational :=
  sumFin (fun face => if keep face then 0 else Fraction.abs (triangleArea (saved.projectedFace chart face)))

/-- Sum the actual paired finite terms with separate source and target boundary costs.

The same original face index keeps the two triangle projections and
the target tag obtained by the retained original target bracket. A
kept face uses its local chart-change fee. An omitted face retains
its actual signed contribution on each side, bounded by that chart's
original coefficient enclosure and original projected area.
-/
public theorem abs_curvature_sub_le (saved : VertexLifts patch mesh depth) (chart : Patch equation targetBox target)
    {sourceRanges : DerivativeRanges equation sourceBox} {targetRanges : DerivativeRanges equation targetBox}
    (firstJet : PolynomialJet sourceRanges) (lastJet : PolynomialJet targetRanges)
    (grid : QuarterPeriod.Quadrature) (targetDepth : Nat)
    (inside : ∀ face, targetBox.Contains (saved.points (mesh.triangulation.faces face).first))
    (keep : Fin triangles.length → Bool) (fee : Fin triangles.length → Rational)
    (paired : ∀ face, keep face = true →
      Fraction.abs (saved.targetTerm chart lastJet grid face targetDepth (inside face) -
        saved.sourceTerm firstJet grid face) ≤ fee face) :
    Fraction.abs (sumFin (fun face => saved.targetTerm chart lastJet grid face targetDepth (inside face)) -
      sumFin (saved.sourceTerm firstJet grid)) ≤
      sumFin (fun face => if keep face then fee face else 0) +
        saved.boundaryArea patch keep * (patch.curvatureRange firstJet grid).val.magnitude +
        saved.boundaryArea chart keep * (chart.curvatureRange lastJet grid).val.magnitude := by
  let left := saved.sourceTerm firstJet grid
  let right := fun face => saved.targetTerm chart lastJet grid face targetDepth (inside face)
  let leftMag := (patch.curvatureRange firstJet grid).val.magnitude
  let rightMag := (chart.curvatureRange lastJet grid).val.magnitude
  let selected := fun face => if keep face then fee face else 0
  let firstOmission := fun face =>
    (if keep face then 0 else Fraction.abs (triangleArea (saved.projectedFace patch face))) * leftMag
  let lastOmission := fun face =>
    (if keep face then 0 else Fraction.abs (triangleArea (saved.projectedFace chart face))) * rightMag
  have perFace (face : Fin triangles.length) :
      Fraction.abs (right face - left face) ≤ selected face + firstOmission face + lastOmission face := by
    unfold selected firstOmission lastOmission
    by_cases decision : keep face = true
    · rw [ite_eq_left decision, ite_eq_left decision, ite_eq_left decision, zero_mul, zero_mul, add_zero, add_zero]
      exact paired face decision
    · rw [ite_eq_right decision, ite_eq_right decision, ite_eq_right decision, zero_add]
      have leftBound : Fraction.abs (left face) ≤
          Fraction.abs (triangleArea (saved.projectedFace patch face)) * leftMag := by
        unfold left sourceTerm
        rw [abs_mul_direct]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct
          (patch.orientedFullTurnAt_abs_le_magnitude firstJet grid (saved.inside _))
          (Arithmetic.abs_nonneg_direct _)
      have rightBound : Fraction.abs (right face) ≤
          Fraction.abs (triangleArea (saved.projectedFace chart face)) * rightMag := by
        unfold right targetTerm
        rw [abs_mul_direct]
        exact Arithmetic.mul_le_mul_of_nonneg_left_direct
          (chart.orientedFullTurnAt_abs_le_magnitude lastJet grid (chart.liftAt_inside _ _ _))
          (Arithmetic.abs_nonneg_direct _)
      rw [sub_eq_add_neg]
      apply (abs_add_le_direct _ _).trans
      rw [abs_neg_direct, add_comm]
      exact Arithmetic.add_le_add_direct leftBound rightBound
  change Fraction.abs (sumFin right - sumFin left) ≤
    sumFin selected + saved.boundaryArea patch keep * leftMag + saved.boundaryArea chart keep * rightMag
  rw [← sumFin_sub, boundaryArea, boundaryArea, ← sumFin_mul_right, ← sumFin_mul_right,
    ← sumFin_add, ← sumFin_add]
  exact (abs_sumFin_le _).trans (sumFin_le perFace)

end VertexLifts

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
