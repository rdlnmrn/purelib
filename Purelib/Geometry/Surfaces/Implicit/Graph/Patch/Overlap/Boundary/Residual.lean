module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Envelope
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Retag
public import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Geometry.Triangles.BoxRefinement.Halfspaces.Area.Refinement
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.AbsoluteArea
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring
import Purelib.Geometry.Triangles.SignedArea

/-! # Pay an independently triangulated target residue by its original projected envelope -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge.Bound

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open BoxRefinement.AreaAlignment (BoundaryInspection inspectSegments)
open ClippedTriangle.Fan (absoluteAreaSum absoluteAreaSum_append)
open Purelib.Geometry.Triangles.SignedArea (coordinateTriangleArea)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {patch : Patch equation sourceBox source} {triangle : Triangle} {side : Fin 3}
  {edge : Subedge patch triangle side} {ranges : DerivativeRanges equation sourceBox} {residual : Rational}

/-- The actual ordered strip triangles over the original projected endpoints. -/
@[expose] public def faces (saved : Bound edge ranges residual) (chart : Patch equation targetBox target) :
    List CoordinateTriangle :=
  AffineStrip.faces (fixedAxis source target) (chart.project edge.start) (chart.project edge.finish) saved.radius

/-- Check the unmatched target atoms and the displayed complementary fillers against this exact strip boundary.

The existing segment checker retains its actual directed residue and
fallback refinement. Both independent inputs stay in their original
order, with the complementary pieces after the original unmatched atoms.
-/
public def inspectResidual (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    (debt fillers : List CoordinateTriangle) : BoundaryInspection (debt ++ fillers) (saved.faces chart) :=
  inspectSegments (debt ++ fillers) (saved.faces chart)

/-- The exact signed area of the three vertices of one retained coordinate occurrence. -/
private def signedArea (face : CoordinateTriangle) : Rational :=
  coordinateTriangleArea face.first face.second face.third

/-- A single orientation means each absolute weight is the signed weight times the same unit. -/
private theorem absoluteAreaSum_eq_of_sign (faces : List CoordinateTriangle) (factor : Rational)
    (unit : Fraction.abs factor = 1)
    (orientation : ∀ face ∈ faces, 0 ≤ factor * signedArea face) :
    absoluteAreaSum faces = factor * CoordinateFan.areaSum faces := by
  induction faces with
  | nil =>
    change (0 : Rational) = factor * 0
    rw [mul_zero]
  | cons first tail ih =>
    change Fraction.abs (signedArea first) + absoluteAreaSum tail =
      factor * (signedArea first + CoordinateFan.areaSum tail)
    have head : Fraction.abs (signedArea first) = factor * signedArea first := by
      calc
        _ = Fraction.abs (factor * signedArea first) := by rw [abs_mul_direct, unit, one_mul]
        _ = _ := abs_of_nonnegative (orientation first List.mem_cons_self)
    rw [head, ih (fun face member => orientation face (List.mem_cons_of_mem first member))]
    ring1

/-- The absolute area of any actual retained triangle bank is nonnegative. -/
private theorem absoluteAreaSum_nonnegative : ∀ faces : List CoordinateTriangle, 0 ≤ absoluteAreaSum faces
  | [] => le_rfl
  | first :: tail =>
    (show (0 : Rational) = 0 + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Arithmetic.abs_nonneg_direct (signedArea first))
        (absoluteAreaSum_nonnegative tail))

/-- A matched original directed strip boundary pays all independently retained unmatched atom weights.

The exact segment receipt checks the actual atoms plus fillers against
the strip's two original faces. The supplied orientation certifies that
these pieces cannot cancel in the mass calculation. The resulting
bound is the computed strip area, even when the atom diagonals differ.
-/
public theorem residual_absoluteArea_le (saved : Bound edge ranges residual) (chart : Patch equation targetBox target)
    {debt fillers : List CoordinateTriangle} (check : BoundaryInspection (debt ++ fillers) (saved.faces chart))
    (matched : check.residual = []) (factor : Rational) (unit : factor = 1 ∨ factor = -1)
    (orientation : ∀ face ∈ debt ++ fillers,
      0 ≤ factor * coordinateTriangleArea face.first face.second face.third) :
    absoluteAreaSum debt ≤ saved.area chart := by
  have absUnit : Fraction.abs factor = 1 := by rcases unit with rfl | rfl <;> decide +kernel
  have total := absoluteAreaSum_eq_of_sign (debt ++ fillers) factor absUnit orientation
  have align := check.area_eq matched
  have original : saved.area chart = Fraction.abs (CoordinateFan.areaSum (saved.faces chart)) :=
    saved.area_eq chart
  have monotone : absoluteAreaSum debt ≤ absoluteAreaSum (debt ++ fillers) := by
    rw [absoluteAreaSum_append]
    exact (show absoluteAreaSum debt = absoluteAreaSum debt + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct le_rfl (absoluteAreaSum_nonnegative fillers))
  calc
    _ ≤ absoluteAreaSum (debt ++ fillers) := monotone
    _ = factor * CoordinateFan.areaSum (saved.faces chart) := by rw [total, align]
    _ ≤ saved.area chart := by
      rw [original]
      calc
        _ ≤ Fraction.abs (factor * CoordinateFan.areaSum (saved.faces chart)) := Basic.le_max_left _ _
        _ = _ := by rw [abs_mul_direct, absUnit, one_mul]

/-- Read the exact absolute occurrence mass in the same finite order as the original list. -/
private theorem absoluteAreaSum_indexed : ∀ pieces : List CoordinateTriangle,
    absoluteAreaSum pieces = sumFin (fun index : Fin pieces.length => Fraction.abs (signedArea (pieces.get index)))
  | [] => (rfl)
  | first :: tail => by
    rw [sumFin_succ]
    change Fraction.abs (signedArea first) + absoluteAreaSum tail =
      Fraction.abs (signedArea first) +
        sumFin (fun index : Fin tail.length => Fraction.abs (signedArea (tail.get index)))
    exact congrArg (Fraction.abs (signedArea first) + ·) (absoluteAreaSum_indexed tail)

/-- Pay the actual independently retained signed boundary tags using the original strip area.

Each unmatched triangle keeps its own target tag and signed area. The
complementary fillers occur only in the exact geometric boundary check.
Their weights do not enter the returned signed curvature allowance.
-/
public theorem abs_residual_reading_le (saved : Bound edge ranges residual)
    (chart : Patch equation targetBox target) {debt fillers : List CoordinateTriangle}
    (check : BoundaryInspection (debt ++ fillers) (saved.faces chart)) (matched : check.residual = [])
    (factor : Rational) (unit : factor = 1 ∨ factor = -1)
    (orientation : ∀ face ∈ debt ++ fillers,
      0 ≤ factor * coordinateTriangleArea face.first face.second face.third)
    {derivatives : DerivativeRanges equation targetBox} (jet : PolynomialJet derivatives)
    (grid : QuarterPeriod.Quadrature) (tag : Fin debt.length → Fin 3 → Rational)
    (inside : ∀ index, targetBox.Contains (tag index)) :
    Fraction.abs (sumFin (fun index =>
      let face := debt.get index
      coordinateTriangleArea face.first face.second face.third * chart.orientedFullTurnAt jet grid (tag index))) ≤
      saved.area chart * (chart.curvatureRange jet grid).val.magnitude := by
  let areas := fun index : Fin debt.length => signedArea (debt.get index)
  let values := fun index => chart.orientedFullTurnAt jet grid (tag index)
  let magnitude := (chart.curvatureRange jet grid).val.magnitude
  have paid (index : Fin debt.length) : Fraction.abs (areas index * values index) ≤
      Fraction.abs (areas index) * magnitude := by
    rw [abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (chart.orientedFullTurnAt_abs_le_magnitude jet grid (inside index)) (Arithmetic.abs_nonneg_direct _)
  have cumulative : Fraction.abs (sumFin (fun index => areas index * values index)) ≤
      absoluteAreaSum debt * magnitude := by
    rw [absoluteAreaSum_indexed, ← sumFin_mul_right]
    exact (abs_sumFin_le _).trans (sumFin_le paid)
  exact cumulative.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
    (saved.residual_absoluteArea_le chart check matched factor unit orientation)
    (chart.curvatureRange jet grid).val.magnitude_nonneg)

/-- Pay an entire finite assigned boundary residue by the sum of its actual original strip areas.

The directed area checks use each original assigned atom bank and its
own displayed fillers. Each atom keeps its tag and contributes its
original signed weight once, within its assigned strip occurrence.
-/
public theorem abs_sum_residual_readings_le {count : Nat} {triangles : Fin count → Triangle}
    {sides : Fin count → Fin 3} {edges : ∀ index, Subedge patch (triangles index) (sides index)}
    (saved : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target)
    (debt fillers : Fin count → List CoordinateTriangle)
    (checked : ∀ index, BoundaryInspection (debt index ++ fillers index) ((saved index).faces chart))
    (matched : ∀ index, (checked index).residual = [])
    (factor : Fin count → Rational) (unit : ∀ index, factor index = 1 ∨ factor index = -1)
    (orientation : ∀ index face, face ∈ debt index ++ fillers index →
      0 ≤ factor index * coordinateTriangleArea face.first face.second face.third)
    {derivatives : DerivativeRanges equation targetBox} (jet : PolynomialJet derivatives)
    (grid : QuarterPeriod.Quadrature) (tag : ∀ index, Fin (debt index).length → Fin 3 → Rational)
    (inside : ∀ index atom, targetBox.Contains (tag index atom)) :
    Fraction.abs (sumFin (fun index => sumFin (fun atom =>
      let face := (debt index).get atom
      coordinateTriangleArea face.first face.second face.third *
        chart.orientedFullTurnAt jet grid (tag index atom)))) ≤
      sumFin (fun index => (saved index).area chart) * (chart.curvatureRange jet grid).val.magnitude := by
  rw [← sumFin_mul_right]
  exact (abs_sumFin_le _).trans (sumFin_le (fun index =>
    (saved index).abs_residual_reading_le chart (checked index) (matched index) (factor index)
      (unit index) (orientation index) jet grid (tag index) (inside index)))

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge.Bound
