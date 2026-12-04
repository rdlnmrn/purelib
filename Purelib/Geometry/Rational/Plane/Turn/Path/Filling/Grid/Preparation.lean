module

public import Purelib.RationalFunctions.Multivariate.Composition.Guarded

import Purelib.Geometry.Rational.Plane.Turn.Path.Differential
import Purelib.Geometry.Rational.Plane.Turn.Path.CoordinateBound
public import Purelib.Polynomial.Multivariate.Rational.Partial
import Purelib.Polynomial.Ascending.Rational.Dense
import Purelib.Polynomial.Multivariate.Rational.Restriction

public import Purelib.Geometry.Rational.Plane.Turn.Path.Filling
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.HalfPlane
import Purelib.Polynomial.Clearance.Pair.Basic
import Purelib.Geometry.Plane.Point.Vector.Pivot
public import Purelib.Polynomial.Multivariate.Rational.Bounds
import Purelib.Polynomial.Multivariate.Rational.Dense
import Purelib.Data.Vector.Basic
import Purelib.Integration.Partition.Interval.Chain
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
public import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
public import Purelib.Data.List.Deduplicate
public import Purelib.Data.Fin.Bijection.Decomposition
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.List.Membership
import Purelib.Data.List.Attach
import Purelib.Data.List.Map
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.OfFn.Blocks
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Nodup
import Purelib.Data.List.Pairwise
import Purelib.Data.Fin.Cardinality
import Purelib.Topology.Surface.Triangulation.Link
public import Purelib.Topology.Surface.Triangulation.Link.Orbit
import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Topology.Surface.Triangulation.Quadrilateral
public import Purelib.Geometry.Rational.Affine
import Purelib.Polynomial.Dense.Rational.Substitution.Affine
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Affine
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Reversal
import Purelib.Algebra.Semiring.Normalization
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Topology.Mesh.CoordinateTriangulation
import Purelib.Topology.Mesh.CoordinateTriangulation.Corners
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Tactic.Ring
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Quantitatively prepared polynomial image grids

The original polynomial coefficient banks determine a finite refinement depth.
Every actual dyadic leaf inherits the same true positive image floor and has
image displacement below its quarter-floor pivot budget. Original polynomial
edge and comparison caches retain the physical grid occurrences separately.
-/

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Gaussian
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Mesh (CoordinateTriangulation)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Energy
open Purelib.Integration.Partition renaming Interval → EndpointInterval
open Purelib.Data.List
open Purelib.Data.Fin (block Bijection)
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial.Bounds (Horner)
open Purelib.Polynomial.Clearance.Pair.Basic (Certificate)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData
open Purelib.Topology.Surface.Triangulation
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison Reversal)
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Approximation.Rational.Geometric
open Purelib.Algebra.Semiring.Normalization (product_pow)

/-- Read both retained original polynomial coordinates at the same original physical parameter point. -/
@[expose] def image (horizontal vertical : Sparse Rational 2) (point : Canonical) : Point Rational :=
  let environment := Point.environment (⟨point.re, point.im⟩ : Point Rational)
  ⟨horizontal.eval environment, vertical.eval environment⟩

/-- Each original physical parameter coordinate obeys the same retained box quadrance bound. -/
private theorem coordinate_sq_le (box : Box) (point : Canonical) (inside : box.Contains point) (index : Fin 2) :
    Point.environment (⟨point.re, point.im⟩ : Point Rational) index ^ 2 ≤ box.normSqBound := by
  have total := Box.normSq_le_normSqBound inside
  change point.re ^ 2 + point.im ^ 2 ≤ box.normSqBound at total
  by_cases first : index.val = 0
  · change (if index.val = 0 then point.re else point.im) ^ 2 ≤ _
    rewrite [ite_eq_left first]
    exact (le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct point.im)).trans total
  · change (if index.val = 0 then point.re else point.im) ^ 2 ≤ _
    rewrite [ite_eq_right first]
    exact (le_add_of_nonneg_left (Arithmetic.sq_nonneg_direct point.re)).trans total

/-- Each actual parameter displacement square is bounded by the same original full squared distance. -/
private theorem coordinate_difference_sq_le (first last : Canonical) (index : Fin 2) :
    (Point.environment (⟨first.re, first.im⟩ : Point Rational) index -
      Point.environment (⟨last.re, last.im⟩ : Point Rational) index) ^ 2 ≤ Norm.Basic.normSq (first - last) := by
  change ((if index.val = 0 then first.re else first.im) -
    (if index.val = 0 then last.re else last.im)) ^ 2 ≤
      (first.re - last.re) ^ 2 + (first.im - last.im) ^ 2
  by_cases selected : index.val = 0
  · rewrite [ite_eq_left selected, ite_eq_left selected]
    exact le_add_of_nonneg_right (Arithmetic.sq_nonneg_direct (first.im - last.im))
  · rewrite [ite_eq_right selected, ite_eq_right selected]
    exact le_add_of_nonneg_left (Arithmetic.sq_nonneg_direct (first.re - last.re))

/-- The actual supplied coefficient-cache slopes bound the original vector's full squared displacement. -/
theorem image_difference_sq_le (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (first last : Canonical) (firstInside : box.Contains first) (lastInside : box.Contains last) :
    ((image horizontal vertical first).x - (image horizontal vertical last).x) ^ 2 +
      ((image horizontal vertical first).y - (image horizontal vertical last).y) ^ 2 ≤
        (horizontalBounds.slope + verticalBounds.slope) * Norm.Basic.normSq (first - last) := by
  have distance : 0 ≤ Norm.Basic.normSq (first - last) := Norm.Basic.normSq_nonneg _
  have firstBound := coordinate_sq_le box first firstInside
  have lastBound := coordinate_sq_le box last lastInside
  have differences := coordinate_difference_sq_le first last
  have horizontalPaid := Sparse.Bounds.difference_sq_le horizontal box.normSqBound _ box.normSqBound_nonneg distance
    _ _ firstBound lastBound differences
  have verticalPaid := Sparse.Bounds.difference_sq_le vertical box.normSqBound _ box.normSqBound_nonneg distance
    _ _ firstBound lastBound differences
  rewrite [← horizontal_eq] at horizontalPaid
  rewrite [← vertical_eq] at verticalPaid
  exact (Arithmetic.add_le_add_direct horizontalPaid verticalPaid).trans_eq (by ring1)

/-- Compute a finite original dyadic depth from the supplied actual coefficient slopes and true positive floor. -/
def depth (box : Box) (horizontalBounds verticalBounds : Horner) (floor : Rational) : Nat :=
  Search.firstQuarterBelow
    ((horizontalBounds.slope + verticalBounds.slope) * PreparedBoxPartitions.span box ^ 2) 0 (floor / 4)

/-- The computed depth makes every retained original leaf's image diameter smaller than the actual pivot budget. -/
theorem leaf_image_displacement (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells (depth box horizontalBounds verticalBounds floor) box)
    (first last : Canonical) (firstInside : leaf.Contains first) (lastInside : leaf.Contains last) :
    ((image horizontal vertical first).x - (image horizontal vertical last).x) ^ 2 +
      ((image horizontal vertical first).y - (image horizontal vertical last).y) ^ 2 < floor / 4 := by
  have horizontalNonnegative := (Sparse.Bounds.nonnegative horizontal box.normSqBound box.normSqBound_nonneg).2
  have verticalNonnegative := (Sparse.Bounds.nonnegative vertical box.normSqBound box.normSqBound_nonneg).2
  rewrite [← horizontal_eq] at horizontalNonnegative
  rewrite [← vertical_eq] at verticalNonnegative
  have modulusNonnegative := add_nonneg horizontalNonnegative verticalNonnegative
  have refined := PreparedBoxPartitions.cells_refine _ box member
  have difference := image_difference_sq_le box horizontal vertical horizontalBounds verticalBounds
    horizontal_eq vertical_eq first last (refined.contains firstInside) (refined.contains lastInside)
  have diameter := (Box.normSq_sub_le_diagonalSq firstInside lastInside).trans
    (PreparedBoxPartitions.diagonalSq_le_span_sq leaf)
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct diameter modulusNonnegative
  have actualSpan := PreparedBoxPartitions.cells_span _ box member
  have halfSquare (stage : Nat) : ((1 / 2 : Rational) ^ stage) ^ 2 = (1 / 4 : Rational) ^ stage := by
    rewrite [pow_two, ← product_pow, show (1 / 2 : Rational) * (1 / 2) = 1 / 4 by decide]
    rfl
  have spanSquare : PreparedBoxPartitions.span leaf ^ 2 = PreparedBoxPartitions.span box ^ 2 *
      (1 / 4 : Rational) ^ depth box horizontalBounds verticalBounds floor := by
    rewrite [actualSpan, product_pow, halfSquare]
    rfl
  have small := Search.firstQuarterBelow_accurate
    ((horizontalBounds.slope + verticalBounds.slope) * PreparedBoxPartitions.span box ^ 2)
    (Arithmetic.mul_nonneg_direct modulusNonnegative (Arithmetic.sq_nonneg_direct _)) 0 (floor / 4)
    (Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct positive (by decide))
  have same : (horizontalBounds.slope + verticalBounds.slope) * PreparedBoxPartitions.span leaf ^ 2 =
      quarterRadius
        ((horizontalBounds.slope + verticalBounds.slope) * PreparedBoxPartitions.span box ^ 2)
        (depth box horizontalBounds verticalBounds floor) := by
    rewrite [spanSquare, quarterRadius_eq_mul_pow]
    ring1
  exact (difference.trans paid).trans_lt (same.trans_lt small)

/-- Restrict both original polynomial coordinates along the same retained affine parameter segment. -/
def segment (horizontal vertical : Sparse Rational 2) (first last : Canonical) : PolynomialEdge :=
  let abscissa := Substitution.Affine.linear first.re (last.re - first.re)
  let ordinate := Substitution.Affine.linear first.im (last.im - first.im)
  let coordinates : VectorData CoordinatePolynomial 2 := .cons abscissa (.cons ordinate .nil)
  let realPart := horizontal.toDense coordinates
  let imagPart := vertical.toDense coordinates
  ⟨realPart, imagPart, 0, 1⟩

/-- Both endpoints of the original polynomial image segment are its retained unit parameters. -/
theorem segment_unit (horizontal vertical : Sparse Rational 2) (first last : Canonical) :
    (segment horizontal vertical first last).start = 0 ∧ (segment horizontal vertical first last).stop = 1 :=
  ⟨rfl, rfl⟩

/-- The same actual coordinate tables retain the original affine physical segment point. -/
private theorem segment_coordinates (first last : Canonical) (time : Rational) (index : Fin 2) :
    ((.cons (Substitution.Affine.linear first.re (last.re - first.re))
      (.cons (Substitution.Affine.linear first.im (last.im - first.im)) .nil) :
        VectorData CoordinatePolynomial 2) index).eval time =
    Point.environment
      (⟨(Affine.line first (last - first) time).re,
        (Affine.line first (last - first) time).im⟩ : Point Rational) index := by
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) index
  · change (Substitution.Affine.linear first.re (last.re - first.re)).eval time = _
    rewrite [Substitution.Affine.linear_eval]
    change _ = first.re + (time * (last.re - first.re) - 0 * (last.im - first.im))
    ring1
  · change (Substitution.Affine.linear first.im (last.im - first.im)).eval time = _
    rewrite [Substitution.Affine.linear_eval]
    change _ = first.im + (time * (last.im - first.im) + 0 * (last.re - first.re))
    ring1

/-- The actual retained polynomial segment reads the original image at its true affine parameter point. -/
theorem segment_value (horizontal vertical : Sparse Rational 2) (first last : Canonical) (time : Rational) :
    value (segment horizontal vertical first last) (1 : Rational) time =
      ⟨(image horizontal vertical (Affine.line first (last - first) time)).x,
        (image horizontal vertical (Affine.line first (last - first) time)).y⟩ := by
  apply Pair.ext
  · change (horizontal.toDense _).eval time = horizontal.eval _
    rewrite [Sparse.toDense_eval]
    apply Sparse.eval_congr
    intro index
    exact segment_coordinates first last time index
  · change (vertical.toDense _).eval time = vertical.eval _
    rewrite [Sparse.toDense_eval]
    apply Sparse.eval_congr
    intro index
    exact segment_coordinates first last time index

/-- A supplied original image segment inherits genuine clearance from its actual whole-box image floor.

The same polynomial edge, exact segment identity and original proper
interval remain retained. True endpoint coverage keeps every affine
parameter point in the box; the uniform floor supplies the actual
sum-of-squares certificate without constructing another edge or scan.
-/
def segment_clearance (horizontal vertical : Sparse Rational 2) (box : Box) (first last : Canonical)
    (edge : PolynomialEdge) (original : edge = segment horizontal vertical first last)
    (proper : edge.start < edge.stop) (firstInside : box.Contains first) (lastInside : box.Contains last)
    (floor : Rational) (positive : 0 < floor)
    (uniform : ∀ point, box.Contains point → floor ≤
      (image horizontal vertical point).x ^ 2 + (image horizontal vertical point).y ^ 2) :
    Certificate edge.realPart edge.imagPart ⟨edge.start, edge.stop, proper.le⟩ where
  bound := floor
  positive := positive
  lower := by
    intro time inside
    have unit := segment_unit horizontal vertical first last
    rewrite [← original] at unit
    have lower : 0 ≤ time := unit.1 ▸ inside.1
    have upper : time ≤ 1 := unit.2 ▸ inside.2
    have paid := uniform (Affine.line first (last - first) time)
      (Box.contains_line firstInside lastInside ⟨lower, upper⟩)
    have actual := segment_value horizontal vertical first last time
    rewrite [← original] at actual
    have reading := congrArg (fun pair : Pair Rational 1 => pair.re ^ 2 + pair.im ^ 2) actual
    dsimp only [value] at reading
    exact paid.trans_eq reading.symm

/-- Both true physical endpoints are retained by the same original restricted polynomial path. -/
theorem segment_endpoints (horizontal vertical : Sparse Rational 2) (first last : Canonical) :
    value (segment horizontal vertical first last) (1 : Rational) 0 =
        ⟨(image horizontal vertical first).x, (image horizontal vertical first).y⟩ ∧
      value (segment horizontal vertical first last) (1 : Rational) 1 =
        ⟨(image horizontal vertical last).x, (image horizontal vertical last).y⟩ := by
  constructor
  · exact (segment_value horizontal vertical first last 0).trans
      (congrArg (fun point : Canonical =>
        (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
        (Affine.line_zero first (last - first)))
  · exact (segment_value horizontal vertical first last 1).trans
      (congrArg (fun point : Canonical =>
        (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
        (Affine.line_one first last))

/-- The same actual affine segment reverses by the original unit parameter substitution. -/
private theorem reversed_segment_value (horizontal vertical : Sparse Rational 2)
    (first last : Canonical) (time : Rational) :
    value ((segment horizontal vertical first last).affine 1 (-1) 0 1) (1 : Rational) time =
      ⟨(image horizontal vertical (Affine.line last (first - last) time)).x,
        (image horizontal vertical (Affine.line last (first - last) time)).y⟩ := by
  have actual := segment_value horizontal vertical first last (1 + -1 * time)
  have same : Affine.line first (last - first) (1 + -1 * time) = Affine.line last (first - last) time := by
    apply Canonical.ext
    · change first.re + ((1 + -1 * time) * (last.re - first.re) - 0 * (last.im - first.im)) =
        last.re + (time * (first.re - last.re) - 0 * (first.im - last.im))
      ring1
    · change first.im + ((1 + -1 * time) * (last.im - first.im) + 0 * (last.re - first.re)) =
        last.im + (time * (first.im - last.im) + 0 * (first.re - last.re))
      ring1
  rewrite [same] at actual
  exact (Winding.affine_value _ 1 (-1) 0 1 1 time).trans actual

/-- Read the genuine parameter segment of the same original bounded topology slot. -/
@[expose] def parameter (vertices : VectorData Canonical 4) (slot : Slot Quadrilateral.disk)
    (time : Rational) : Canonical :=
  let first := vertices slot.edge.start
  let last := vertices slot.edge.finish
  Affine.line first (last - first) time

/-- Retain the six actual original polynomial occurrences of one image quadrilateral.

The fifth entry is computed once as the original diagonal. Its sixth entry
uses that same cached diagonal's genuine reverse polynomial substitution;
every outer entry retains its actual ordered parameter endpoints.
-/
def paths (horizontal vertical : Sparse Rational 2) (vertices : VectorData Canonical 4) : Paths Quadrilateral.disk :=
  let diagonal := segment horizontal vertical (vertices 0) (vertices 1)
  .cons (segment horizontal vertical (vertices 1) (vertices 2))
    (.cons (segment horizontal vertical (vertices 2) (vertices 0))
      (.cons (segment horizontal vertical (vertices 0) (vertices 3))
        (.cons (segment horizontal vertical (vertices 3) (vertices 1))
          (.cons diagonal (.cons (diagonal.affine 1 (-1) 0 1) .nil)))))

/-- Every same retained polynomial occurrence reads its actual original parameter segment. -/
theorem paths_value (horizontal vertical : Sparse Rational 2) (vertices : VectorData Canonical 4)
    (slot : Slot Quadrilateral.disk) (time : Rational) :
    value (path (paths horizontal vertical vertices) slot) (1 : Rational) time =
      ⟨(image horizontal vertical (parameter vertices slot time)).x,
        (image horizontal vertical (parameter vertices slot time)).y⟩ := by
  have actual : ∀ index : Fin 6,
      value ((paths horizontal vertical vertices) index) (1 : Rational) time =
        ⟨(image horizontal vertical (parameter vertices (Slot.ofCode Quadrilateral.disk index) time)).x,
          (image horizontal vertical (parameter vertices (Slot.ofCode Quadrilateral.disk index) time)).y⟩ := by
    intro index
    refine Fin.cases (segment_value horizontal vertical (vertices 1) (vertices 2) time) ?_ index
    intro index
    refine Fin.cases (segment_value horizontal vertical (vertices 2) (vertices 0) time) ?_ index
    intro index
    refine Fin.cases (segment_value horizontal vertical (vertices 0) (vertices 3) time) ?_ index
    intro index
    refine Fin.cases (segment_value horizontal vertical (vertices 3) (vertices 1) time) ?_ index
    intro index
    refine Fin.cases (segment_value horizontal vertical (vertices 0) (vertices 1) time) ?_ index
    intro index
    refine Fin.cases (reversed_segment_value horizontal vertical (vertices 0) (vertices 1) time) ?_ index
    intro empty
    exact Fin.elim0 empty
  have retained := actual slot.code
  rewrite [Slot.ofCode_code] at retained
  exact retained

/-- The original restricted and reverse-substituted occurrences all retain the true unit interval. -/
theorem paths_unit (horizontal vertical : Sparse Rational 2) (vertices : VectorData Canonical 4) :
    UnitParameters (paths horizontal vertical vertices) := by
  intro slot
  have actual : ∀ index : Fin 6,
      ((paths horizontal vertical vertices) index).start = 0 ∧
        ((paths horizontal vertical vertices) index).stop = 1 := by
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

/-- Original parameter endpoints give the same physical image vertices for every retained occurrence. -/
theorem paths_endpoints (horizontal vertical : Sparse Rational 2) (vertices : VectorData Canonical 4) :
    Endpoints (paths horizontal vertical vertices) (fun index =>
      (⟨(image horizontal vertical (vertices index)).x, (image horizontal vertical (vertices index)).y⟩ :
        Pair Rational 1)) := by
  intro slot
  have unit := paths_unit horizontal vertical vertices slot
  constructor
  · rewrite [unit.1, paths_value]
    exact congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
      (Affine.line_zero (vertices slot.edge.start) _)
  · rewrite [unit.2, paths_value]
    exact congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
      (Affine.line_one (vertices slot.edge.start) (vertices slot.edge.finish))

/-- The same two retained inner occurrences obey genuine reverse polynomial geometry. -/
theorem paths_opposite (horizontal vertical : Sparse Rational 2) (vertices : VectorData Canonical 4) :
    Opposite (paths horizontal vertical vertices) := by
  intro index
  refine Fin.cases ?_ (fun empty => Fin.elim0 empty) index
  rfl

/-- Genuine parameter endpoints keep every same retained physical segment in its original leaf. -/
theorem parameter_inside (leaf : Box) (vertices : VectorData Canonical 4)
    (inside : ∀ index, leaf.Contains (vertices index)) (slot : Slot Quadrilateral.disk)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) : leaf.Contains (parameter vertices slot time) :=
  Box.contains_line (inside slot.edge.start) (inside slot.edge.finish) ⟨lower, upper⟩

/-- Every original quadrilateral path keeps its strictly ordered unit parameters. -/
private theorem path_proper (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (index : Fin 6) : (originalPaths index).start < (originalPaths index).stop := by
  have original := unit (Slot.ofCode Quadrilateral.disk index)
  dsimp only [path] at original
  rewrite (config := {transparency := .default}) [Slot.code_ofCode] at original
  rewrite [original.1, original.2]
  decide

/-- The original image-floor certificate supplies clearance for one retained path occurrence. -/
private def pathClearance (horizontal vertical : Sparse Rational 2) (leaf : Box)
    (vertices : VectorData Canonical 4) (originalPaths : Paths Quadrilateral.disk)
    (unit : UnitParameters originalPaths)
    (realized : ∀ slot time, value (path originalPaths slot) (1 : Rational) time =
      ⟨(image horizontal vertical (parameter vertices slot time)).x,
        (image horizontal vertical (parameter vertices slot time)).y⟩)
    (inside : ∀ index, leaf.Contains (vertices index)) (floor : Rational) (positive : 0 < floor)
    (uniform : ∀ point, leaf.Contains point → floor ≤
      (image horizontal vertical point).x ^ 2 + (image horizontal vertical point).y ^ 2)
    (index : Fin 6) :
    Purelib.Polynomial.Clearance.Pair.Basic.Certificate (originalPaths index).realPart
      (originalPaths index).imagPart
      ⟨(originalPaths index).start, (originalPaths index).stop, (path_proper originalPaths unit index).le⟩ := by
  have unitIndex : (originalPaths index).start = 0 ∧ (originalPaths index).stop = 1 := by
    have actual := unit (Slot.ofCode Quadrilateral.disk index)
    dsimp only [path] at actual
    rewrite (config := {transparency := .default}) [Slot.code_ofCode] at actual
    exact actual
  refine ⟨floor, positive, ?_⟩
  intro time timeInside
  have lower : 0 ≤ time := unitIndex.1 ▸ timeInside.1
  have upper : time ≤ 1 := unitIndex.2 ▸ timeInside.2
  let slot := Slot.ofCode Quadrilateral.disk index
  have pointInside := parameter_inside leaf vertices inside slot time lower upper
  have paid := uniform (parameter vertices slot time) pointInside
  have actual := realized slot time
  have realReading := congrArg Pair.re actual
  have imagReading := congrArg Pair.im actual
  dsimp only [path] at realReading imagReading
  rewrite (config := {transparency := .default}) [Slot.code_ofCode] at realReading imagReading
  change (originalPaths index).realPart.eval time = _ at realReading
  change (originalPaths index).imagPart.eval time = _ at imagReading
  change floor ≤ (originalPaths index).realPart.eval time ^ 2 + (originalPaths index).imagPart.eval time ^ 2
  rewrite [realReading, imagReading]
  exact paid

/-- Materialize six independent original scans from actual retained polynomials and true physical clearance.

The supplied polynomial bank is consumed directly; no polynomial producer is
called inside the entry function. The genuine whole-leaf image floor and
actual physical readbacks construct each original clearance certificate.
-/
def scans (horizontal vertical : Sparse Rational 2) (leaf : Box) (vertices : VectorData Canonical 4)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : ∀ slot time, value (path originalPaths slot) (1 : Rational) time =
      ⟨(image horizontal vertical (parameter vertices slot time)).x,
        (image horizontal vertical (parameter vertices slot time)).y⟩)
    (inside : ∀ index, leaf.Contains (vertices index)) (floor : Rational) (positive : 0 < floor)
    (uniform : ∀ point, leaf.Contains point → floor ≤
      (image horizontal vertical point).x ^ 2 + (image horizontal vertical point).y ^ 2) :
    Comparisons originalPaths (1 : Rational) :=
  DependentVector.ofFn fun index =>
    Comparison.scan (originalPaths index) (by decide) (path_proper originalPaths unit index)
      (pathClearance horizontal vertical leaf vertices originalPaths unit realized inside floor positive uniform index)

/-- Transport the original signed image bound to one original grid path.

The retained edge, axis and unit interval are those of the supplied path
bank. The true box bound is read at its actual geometric parameter point.
-/
private def pathCoordinateBound (horizontal vertical : Sparse Rational 2) (leaf : Box)
    (vertices : VectorData Canonical 4) (originalPaths : Paths Quadrilateral.disk)
    (unit : UnitParameters originalPaths)
    (realized : ∀ slot time, value (path originalPaths slot) (1 : Rational) time =
      ⟨(image horizontal vertical (parameter vertices slot time)).x,
        (image horizontal vertical (parameter vertices slot time)).y⟩)
    (inside : ∀ index, leaf.Contains (vertices index)) (imaginary negative : Bool)
    (magnitude : Rational) (positive : 0 < magnitude)
    (bounded : ∀ point, leaf.Contains point →
      if negative then Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -magnitude
      else magnitude ≤ Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (index : Fin 6) :
    CoordinateBound (originalPaths index)
      ⟨(originalPaths index).start, (originalPaths index).stop, (path_proper originalPaths unit index).le⟩
      imaginary := by
  let edge := originalPaths index
  let interval : Interval.Bounds := ⟨edge.start, edge.stop, (path_proper originalPaths unit index).le⟩
  have unitIndex : edge.start = 0 ∧ edge.stop = 1 := by
    have actual := unit (Slot.ofCode Quadrilateral.disk index)
    dsimp only [path] at actual
    rewrite (config := {transparency := .default}) [Slot.code_ofCode] at actual
    exact actual
  have along : ∀ time, interval.Contains time →
      if negative then (coordinate edge imaginary).eval time ≤ -magnitude
      else magnitude ≤ (coordinate edge imaginary).eval time := by
    intro time timeInside
    have lower : 0 ≤ time := unitIndex.1 ▸ timeInside.1
    have upper : time ≤ 1 := unitIndex.2 ▸ timeInside.2
    let slot := Slot.ofCode Quadrilateral.disk index
    have paid := bounded (parameter vertices slot time)
      (parameter_inside leaf vertices inside slot time lower upper)
    have actual := realized slot time
    cases imaginary with
    | false =>
        have reading := congrArg Pair.re actual
        dsimp only [path] at reading
        rewrite (config := {transparency := .default}) [Slot.code_ofCode] at reading
        change edge.realPart.eval time = _ at reading
        change (if negative then edge.realPart.eval time ≤ -magnitude else magnitude ≤ edge.realPart.eval time)
        change (if negative then (image horizontal vertical (parameter vertices slot time)).x ≤ -magnitude
          else magnitude ≤ (image horizontal vertical (parameter vertices slot time)).x) at paid
        exact reading.symm ▸ paid
    | true =>
        have reading := congrArg Pair.im actual
        dsimp only [path] at reading
        rewrite (config := {transparency := .default}) [Slot.code_ofCode] at reading
        change edge.imagPart.eval time = _ at reading
        change (if negative then edge.imagPart.eval time ≤ -magnitude else magnitude ≤ edge.imagPart.eval time)
        change (if negative then (image horizontal vertical (parameter vertices slot time)).y ≤ -magnitude
          else magnitude ≤ (image horizontal vertical (parameter vertices slot time)).y) at paid
        exact reading.symm ▸ paid
  cases negative with
  | false => exact .lower magnitude positive along
  | true => exact .upper magnitude positive along

/-- Construct the original six comparisons from a whole-box selected-coordinate floor.

Each entry retains its original path and image clearance. The selected
coordinate supplies its actual strict cover; the independently computed
raw index is related to that cover by the clearance-backed proof.
-/
private def coordinateScans (horizontal vertical : Sparse Rational 2) (leaf : Box)
    (vertices : VectorData Canonical 4) (originalPaths : Paths Quadrilateral.disk)
    (unit : UnitParameters originalPaths)
    (realized : ∀ slot time, value (path originalPaths slot) (1 : Rational) time =
      ⟨(image horizontal vertical (parameter vertices slot time)).x,
        (image horizontal vertical (parameter vertices slot time)).y⟩)
    (inside : ∀ index, leaf.Contains (vertices index)) (imaginary negative : Bool)
    (magnitude : Rational) (positive : 0 < magnitude)
    (uniform : ∀ point, leaf.Contains point → magnitude ^ 2 ≤
      (image horizontal vertical point).x ^ 2 + (image horizontal vertical point).y ^ 2)
    (bounded : ∀ point, leaf.Contains point →
      if negative then Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -magnitude
      else magnitude ≤ Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    Comparisons originalPaths (1 : Rational) :=
  DependentVector.ofFn fun index => by
    let edge := originalPaths index
    have proper := path_proper originalPaths unit index
    let interval : Interval.Bounds := ⟨edge.start, edge.stop, proper.le⟩
    let bound := pathCoordinateBound horizontal vertical leaf vertices originalPaths unit realized inside
      imaginary negative magnitude positive bounded index
    let clearance := pathClearance horizontal vertical leaf vertices originalPaths unit realized inside
      (magnitude ^ 2) (Arithmetic.exact_rational_sq_pos positive.ne') uniform index
    let cover : Cover edge interval := by
      cases imaginary with
      | false => exact .cell (.realBound bound)
      | true => exact .cell (.imaginaryBound bound)
    exact Comparison.ofCoordinateCover (by decide) proper cover clearance

/-- The same original box corners follow the original quadrilateral's actual vertex labels. -/
def vertices (leaf : Box) : VectorData Canonical 4 :=
  .cons (Corners.lowerLeft leaf) (.cons (Corners.upperRight leaf)
    (.cons (Corners.upperLeft leaf) (.cons (Corners.lowerRight leaf) .nil)))

/-- Each bounded original quadrilateral vertex reads its same retained box corner.

The original labels are lower-left, upper-right, upper-left and
lower-right. This proof readback retains the existing opaque vertex
builder and its exact ordered corner bank.
-/
theorem vertices_get (leaf : Box) (index : Fin 4) : vertices leaf index =
    if index.val = 0 then Corners.lowerLeft leaf
    else if index.val = 1 then Corners.upperRight leaf
    else if index.val = 2 then Corners.upperLeft leaf else Corners.lowerRight leaf := by
  refine Fin.cases rfl (fun rest => Fin.cases rfl (fun rest =>
    Fin.cases rfl (fun rest => Fin.cases rfl (fun empty => Fin.elim0 empty) rest) rest) rest) index

/-- Every retained original parameter vertex belongs to its same original leaf. -/
theorem vertices_inside (leaf : Box) (index : Fin 4) : leaf.Contains (vertices leaf index) := by
  refine Fin.cases ⟨Basic.le_refl _, leaf.x_valid, Basic.le_refl _, leaf.y_valid⟩ ?_ index
  intro index
  refine Fin.cases ⟨leaf.x_valid, Basic.le_refl _, leaf.y_valid, Basic.le_refl _⟩ ?_ index
  intro index
  refine Fin.cases ⟨Basic.le_refl _, leaf.x_valid, leaf.y_valid, Basic.le_refl _⟩ ?_ index
  intro index
  refine Fin.cases ⟨leaf.x_valid, Basic.le_refl _, Basic.le_refl _, leaf.y_valid⟩ ?_ index
  intro empty
  exact Fin.elim0 empty

/-- The six rectangular local corner kinds have their counterclockwise outgoing direction codes. -/
private def localDirection (corner : Corner Quadrilateral.disk) : Fin 6 :=
  ⟨2 * corner.position.val + (if corner.face.val = 0 then 1 else 0), by
    have bounded := corner.position.isLt
    split <;> omega0⟩

/-- The actual finite coordinate-sign pair of one original local rectangular outgoing edge. -/
private def localSigns (corner : Corner Quadrilateral.disk) : Data.Sign × Data.Sign :=
  if corner.face.val = 0 then
    if corner.position.val = 0 then (.positive, .positive)
    else if corner.position.val = 1 then (.negative, .zero) else (.zero, .negative)
  else if corner.position.val = 0 then (.positive, .zero)
    else if corner.position.val = 1 then (.zero, .positive) else (.negative, .negative)

/-- The six original proper leaf corners have distinct signed coordinate-displacement patterns. -/
private theorem leaf_corner_signs (leaf : Box) (proper : leaf.Proper) (corner : Corner Quadrilateral.disk) :
    (Data.Sign.ofCoordinate ((vertices leaf corner.edge.finish).re - (vertices leaf corner.edge.start).re),
      Data.Sign.ofCoordinate ((vertices leaf corner.edge.finish).im - (vertices leaf corner.edge.start).im)) =
      (if corner.face.val = 0 then
        if corner.position.val = 0 then (.positive, .positive)
        else if corner.position.val = 1 then (.negative, .zero) else (.zero, .negative)
      else if corner.position.val = 0 then (.positive, .zero)
        else if corner.position.val = 1 then (.zero, .positive) else (.negative, .negative)) := by
  rcases corner with ⟨face, position⟩
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) face
  · refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) remaining) position
    · change (Data.Sign.ofCoordinate (leaf.xUpper - leaf.xLower),
        Data.Sign.ofCoordinate (leaf.yUpper - leaf.yLower)) = (.positive, .positive)
      rewrite [Data.Sign.ofCoordinate_of_pos (Arithmetic.sub_pos_direct proper.1),
        Data.Sign.ofCoordinate_of_pos (Arithmetic.sub_pos_direct proper.2)]
      rfl
    · change (Data.Sign.ofCoordinate (leaf.xLower - leaf.xUpper),
        Data.Sign.ofCoordinate (leaf.yUpper - leaf.yUpper)) = (.negative, .zero)
      rewrite [Data.Sign.ofCoordinate_of_neg (Arithmetic.sub_neg_direct proper.1),
        show leaf.yUpper - leaf.yUpper = 0 by ring1, Data.Sign.ofCoordinate_zero]
      rfl
    · change (Data.Sign.ofCoordinate (leaf.xLower - leaf.xLower),
        Data.Sign.ofCoordinate (leaf.yLower - leaf.yUpper)) = (.zero, .negative)
      rewrite [show leaf.xLower - leaf.xLower = 0 by ring1, Data.Sign.ofCoordinate_zero,
        Data.Sign.ofCoordinate_of_neg (Arithmetic.sub_neg_direct proper.2)]
      rfl
  · refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) remaining) position
    · change (Data.Sign.ofCoordinate (leaf.xUpper - leaf.xLower),
        Data.Sign.ofCoordinate (leaf.yLower - leaf.yLower)) = (.positive, .zero)
      rewrite [Data.Sign.ofCoordinate_of_pos (Arithmetic.sub_pos_direct proper.1),
        show leaf.yLower - leaf.yLower = 0 by ring1, Data.Sign.ofCoordinate_zero]
      rfl
    · change (Data.Sign.ofCoordinate (leaf.xUpper - leaf.xUpper),
        Data.Sign.ofCoordinate (leaf.yUpper - leaf.yLower)) = (.zero, .positive)
      rewrite [show leaf.xUpper - leaf.xUpper = 0 by ring1, Data.Sign.ofCoordinate_zero,
        Data.Sign.ofCoordinate_of_pos (Arithmetic.sub_pos_direct proper.2)]
      rfl
    · change (Data.Sign.ofCoordinate (leaf.xLower - leaf.xUpper),
        Data.Sign.ofCoordinate (leaf.yLower - leaf.yUpper)) = (.negative, .negative)
      rewrite [Data.Sign.ofCoordinate_of_neg (Arithmetic.sub_neg_direct proper.1),
        Data.Sign.ofCoordinate_of_neg (Arithmetic.sub_neg_direct proper.2)]
      rfl

/-- Equal directed endpoint coordinates determine the same original corner kind in two proper leaves.

The original six cyclic occurrences have distinct signed coordinate
displacements. Their finite sign table identifies the actual bounded
corner codes without an assumed uniqueness or winding equation.
-/
private theorem leaf_corner_eq_of_endpoints (firstLeaf secondLeaf : Box)
    (firstProper : firstLeaf.Proper) (secondProper : secondLeaf.Proper)
    (first second : Corner Quadrilateral.disk)
    (initial : vertices firstLeaf first.edge.start = vertices secondLeaf second.edge.start)
    (terminal : vertices firstLeaf first.edge.finish = vertices secondLeaf second.edge.finish) : first = second := by
  let reading (corner : Corner Quadrilateral.disk) : Data.Sign × Data.Sign :=
    if corner.face.val = 0 then
      if corner.position.val = 0 then (.positive, .positive)
      else if corner.position.val = 1 then (.negative, .zero) else (.zero, .negative)
    else if corner.position.val = 0 then (.positive, .zero)
      else if corner.position.val = 1 then (.zero, .positive) else (.negative, .negative)
  have codes : ∀ left right : Fin 6,
      reading (Corner.ofCode Quadrilateral.disk left) = reading (Corner.ofCode Quadrilateral.disk right) →
        left = right := by decide
  have firstSigns := leaf_corner_signs firstLeaf firstProper first
  have secondSigns := leaf_corner_signs secondLeaf secondProper second
  change _ = reading first at firstSigns
  change _ = reading second at secondSigns
  have realDifference := congrArg (fun endpoints : Canonical × Canonical =>
    Data.Sign.ofCoordinate (endpoints.2.re - endpoints.1.re)) (congrArg₂ Prod.mk initial terminal)
  have imagDifference := congrArg (fun endpoints : Canonical × Canonical =>
    Data.Sign.ofCoordinate (endpoints.2.im - endpoints.1.im)) (congrArg₂ Prod.mk initial terminal)
  have same := firstSigns.symm.trans ((congrArg₂ Prod.mk realDifference imagDifference).trans secondSigns)
  have firstCode := congrArg reading (Corner.ofCode_code first)
  have secondCode := congrArg reading (Corner.ofCode_code second)
  exact Corner.code_injective first second (codes first.code second.code
    (firstCode.trans (same.trans secondCode.symm)))

/-- Genuine reversed leaf endpoints force the actual six-direction predecessor after the opposite face advance. -/
private theorem leaf_reverse_direction (firstLeaf secondLeaf : Box)
    (firstProper : firstLeaf.Proper) (secondProper : secondLeaf.Proper)
    (first second : Corner Quadrilateral.disk)
    (initial : vertices firstLeaf first.edge.start = vertices secondLeaf second.edge.finish)
    (terminal : vertices firstLeaf first.edge.finish = vertices secondLeaf second.edge.start) :
    (localDirection second.next).val =
      if (localDirection first).val = 0 then 5 else (localDirection first).val - 1 := by
  have firstSigns := leaf_corner_signs firstLeaf firstProper first
  have secondSigns := leaf_corner_signs secondLeaf secondProper second
  change _ = localSigns first at firstSigns
  change _ = localSigns second at secondSigns
  have realDifference :
      (vertices secondLeaf second.edge.finish).re - (vertices secondLeaf second.edge.start).re =
        -((vertices firstLeaf first.edge.finish).re - (vertices firstLeaf first.edge.start).re) := by
    rewrite [← initial, ← terminal]
    ring1
  have imagDifference :
      (vertices secondLeaf second.edge.finish).im - (vertices secondLeaf second.edge.start).im =
        -((vertices firstLeaf first.edge.finish).im - (vertices firstLeaf first.edge.start).im) := by
    rewrite [← initial, ← terminal]
    ring1
  have realSign := (congrArg Data.Sign.ofCoordinate realDifference).trans (Data.Sign.ofCoordinate_neg _)
  have imagSign := (congrArg Data.Sign.ofCoordinate imagDifference).trans (Data.Sign.ofCoordinate_neg _)
  have reversed := secondSigns.symm.trans ((congrArg₂ Prod.mk realSign imagSign).trans
    (congrArg (fun signs : Data.Sign × Data.Sign => (signs.1.neg, signs.2.neg)) firstSigns))
  have table : ∀ left right : Fin 6,
      localSigns (Corner.ofCode Quadrilateral.disk right) =
        ((localSigns (Corner.ofCode Quadrilateral.disk left)).1.neg,
          (localSigns (Corner.ofCode Quadrilateral.disk left)).2.neg) →
      (localDirection (Corner.ofCode Quadrilateral.disk right).next).val =
        if (localDirection (Corner.ofCode Quadrilateral.disk left)).val = 0 then 5
        else (localDirection (Corner.ofCode Quadrilateral.disk left)).val - 1 := by decide
  have actual := table first.code second.code
  rewrite [Corner.ofCode_code first, Corner.ofCode_code second] at actual
  exact actual reversed

/-- The same directed corner and uniform widths determine the complete original leaf from its actual endpoints. -/
private theorem leaf_box_eq_of_endpoints (firstLeaf secondLeaf : Box)
    (horizontal : firstLeaf.widthX = secondLeaf.widthX) (vertical : firstLeaf.widthY = secondLeaf.widthY)
    (corner : Corner Quadrilateral.disk)
    (initial : vertices firstLeaf corner.edge.start = vertices secondLeaf corner.edge.start)
    (terminal : vertices firstLeaf corner.edge.finish = vertices secondLeaf corner.edge.finish) :
    firstLeaf = secondLeaf := by
  have recoverUpper (a b c d : Rational) (lower : a = c) (width : b - a = d - c) : b = d := by
    calc
      b = (b - a) + a := by ring1
      _ = (d - c) + c := congrArg₂ (fun first second : Rational => first + second) width lower
      _ = d := by ring1
  have recoverLower (a b c d : Rational) (upper : b = d) (width : b - a = d - c) : a = c := by
    calc
      a = b - (b - a) := by ring1
      _ = d - (d - c) := congrArg₂ (fun first second : Rational => first - second) upper width
      _ = c := by ring1
  rcases corner with ⟨face, position⟩
  revert initial terminal
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) face
  · refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) remaining) position
    · intro initial terminal
      exact Box.ext (congrArg Canonical.re initial) (congrArg Canonical.re terminal)
        (congrArg Canonical.im initial) (congrArg Canonical.im terminal)
    · intro initial terminal
      exact Box.ext (congrArg Canonical.re terminal) (congrArg Canonical.re initial)
        (recoverLower _ _ _ _ (congrArg Canonical.im initial) vertical) (congrArg Canonical.im initial)
    · intro initial terminal
      exact Box.ext (congrArg Canonical.re initial)
        (recoverUpper _ _ _ _ (congrArg Canonical.re initial) horizontal)
        (congrArg Canonical.im terminal) (congrArg Canonical.im initial)
  · refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) remaining) position
    · intro initial terminal
      exact Box.ext (congrArg Canonical.re initial) (congrArg Canonical.re terminal)
        (congrArg Canonical.im initial) (recoverUpper _ _ _ _ (congrArg Canonical.im initial) vertical)
    · intro initial terminal
      exact Box.ext (recoverLower _ _ _ _ (congrArg Canonical.re initial) horizontal)
        (congrArg Canonical.re initial) (congrArg Canonical.im initial) (congrArg Canonical.im terminal)
    · intro initial terminal
      exact Box.ext (congrArg Canonical.re terminal) (congrArg Canonical.re initial)
        (congrArg Canonical.im terminal) (congrArg Canonical.im initial)

/-- Uniform leaf dimensions and one fixed original corner coordinate determine the complete parameter box. -/
private theorem leaf_box_eq_of_vertex (firstLeaf secondLeaf : Box)
    (horizontal : firstLeaf.widthX = secondLeaf.widthX) (vertical : firstLeaf.widthY = secondLeaf.widthY)
    (corner : Corner Quadrilateral.disk)
    (initial : vertices firstLeaf corner.vertex = vertices secondLeaf corner.vertex) : firstLeaf = secondLeaf := by
  have recoverUpper (a b c d : Rational) (lower : a = c) (width : b - a = d - c) : b = d := by
    calc
      b = (b - a) + a := by ring1
      _ = (d - c) + c := congrArg₂ (fun first second : Rational => first + second) width lower
      _ = d := by ring1
  have recoverLower (a b c d : Rational) (upper : b = d) (width : b - a = d - c) : a = c := by
    calc
      a = b - (b - a) := by ring1
      _ = d - (d - c) := congrArg₂ (fun first second : Rational => first - second) upper width
      _ = c := by ring1
  have lowerLeft (same : Corners.lowerLeft firstLeaf = Corners.lowerLeft secondLeaf) : firstLeaf = secondLeaf :=
    Box.ext (congrArg Canonical.re same) (recoverUpper _ _ _ _ (congrArg Canonical.re same) horizontal)
      (congrArg Canonical.im same) (recoverUpper _ _ _ _ (congrArg Canonical.im same) vertical)
  have upperRight (same : Corners.upperRight firstLeaf = Corners.upperRight secondLeaf) : firstLeaf = secondLeaf :=
    Box.ext (recoverLower _ _ _ _ (congrArg Canonical.re same) horizontal) (congrArg Canonical.re same)
      (recoverLower _ _ _ _ (congrArg Canonical.im same) vertical) (congrArg Canonical.im same)
  have upperLeft (same : Corners.upperLeft firstLeaf = Corners.upperLeft secondLeaf) : firstLeaf = secondLeaf :=
    Box.ext (congrArg Canonical.re same) (recoverUpper _ _ _ _ (congrArg Canonical.re same) horizontal)
      (recoverLower _ _ _ _ (congrArg Canonical.im same) vertical) (congrArg Canonical.im same)
  have lowerRight (same : Corners.lowerRight firstLeaf = Corners.lowerRight secondLeaf) : firstLeaf = secondLeaf :=
    Box.ext (recoverLower _ _ _ _ (congrArg Canonical.re same) horizontal) (congrArg Canonical.re same)
      (congrArg Canonical.im same) (recoverUpper _ _ _ _ (congrArg Canonical.im same) vertical)
  rcases corner with ⟨face, position⟩
  revert initial
  refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) face
  · refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) remaining) position
    · exact lowerLeft
    · exact upperRight
    · exact upperLeft
  · refine Fin.cases ?_ (fun remaining => Fin.cases ?_ (fun remaining =>
      Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining) remaining) position
    · exact lowerLeft
    · exact lowerRight
    · exact upperRight

/-- True original polynomial image readings bind the same retained paths to their actual parameter occurrences. -/
abbrev Realization (horizontal vertical : Sparse Rational 2) (vertices : VectorData Canonical 4)
    (originalPaths : Paths Quadrilateral.disk) : Prop :=
  ∀ slot time, value (path originalPaths slot) (1 : Rational) time =
    ⟨(image horizontal vertical (parameter vertices slot time)).x,
      (image horizontal vertical (parameter vertices slot time)).y⟩

/-- A positive squared image floor concerns every actual point of the original parameter box. -/
abbrev ImageFloor (horizontal vertical : Sparse Rational 2) (box : Box) (floor : Rational) : Prop :=
  ∀ point, box.Contains point → floor ≤
    (image horizontal vertical point).x ^ 2 + (image horizontal vertical point).y ^ 2

/-- The actual finite coefficient schedule derives each original leaf's genuine scan products. -/
theorem leaf_products (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) {leaf : Box}
    (member : leaf ∈ PreparedBoxPartitions.cells (depth box horizontalBounds verticalBounds floor) box)
    (uniform : ImageFloor horizontal vertical box floor) (vertices : VectorData Canonical 4)
    (inside : ∀ index, leaf.Contains (vertices index)) (originalPaths : Paths Quadrilateral.disk)
    (unit : UnitParameters originalPaths) (realized : Realization horizontal vertical vertices originalPaths)
    (originalComparisons : Comparisons originalPaths (1 : Rational)) (centers : VectorData (Point Rational) 2)
    (centers_eq : ∀ face, centers face = image horizontal vertical (vertices 0)) :
    CoordinateProducts Quadrilateral.surface.incidence originalComparisons
      (fun face => Point.Vector.Pivot.axis (centers face)) := by
  have refined := PreparedBoxPartitions.cells_refine _ box member
  apply coordinateProducts_of_displacement Quadrilateral.surface.incidence originalComparisons centers
    (fun _ => floor) (fun _ => positive) (by
      intro face
      rewrite [centers_eq face]
      exact uniform (vertices 0) (refined.contains (inside 0)))
  intro corner time timeInside
  let slot := Quadrilateral.surface.incidence.slot corner
  let actual := comparison originalComparisons slot
  have lower := timeInside.1
  have upper := timeInside.2
  rewrite [actual.start_eq, (unit slot).1] at lower
  rewrite [actual.stop_eq, (unit slot).2] at upper
  have pointInside := parameter_inside leaf vertices inside slot time lower upper
  have near := leaf_image_displacement box horizontal vertical horizontalBounds verticalBounds
    horizontal_eq vertical_eq floor positive member (parameter vertices slot time) (vertices 0)
    pointInside (inside 0)
  have readback := realized slot time
  have first := congrArg Pair.re readback
  have last := congrArg Pair.im readback
  rewrite [centers_eq corner.face, first, last]
  exact near

/-- A parameter point lies on the shared diagonal of the two original leaf faces.

The witness retains its affine parameter in the closed unit interval, so
both endpoints and every point between them are included.
-/
abbrev DiagonalPoint (vertices : VectorData Canonical 4) (point : Canonical) : Prop :=
  ∃ time : Rational, 0 ≤ time ∧ time ≤ 1 ∧
    point = Affine.line (vertices 0) (vertices 1 - vertices 0) time

/-- Exact geometric laws of a retained original leaf tuple, including actual endpoints and reverse occurrences.

The two actual face centers are the same image of a parameter on their
shared diagonal. Their retained pivot axes carry the original scan products.
-/
abbrev LeafLaw (horizontal vertical : Sparse Rational 2) (leaf : Box) (floor : Rational)
    (vertices : VectorData Canonical 4) (originalPaths : Paths Quadrilateral.disk)
    (originalComparisons : Comparisons originalPaths (1 : Rational)) (centers : VectorData (Point Rational) 2) : Prop :=
  (∀ index, leaf.Contains (vertices index)) ∧ UnitParameters originalPaths ∧
    Realization horizontal vertical vertices originalPaths ∧
    Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices index)).x, (image horizontal vertical (vertices index)).y⟩ :
        Pair Rational 1)) ∧ Opposite originalPaths ∧
    (∃ point, DiagonalPoint vertices point ∧
      ∀ face, centers face = image horizontal vertical point) ∧
    (∀ face, floor ≤ (centers face).x ^ 2 + (centers face).y ^ 2) ∧
    CoordinateProducts Quadrilateral.surface.incidence originalComparisons
      (fun face => Point.Vector.Pivot.axis (centers face))

set_option genInjectivity false in
/-- A certified structure of the same original parameter, path, comparison and face-center banks of one actual leaf. -/
structure LeafData (horizontal vertical : Sparse Rational 2) (leaf : Box) (floor : Rational) where
  /-- The four retained parameter vertices of the leaf box. -/
  vertices : VectorData Canonical 4
  /-- The six original polynomial path occurrences on the quadrilateral disk. -/
  originalPaths : Paths Quadrilateral.disk
  /-- The independent original comparisons on the six path occurrences. -/
  originalComparisons : Comparisons originalPaths (1 : Rational)
  /-- The two retained face-center image points. -/
  centers : VectorData (Point Rational) 2
  /-- The leaf law certifying containment, realization, endpoints, opposition, centers and products. -/
  law : LeafLaw horizontal vertical leaf floor vertices originalPaths originalComparisons centers

/-- Construct the original six path occurrences from a genuine whole-box pivot displacement bound.

The actual center is supplied once with its original lower-left image
readback. A positive squared center floor and true quarter-floor
variation derive the scanner's quarter-floor clearance. Original paths,
independent scans, reverse diagonal and shared centers are retained in
`LeafData`; neither a winding nor a proposed cancellation is supplied.
-/
def ofDisplacement (horizontal vertical : Sparse Rational 2) (leaf : Box) (center : Point Rational)
    (floor : Rational) (positive : 0 < floor)
    (center_eq : center = image horizontal vertical (vertices leaf 0))
    (centerFloor : floor ≤ center.x ^ 2 + center.y ^ 2)
    (near : ∀ point, leaf.Contains point →
      ((image horizontal vertical point).x - center.x) ^ 2 +
        ((image horizontal vertical point).y - center.y) ^ 2 < floor / 4) :
    LeafData horizontal vertical leaf floor :=
  let parameters := vertices leaf
  let originalPaths := paths horizontal vertical parameters
  have inside := vertices_inside leaf
  have unit := paths_unit horizontal vertical parameters
  have realized := paths_value horizontal vertical parameters
  have uniform : ImageFloor horizontal vertical leaf (floor / 4) := by
    intro point pointInside
    exact Point.Vector.Pivot.normSq_lower_of_displacement center (image horizontal vertical point) floor
      centerFloor (near point pointInside).le
  let originalComparisons := scans horizontal vertical leaf parameters originalPaths unit realized inside
    (floor / 4) (Purelib.Data.Rat.Fraction.Order.Field.div_pos_direct positive (by decide)) uniform
  let centers : VectorData (Point Rational) 2 := .cons center (.cons center .nil)
  have centers_eq : ∀ face : Fin 2, centers face = center := by
    intro face
    refine Fin.cases rfl (fun rest => Fin.cases rfl (fun empty => Fin.elim0 empty) rest) face
  have products : CoordinateProducts Quadrilateral.surface.incidence originalComparisons
      (fun face => Point.Vector.Pivot.axis (centers face)) := by
    apply coordinateProducts_of_displacement Quadrilateral.surface.incidence originalComparisons centers
      (fun _ => floor) (fun _ => positive) (by intro face; rewrite [centers_eq]; exact centerFloor)
    intro corner time timeInside
    let slot := Quadrilateral.surface.incidence.slot corner
    let actual := comparison originalComparisons slot
    have lower := timeInside.1
    have upper := timeInside.2
    rewrite [actual.start_eq, (unit slot).1] at lower
    rewrite [actual.stop_eq, (unit slot).2] at upper
    have pointInside := parameter_inside leaf parameters inside slot time lower upper
    have paid := near (parameter parameters slot time) pointInside
    have readback := realized slot time
    have horizontalReading := congrArg Pair.re readback
    have verticalReading := congrArg Pair.im readback
    rewrite [centers_eq corner.face, horizontalReading, verticalReading]
    exact paid
  ⟨parameters, originalPaths, originalComparisons, centers, inside, unit, realized,
    paths_endpoints horizontal vertical parameters, paths_opposite horizontal vertical parameters,
    ⟨parameters 0, ⟨0, by decide, by decide, (Affine.line_zero _ _).symm⟩,
      fun face => (centers_eq face).trans center_eq⟩,
    (by intro face; rewrite [centers_eq]; exact centerFloor), products⟩

/-- The displacement constructor retains the same original canonical box-vertex bank. -/
theorem ofDisplacement_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (center : Point Rational)
    (floor : Rational) (positive : 0 < floor)
    (center_eq : center = image horizontal vertical (vertices leaf 0))
    (centerFloor : floor ≤ center.x ^ 2 + center.y ^ 2)
    (near : ∀ point, leaf.Contains point →
      ((image horizontal vertical point).x - center.x) ^ 2 +
        ((image horizontal vertical point).y - center.y) ^ 2 < floor / 4) :
    (ofDisplacement horizontal vertical leaf center floor positive center_eq centerFloor near).vertices =
      vertices leaf := by
  dsimp only [ofDisplacement]

/-- Construct one retained original leaf's paths, independent scans and genuine face products exactly once.

The parameter vertices, polynomial bank, comparison bank and actual initial
image are retained before the final tuple is produced. Both face centers
share that same actual image; the coefficient caches remain supplied inputs.
-/
def ofLeaf (box : Box) (horizontal vertical : Sparse Rational 2) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells (depth box horizontalBounds verticalBounds floor) box)
    (uniform : ImageFloor horizontal vertical box floor) : LeafData horizontal vertical leaf floor :=
  let parameters := vertices leaf
  let originalPaths := paths horizontal vertical parameters
  have inside := vertices_inside leaf
  have unit := paths_unit horizontal vertical parameters
  have realized := paths_value horizontal vertical parameters
  have localFloor : ImageFloor horizontal vertical leaf floor := fun point inside =>
    uniform point ((PreparedBoxPartitions.cells_refine _ box member).contains inside)
  let originalComparisons := scans horizontal vertical leaf parameters originalPaths unit realized inside
    floor positive localFloor
  let center := image horizontal vertical (parameters 0)
  let centers : VectorData (Point Rational) 2 := .cons center (.cons center .nil)
  have centers_eq : ∀ face, centers face = image horizontal vertical (parameters 0) := by
    intro face
    refine Fin.cases rfl ?_ face
    intro face
    refine Fin.cases rfl ?_ face
    intro empty
    exact Fin.elim0 empty
  ⟨parameters, originalPaths, originalComparisons, centers, inside, unit, realized,
    paths_endpoints horizontal vertical parameters, paths_opposite horizontal vertical parameters,
    ⟨parameters 0, ⟨0, by decide, by decide, (Affine.line_zero _ _).symm⟩, centers_eq⟩,
    (by
      intro face
      rewrite [centers_eq face]
      exact localFloor (parameters 0) (inside 0)),
    leaf_products box horizontal vertical horizontalBounds verticalBounds horizontal_eq vertical_eq floor positive
      member uniform parameters inside originalPaths unit realized originalComparisons centers centers_eq⟩

set_option genInjectivity false in
/-- A dyadic leaf list and its stored dependent bank at the retained actual depth.

Every stored leaf has its own geometric certificate. The actual depth is
either selected by the supplied coefficient bounds or is zero for a leaf
independently certified on the whole box.
-/
structure Prepared (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner) (floor : Rational) where
  /-- The retained dyadic subdivision depth. -/
  actualDepth : Nat
  /-- The ordered list of dyadic leaf boxes at the retained depth. -/
  leaves : List Box
  /-- The dependent bank of certified leaf data for each leaf box. -/
  entries : DependentVector (fun index : Fin leaves.length =>
    LeafData horizontal vertical (leaves[index.val]'index.isLt) floor)
  /-- The retained depth is either the bound-computed depth or zero. -/
  depth_eq : actualDepth = depth box horizontalBounds verticalBounds floor ∨ actualDepth = 0
  /-- The retained leaf list equals the dyadic partition cells at the retained depth. -/
  leaves_eq : leaves = PreparedBoxPartitions.cells actualDepth box

/-- Build the entire original dyadic leaf bank once from actual supplied polynomial coefficient caches.

The bound pair, depth and leaf list remain outside the entry producer.
Each same retained leaf stores its parameter vertices, actual polynomial
occurrences, independent original comparisons and both shared face centers.
The true uniform image floor proves every local preparation succeeds.
-/
def ofBounds (box : Box) (horizontal vertical : Sparse Rational 2) (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    Prepared box horizontal vertical horizontalBounds verticalBounds floor :=
  let actualDepth := depth box horizontalBounds verticalBounds floor
  let leaves := PreparedBoxPartitions.cells actualDepth box
  let entries := DependentVector.ofFn fun index : Fin leaves.length =>
    ofLeaf box horizontal vertical horizontalBounds verticalBounds horizontal_eq vertical_eq floor positive
      (leaves[index.val]'index.isLt) (List.getElem_mem index.isLt) uniform
  ⟨actualDepth, leaves, entries, Or.inl rfl, rfl⟩

/-- Read a same stored original leaf structure directly without rebuilding its paths, comparisons or center. -/
@[expose] def getLeaf {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (index : Fin prepared.leaves.length) : LeafData horizontal vertical (prepared.leaves[index.val]'index.isLt) floor :=
  prepared.entries.get index

/-- The quantitative constructor uses the depth computed from its supplied caches. -/
theorem ofBounds_depth (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    (ofBounds box horizontal vertical horizontalBounds verticalBounds horizontal_eq vertical_eq
      floor positive uniform).actualDepth =
      depth box horizontalBounds verticalBounds floor := (rfl)

/-- The retained leaf list is exactly the original dyadic partition at that same cached depth. -/
theorem prepared_leaves {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor) :
    prepared.leaves = PreparedBoxPartitions.cells prepared.actualDepth box := prepared.leaves_eq

/-- Every bounded stored leaf belongs to the same original dyadic cell list at its retained depth. -/
theorem leaf_mem_cells {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (index : Fin prepared.leaves.length) :
    prepared.leaves[index.val]'index.isLt ∈ PreparedBoxPartitions.cells prepared.actualDepth box :=
  Eq.ndrec (motive := fun values : List Box => prepared.leaves[index.val]'index.isLt ∈ values)
    (List.getElem_mem index.isLt) (prepared_leaves prepared)

/-- Adopt one bounded code in the same retained original leaf bank using its actual width equation.

Only the code's bound is transported through the original dyadic
cardinality and saved leaf-list identity. The retained preparation and
all powers and cell lists occur only in erased evidence.
-/
def leafIndex {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    {width : Nat} (size : width = 4 ^ prepared.actualDepth) (index : Fin width) : Fin prepared.leaves.length :=
  Fin.cast (size.trans ((PreparedBoxPartitions.cells_length prepared.actualDepth box).symm.trans
    (congrArg List.length (prepared_leaves prepared)).symm)) index

/-- The adopted original leaf code retains exactly its stored natural value. -/
theorem leafIndex_val {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    {width : Nat} (size : width = 4 ^ prepared.actualDepth) (index : Fin width) :
    (leafIndex prepared size index).val = index.val := by
  exact Eq.trans rfl rfl

/-- The same adopted code reads its original dyadic cell from the actual saved leaf bank. -/
theorem leafIndex_cell {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    {width : Nat} (size : width = 4 ^ prepared.actualDepth) (index : Fin width) :
    prepared.leaves[(leafIndex prepared size index).val]'(leafIndex prepared size index).isLt =
      (PreparedBoxPartitions.cells prepared.actualDepth box)[index.val]'
        (by rewrite [PreparedBoxPartitions.cells_length, ← size]; exact index.isLt) :=
  getElem_congr (prepared_leaves prepared) rfl (leafIndex prepared size index).isLt

/-- Embed one actual retained child-cell code in the same original prepared parent bank.

The true depth and width equations bind both original bounds. The supplied
width remains outside entry production; only the original row-major block
operation runs on its actual child code. No cell or scan is reconstructed.
-/
def childIndex {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length) :
    Fin prepared.leaves.length :=
  let row : Fin 4 := ⟨(if yHigh then 2 else 0) + (if xHigh then 1 else 0), by
    cases xHigh <;> cases yHigh <;> decide⟩
  have childSize : (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length = width :=
    (PreparedBoxPartitions.cells_length level _).trans width_eq.symm
  have parentSize : prepared.leaves.length = 4 * width := calc
    prepared.leaves.length = (PreparedBoxPartitions.cells prepared.actualDepth box).length :=
      congrArg List.length (prepared_leaves prepared)
    _ = 4 ^ prepared.actualDepth := PreparedBoxPartitions.cells_length _ _
    _ = 4 ^ (level + 1) := congrArg (fun depth : Nat => 4 ^ depth) levels
    _ = 4 ^ level * 4 := pow_succ 4 level
    _ = 4 * 4 ^ level := Nat.mul_comm _ _
    _ = 4 * width := congrArg (fun value : Nat => 4 * value) width_eq.symm
  Fin.cast parentSize.symm (block (width := width) row (Fin.cast childSize index))

/-- The same original embedded child code reads its actual cached row-major offset. -/
theorem childIndex_val {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length) :
    (childIndex prepared level width levels width_eq xHigh yHigh index).val =
      ((if yHigh then 2 else 0) + (if xHigh then 1 else 0)) * width + index.val := by
  exact Eq.trans rfl rfl

/-- The original embedded code reads exactly the supplied child's same retained dyadic cell.

Both bounded readings use their original parent lists. The actual depth
equation transports the stored parent bank, and the original child-block
readback identifies the cell without any list or entry factory.
-/
theorem childIndex_cell {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length) :
    prepared.leaves[(childIndex prepared level width levels width_eq xHigh yHigh index).val]'
        (childIndex prepared level width levels width_eq xHigh yHigh index).isLt =
      (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh))[index.val]'index.isLt := by
  let code := childIndex prepared level width levels width_eq xHigh yHigh index
  have leaves : prepared.leaves = PreparedBoxPartitions.cells (level + 1) box :=
    (prepared_leaves prepared).trans (congrArg (fun depth => PreparedBoxPartitions.cells depth box) levels)
  have sameList (first second : List Box) (same : first = second) (position : Nat)
      (firstBound : position < first.length) (secondBound : position < second.length) :
      first[position]'firstBound = second[position]'secondBound := by
    cases same
    rfl
  have sameIndex (values : List Box) (first second : Nat) (same : first = second)
      (firstBound : first < values.length) (secondBound : second < values.length) :
      values[first]'firstBound = values[second]'secondBound := by
    cases same
    rfl
  have parentBound : code.val < (PreparedBoxPartitions.cells (level + 1) box).length :=
    Eq.ndrec (motive := fun size => code.val < size) code.isLt (congrArg List.length leaves)
  have original := sameList _ _ leaves code.val code.isLt parentBound
  have scalar : code.val = ((if yHigh then 2 else 0) + (if xHigh then 1 else 0)) * 4 ^ level + index.val :=
    (childIndex_val prepared level width levels width_eq xHigh yHigh index).trans
      (congrArg (fun value => ((if yHigh then 2 else 0) + (if xHigh then 1 else 0)) * value + index.val) width_eq)
  have offsetBound : ((if yHigh then 2 else 0) + (if xHigh then 1 else 0)) * 4 ^ level + index.val <
      (PreparedBoxPartitions.cells (level + 1) box).length :=
    Eq.ndrec (motive := fun position => position < (PreparedBoxPartitions.cells (level + 1) box).length)
      parentBound scalar
  have small : index.val < 4 ^ level :=
    Eq.ndrec (motive := fun size => index.val < size) index.isLt
      (PreparedBoxPartitions.cells_length level (PreparedBoxPartitions.child box xHigh yHigh))
  exact original.trans ((sameIndex _ _ _ scalar parentBound offsetBound).trans
    (PreparedBoxPartitions.cells_child_readback level box xHigh yHigh index.val small offsetBound))

/-- Adopt the same complete stored parent entry under its genuine original child-cell index.

Only the original bounded parent lookup runs. Its actual cell equation
transports the existing tuple to the child view, preserving every retained
vertex, polynomial path, independent scan and pivot cache.
-/
def childLeaf {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length) :
    LeafData horizontal vertical
      ((PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh))[index.val]'index.isLt)
      floor :=
  Eq.ndrec (motive := fun leaf => LeafData horizontal vertical leaf floor)
    (getLeaf prepared (childIndex prepared level width levels width_eq xHigh yHigh index))
    (childIndex_cell prepared level width levels width_eq xHigh yHigh index)

/-- The original child view is the same complete retained parent entry, with only its exact cell index transported. -/
theorem childLeaf_original {box : Box} {horizontal vertical : Sparse Rational 2}
    {horizontalBounds verticalBounds : Horner} {floor : Rational}
    (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length) :
    HEq (childLeaf prepared level width levels width_eq xHigh yHigh index)
      (getLeaf prepared (childIndex prepared level width levels width_eq xHigh yHigh index)) := by
  have original {first second : Box} (same : first = second) (value : LeafData horizontal vertical first floor) :
      HEq (Eq.ndrec (motive := fun leaf => LeafData horizontal vertical leaf floor) value same) value := by
    cases same
    exact HEq.rfl
  exact original (childIndex_cell prepared level width levels width_eq xHigh yHigh index)
    (getLeaf prepared (childIndex prepared level width levels width_eq xHigh yHigh index))

/-- Every true original parameter-box point belongs to a retained actual leaf of the same finite preparation. -/
theorem prepared_covers {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (point : Canonical) (inside : box.Contains point) :
    ∃ leaf ∈ prepared.leaves, leaf.Contains point := by
  refine ⟨PreparedBoxPartitions.locate prepared.actualDepth box point, ?_,
    PreparedBoxPartitions.locate_contains prepared.actualDepth inside⟩
  rewrite [prepared_leaves prepared]
  exact PreparedBoxPartitions.locate_mem prepared.actualDepth box point

/-- The same filled leaf derives zero full turn, cut count and raw index for supplied scans in any positive parameter.

The original leaf retains its image coordinates, parameter vertices, paths,
centers, independent scans and whole-coordinate products. The supplied
comparisons concern those same paths. Actual endpoint incidence and the
original reverse diagonal sew the transported products without creating a
new grid, scanner or normalization sample.
-/
theorem leaf_readings_of_comparisons {horizontal vertical : Sparse Rational 2} {leaf : Box} {floor : Rational}
    (prepared : LeafData horizontal vertical leaf floor) {parameter : Rational} (positive : 0 < parameter)
    (supplied : Comparisons prepared.originalPaths parameter) :
    Lifted.sum positive (fun slot => (comparison supplied slot).traversal.turn)
        (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero positive ∧
      boundaryCrossings supplied = 0 ∧
        sumFin (fun index => (path prepared.originalPaths (.boundary index)).doubledWinding) = 0 := by
  rcases prepared.law with ⟨_inside, unit, _realized, endpoints, opposite, _centers, _floor, products⟩
  let coordinates := fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter)
  have actualEndpoints : Endpoints prepared.originalPaths (fun index =>
      (⟨(image horizontal vertical (prepared.vertices index)).x,
        (image horizontal vertical (prepared.vertices index)).y⟩ : Pair Rational parameter)) := by
    intro slot
    exact ⟨congrArg coordinates (endpoints slot).1, congrArg coordinates (endpoints slot).2⟩
  have actualProducts : CoordinateProducts Quadrilateral.surface.incidence supplied
      (fun face => Point.Vector.Pivot.axis (prepared.centers face)) := by
    intro corner
    exact Winding.Comparison.coordinateProducts_of_comparison
      (comparison prepared.originalComparisons (Quadrilateral.surface.incidence.slot corner))
      (comparison supplied (Quadrilateral.surface.incidence.slot corner)) _ (products corner)
  exact ⟨boundary_turn_eq_zero_of_coordinate_products positive Quadrilateral.surface.incidence supplied
      actualEndpoints unit opposite _ actualProducts,
    boundary_crossings_eq_zero_of_coordinate_products Quadrilateral.surface.incidence supplied
      actualEndpoints unit opposite _ actualProducts,
    boundary_raw_eq_zero_of_coordinate_products Quadrilateral.surface.incidence supplied
      actualEndpoints unit opposite _ actualProducts⟩

/-- Actual endpoints, original incidence and genuine diagonal reversal derive the retained leaf turn zero. -/
theorem leaf_turn_zero {horizontal vertical : Sparse Rational 2} {leaf : Box} {floor : Rational}
    (prepared : LeafData horizontal vertical leaf floor) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (comparison prepared.originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences Quadrilateral.disk) = Lifted.zero (by decide : (0 : Rational) < 1) := by
  exact (leaf_readings_of_comparisons prepared (by decide : (0 : Rational) < 1) prepared.originalComparisons).1

/-- A retained leaf slot inherits its actual whole-path coordinate products from the same original incidence corner.

The original center, axis, comparison and bounded slot remain unchanged.
The existing inverse occurrence law transports only the slot index; no
center, path, cover or scan is selected or reconstructed.
-/
theorem leaf_coordinate_products {horizontal vertical : Sparse Rational 2} {leaf : Box} {floor : Rational}
    (prepared : LeafData horizontal vertical leaf floor) (slot : Slot Quadrilateral.disk) :
    Comparison.CoordinateProducts (comparison prepared.originalComparisons slot)
      (Point.Vector.Pivot.axis (prepared.centers (Quadrilateral.surface.incidence.corner slot).face)) := by
  have actual := prepared.law.2.2.2.2.2.2.2 (Quadrilateral.surface.incidence.corner slot)
  exact Eq.mp (congrArg (fun selected => Comparison.CoordinateProducts
    (comparison prepared.originalComparisons selected)
    (Point.Vector.Pivot.axis (prepared.centers (Quadrilateral.surface.incidence.corner slot).face)))
      (Quadrilateral.surface.incidence.slot_corner slot)) actual

/-- The same original independently scanned leaf programs retain exact raw-factor-four cancellation. -/
theorem leaf_raw_zero {horizontal vertical : Sparse Rational 2} {leaf : Box} {floor : Rational}
    (prepared : LeafData horizontal vertical leaf floor) :
    Purelib.Algebra.FiniteSum.Fin.sumFin
      (fun index => (path prepared.originalPaths (.boundary index)).doubledWinding) = 0 := by
  exact (leaf_readings_of_comparisons prepared (by decide : (0 : Rational) < 1) prepared.originalComparisons).2.2

/-- Actual opposite parameter endpoints identify the whole two retained affine parameter paths in reverse order. -/
private theorem parameter_reverse (firstVertices secondVertices : VectorData Canonical 4)
    (firstSlot secondSlot : Slot Quadrilateral.disk)
    (initial : firstVertices firstSlot.edge.start = secondVertices secondSlot.edge.finish)
    (terminal : firstVertices firstSlot.edge.finish = secondVertices secondSlot.edge.start) (time : Rational) :
    parameter secondVertices secondSlot time = parameter firstVertices firstSlot (1 - time) := by
  dsimp only [parameter]
  rewrite [← initial, ← terminal]
  exact Affine.line_reverse _ _ time

/-- Two same-image leaf occurrences on a genuine shared parameter edge have opposite retained scan readings.

Both original leaf structures retain their own paths, comparisons, centers and
uniformly derived products. Their actual parameter endpoints meet in
reverse order. The complete physical image readbacks identify the whole
paths, so a single leaf's genuine coordinate products apply to both scans,
including their independently retained cut partitions and raw phases.
-/
theorem leaf_seam_readbacks {horizontal vertical : Sparse Rational 2} {firstLeaf secondLeaf : Box}
    {floor : Rational} (first : LeafData horizontal vertical firstLeaf floor)
    (second : LeafData horizontal vertical secondLeaf floor) (firstSlot secondSlot : Slot Quadrilateral.disk)
    (initial : first.vertices firstSlot.edge.start = second.vertices secondSlot.edge.finish)
    (terminal : first.vertices firstSlot.edge.finish = second.vertices secondSlot.edge.start) :
    (comparison first.originalComparisons firstSlot).traversal.crossings +
        (comparison second.originalComparisons secondSlot).traversal.crossings = 0 ∧
      (comparison second.originalComparisons secondSlot).traversal.turn =
        (comparison first.originalComparisons firstSlot).traversal.turn.inverse ∧
      (path first.originalPaths firstSlot).doubledWinding +
        (path second.originalPaths secondSlot).doubledWinding = 0 := by
  rcases first.law with
    ⟨_firstInside, firstUnit, firstRealized, _firstEndpoints, _firstOpposite, _firstCenters, _firstFloor, firstProducts⟩
  rcases second.law with
    ⟨_secondInside, secondUnit, secondRealized, _secondEndpoints, _secondOpposite, _secondCenters, _secondFloor,
      _secondProducts⟩
  let a := comparison first.originalComparisons firstSlot
  let b := comparison second.originalComparisons secondSlot
  let corner := Quadrilateral.surface.incidence.corner firstSlot
  let imaginary := Point.Vector.Pivot.axis (first.centers corner.face)
  have products : Winding.Comparison.CoordinateProducts a imaginary := by
    have actual := firstProducts corner
    rewrite [Incidence.slot_corner] at actual
    exact actual
  have reading (time : Rational) : value (path second.originalPaths secondSlot) (1 : Rational) time =
      value (path first.originalPaths firstSlot) (1 : Rational) (1 - time) := by
    rewrite [secondRealized secondSlot time, firstRealized firstSlot (1 - time),
      parameter_reverse first.vertices second.vertices firstSlot secondSlot initial terminal time]
    rfl
  exact a.reversal_readbacks_of_coordinate_products b imaginary products
    (firstUnit firstSlot) (secondUnit secondSlot) reading

/-- A genuinely positive original coordinate triangle has three distinct actual vertices. -/
private theorem triangle_distinct (triangle : CoordinateTriangle)
    (positive : 0 < PreparedBoxTriangulation.coordinateArea triangle) :
    triangle.first ≠ triangle.second ∧ triangle.second ≠ triangle.third ∧ triangle.third ≠ triangle.first := by
  have first : triangle.first ≠ triangle.second := by
    intro same
    have zero : PreparedBoxTriangulation.coordinateArea triangle = 0 := by
      dsimp only [PreparedBoxTriangulation.coordinateArea, AffineTriangle.coordinateTriangleArea]
      have numerator : (triangle.second.re - triangle.first.re) * (triangle.third.im - triangle.first.im) -
          (triangle.second.im - triangle.first.im) * (triangle.third.re - triangle.first.re) = 0 := by
        rewrite [same]
        ring1
      rewrite [numerator]
      decide
    exact lt_irrefl 0 (positive.trans_eq zero)
  have second : triangle.second ≠ triangle.third := by
    intro same
    have zero : PreparedBoxTriangulation.coordinateArea triangle = 0 := by
      dsimp only [PreparedBoxTriangulation.coordinateArea, AffineTriangle.coordinateTriangleArea]
      have numerator : (triangle.second.re - triangle.first.re) * (triangle.third.im - triangle.first.im) -
          (triangle.second.im - triangle.first.im) * (triangle.third.re - triangle.first.re) = 0 := by
        rewrite [same]
        ring1
      rewrite [numerator]
      decide
    exact lt_irrefl 0 (positive.trans_eq zero)
  have third : triangle.third ≠ triangle.first := by
    intro same
    have zero : PreparedBoxTriangulation.coordinateArea triangle = 0 := by
      dsimp only [PreparedBoxTriangulation.coordinateArea, AffineTriangle.coordinateTriangleArea]
      have numerator : (triangle.second.re - triangle.first.re) * (triangle.third.im - triangle.first.im) -
          (triangle.second.im - triangle.first.im) * (triangle.third.re - triangle.first.re) = 0 := by
        rewrite [same]
        ring1
      rewrite [numerator]
      decide
    exact lt_irrefl 0 (positive.trans_eq zero)
  exact ⟨first, second, third⟩

/-- True positive original box faces give distinct labels in their same supplied coordinate mesh. -/
private theorem mesh_distinct (leaves : List Box) (proper : ∀ leaf ∈ leaves, leaf.Proper)
    (mesh : CoordinateTriangulation (PreparedBoxTriangulation.boxTriangles leaves)) :
    Corner.DistinctFaces mesh.triangulation := by
  intro face
  have positive := PreparedBoxTriangulation.boxTriangles_positive leaves proper (List.getElem_mem face.isLt)
  have distinct := triangle_distinct _ positive
  have coordinates := mesh.face_coordinates face
  exact ⟨(fun same => distinct.1 (coordinates.1.symm.trans
      ((congrArg mesh.coordinate same).trans coordinates.2.1))),
    (fun same => distinct.2.1 (coordinates.2.1.symm.trans
      ((congrArg mesh.coordinate same).trans coordinates.2.2))),
    (fun same => distinct.2.2 (coordinates.2.2.symm.trans
      ((congrArg mesh.coordinate same).trans coordinates.1)))⟩

set_option genInjectivity false in
/-- The retained raw coordinate occurrence bank and same actual active mesh have certified original occurrence tables.

This nominal structure keeps both vertex banks and their true original
relation. Its original mesh uses the unique supplied coordinate bank;
unused raw corner labels are not counted as active surface vertices.
No Euler value or global path comparison is part of this cache contract.
-/
structure Triangulated {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor) where
  /-- The raw coordinate occurrence list of all leaf triangles. -/
  rawVertices : List Canonical
  /-- The active coordinate triangulation mesh on the leaf triangles. -/
  mesh : CoordinateTriangulation (PreparedBoxTriangulation.boxTriangles prepared.leaves)
  /-- The gluing tables on the active triangulation. -/
  gluing : Gluing mesh.triangulation
  /-- The raw vertices equal the triangle vertex occurrence list. -/
  rawVertices_eq : rawVertices =
    CoordinateTriangulation.triangleVertices (PreparedBoxTriangulation.boxTriangles prepared.leaves)
  /-- The active mesh vertices equal the deduplicated raw vertex bank. -/
  vertices_eq : mesh.vertices = Deduplicate.deduplicateCandidates rawVertices
  /-- The active mesh vertex list has no duplicates. -/
  vertices_nodup : mesh.vertices.Nodup
  /-- The retained gluing carries checked inverse incidence tables. -/
  incidence : Incidence gluing

/-- Construct the same finite grid's active coordinate mesh and original bounded incidence tables from retained caches.

The original leaf list supplies its two ordered triangles per leaf. Raw
vertices, their genuine duplicate-free bank, the original lookup-indexed
faces and the original mesh are each materialized once. Actual proper
leaf geometry proves distinct faces, and original occurrence matching
constructs both inverse gluing tables without any boundary balance input.
-/
def triangulate {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (proper : box.Proper) : Triangulated prepared :=
  let triangles := PreparedBoxTriangulation.boxTriangles prepared.leaves
  let rawVertices := CoordinateTriangulation.triangleVertices triangles
  let vertices := Deduplicate.deduplicateCandidates rawVertices
  have members (index : Fin triangles.length) :
      (triangles[index.val]'index.isLt).first ∈ vertices ∧
        (triangles[index.val]'index.isLt).second ∈ vertices ∧
        (triangles[index.val]'index.isLt).third ∈ vertices := by
    have original := CoordinateTriangulation.triangleVertices_mem (List.getElem_mem index.isLt)
    exact ⟨(Deduplicate.mem_deduplicateCandidates _ rawVertices).mpr original.1,
      (Deduplicate.mem_deduplicateCandidates _ rawVertices).mpr original.2.1,
      (Deduplicate.mem_deduplicateCandidates _ rawVertices).mpr original.2.2⟩
  let faces := CoordinateTriangulation.indexedFacesOfVertices triangles vertices members
  have coordinates := CoordinateTriangulation.indexedFacesOfVertices_coordinates triangles vertices members
  let mesh := CoordinateTriangulation.ofFaces triangles vertices faces
    (fun index => (coordinates index).1) (fun index => (coordinates index).2.1)
    (fun index => (coordinates index).2.2)
  have caches := CoordinateTriangulation.ofFaces_caches triangles vertices faces
    (fun index => (coordinates index).1) (fun index => (coordinates index).2.1)
    (fun index => (coordinates index).2.2)
  have leafProper : ∀ leaf ∈ prepared.leaves, leaf.Proper := by
    intro leaf member
    have original : leaf ∈ PreparedBoxPartitions.cells prepared.actualDepth box := by
      rewrite [← prepared_leaves prepared]
      exact member
    exact PreparedBoxPartitions.cells_proper prepared.actualDepth proper original
  let certified := Gluing.ofTriangulation mesh.triangulation (mesh_distinct prepared.leaves leafProper mesh)
  have unique : mesh.vertices.Nodup := caches.1.symm ▸ Deduplicate.deduplicateCandidates_nodup rawVertices
  ⟨rawVertices, mesh, certified.val, rfl, caches.1, unique, certified.property⟩

/-- The actual original prepared-grid constructor retains genuine absence of opposite global boundary edges.

Its same cached indexed faces pass through the original finite
cancellation constructor. This readback concerns that retained mesh;
valid arbitrary incidence alone does not imply a reduced boundary.
-/
theorem triangulate_noReversePair {box : Box} {horizontal vertical : Sparse Rational 2}
    {horizontalBounds verticalBounds : Horner} {floor : Rational}
    (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor) (proper : box.Proper) :
    (triangulate prepared proper).mesh.triangulation.boundary.Pairwise (fun left right => left ≠ right.reverse) := by
  dsimp only [triangulate]
  exact CoordinateTriangulation.ofFaces_noReversePair _ _ _ _ _ _

/-- Canonical parameter corners concern the same retained entry at every original leaf index.

An arbitrary prepared structure retains its stated geometric leaf laws. This
additional exact proposition records the original corner provenance needed
to identify those entries with the independently indexed coordinate mesh.
-/
abbrev CanonicalVertices {box : Box} {horizontal vertical : Sparse Rational 2}
    {horizontalBounds verticalBounds : Horner} {floor : Rational}
    (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor) : Prop :=
  ∀ index : Fin prepared.leaves.length, (getLeaf prepared index).vertices =
    vertices (prepared.leaves[index.val]'index.isLt)

/-- Adopt one independently certified whole-box leaf as a depth-zero preparation.

The retained entry is the supplied leaf, including its original paths,
independent comparisons and centers. Its geometric certificate supplies the
local laws; no quantitative depth or displacement bound is inferred.
-/
def ofSingleLeaf (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner) (floor : Rational)
    (leaf : LeafData horizontal vertical box floor) :
    Prepared box horizontal vertical horizontalBounds verticalBounds floor :=
  ⟨0, [box], DependentVector.cons leaf DependentVector.nil, Or.inr rfl, rfl⟩

/-- A single adopted leaf retains its original canonical vertices. -/
theorem ofSingleLeaf_vertices (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner) (floor : Rational)
    (leaf : LeafData horizontal vertical box floor) (canonical : leaf.vertices = vertices box) :
    CanonicalVertices (ofSingleLeaf box horizontal vertical horizontalBounds verticalBounds floor leaf) := by
  intro index
  refine Fin.cases ?_ (fun empty => Fin.elim0 empty) index
  exact canonical

/-- The original leaf constructor retains its exact canonical parameter corner bank. -/
private theorem ofLeaf_vertices (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) (leaf : Box)
    (member : leaf ∈ PreparedBoxPartitions.cells (depth box horizontalBounds verticalBounds floor) box)
    (uniform : ImageFloor horizontal vertical box floor) :
    (ofLeaf box horizontal vertical horizontalBounds verticalBounds horizontal_eq vertical_eq
      floor positive leaf member uniform).vertices = vertices leaf := rfl

/-- Every cached entry of the actual whole-grid constructor retains its original canonical parameter corners. -/
theorem ofBounds_vertices (box : Box) (horizontal vertical : Sparse Rational 2)
    (horizontalBounds verticalBounds : Horner)
    (horizontal_eq : horizontalBounds = Sparse.Bounds.bounds horizontal box.normSqBound)
    (vertical_eq : verticalBounds = Sparse.Bounds.bounds vertical box.normSqBound)
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    CanonicalVertices (ofBounds box horizontal vertical horizontalBounds verticalBounds
      horizontal_eq vertical_eq floor positive uniform) := by
  intro index
  dsimp only [getLeaf, ofBounds]
  rewrite (config := {transparency := .default}) [DependentVector.ofFn_get]
  exact ofLeaf_vertices box horizontal vertical horizontalBounds verticalBounds horizontal_eq vertical_eq
    floor positive _ _ uniform

/-- The original child entry retains its canonical parameter corners from the same prepared parent bank.

The exact cell transport changes neither the cached vector nor its
original point data. The canonical parent readback and actual child-cell
equation derive all four child coordinates together.
-/
theorem childLeaf_vertices {box : Box} {horizontal vertical : Sparse Rational 2}
    {horizontalBounds verticalBounds : Horner} {floor : Rational}
    (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (canonical : CanonicalVertices prepared)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length) :
    (childLeaf prepared level width levels width_eq xHigh yHigh index).vertices =
      vertices ((PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh))[index.val]'
        index.isLt) := by
  have sameVector {first second : Box} (same : first = second) (value : LeafData horizontal vertical first floor) :
      (Eq.ndrec (motive := fun leaf => LeafData horizontal vertical leaf floor) value same).vertices =
        value.vertices := by
    cases same
    rfl
  have original := sameVector (childIndex_cell prepared level width levels width_eq xHigh yHigh index)
    (getLeaf prepared (childIndex prepared level width levels width_eq xHigh yHigh index))
  exact original.trans ((canonical _).trans
    (congrArg vertices (childIndex_cell prepared level width levels width_eq xHigh yHigh index)))

section Boundary

variable {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
  {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)

/-- Adopt the original dyadic side codes at the same retained preparation's exact leaf-list bound.

Only the original cardinality equation is transported. The actual depth
and returned code list are retained; this operation builds no leaf,
polynomial occurrence, comparison or mesh entry.
-/
def boundaryIndices (side : Fin 4) : List (Fin prepared.leaves.length) :=
  (congrArg List.length (prepared_leaves prepared)).symm ▸
    PreparedBoxPartitions.boundaryIndices prepared.actualDepth box side

/-- Adopt all four retained decomposition side banks at the same actual prepared leaf bound.

The complete supplied side vector and its ordered code-list pointers
survive one erased bound transport. No side, cell, mesh or scanner
producer runs inside this adopter.
-/
def sideIndices (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth) :
    VectorData (List (Fin prepared.leaves.length)) 4 :=
  let size := decomposition.width_eq.trans
    ((PreparedBoxPartitions.cells_length prepared.actualDepth box).symm.trans
      (congrArg List.length (prepared_leaves prepared)).symm)
  size ▸ decomposition.sides

/-- A retained side-code member belongs to the same adopted side bank at its exact original leaf index. -/
theorem sideIndices_mem (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (side : Fin 4) (code : Fin decomposition.width) (member : code ∈ decomposition.sides side) :
    leafIndex prepared decomposition.width_eq code ∈ sideIndices prepared decomposition side := by
  have transport {first last : Nat} (same : first = last) (values : VectorData (List (Fin first)) 4)
      (code : Fin first) (member : code ∈ values side) :
      Fin.cast same code ∈ (same ▸ values : VectorData (List (Fin last)) 4) side := by
    cases same
    exact member
  exact transport _ decomposition.sides code member

/-- Mapping an adopted original side bank reads the same original codes through their exact bound transport. -/
theorem sideIndices_map (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (side : Fin 4) {Value : Type*} (reading : Fin prepared.leaves.length → Value) :
    (sideIndices prepared decomposition side).map reading =
      (decomposition.sides side).map (fun code => reading (leafIndex prepared decomposition.width_eq code)) := by
  have transport {first last : Nat} (same : first = last) (values : VectorData (List (Fin first)) 4)
      (reading : Fin last → Value) :
      ((same ▸ values : VectorData (List (Fin last)) 4) side).map reading =
        (values side).map (fun code => reading (Fin.cast same code)) := by
    cases same
    rfl
  exact transport _ decomposition.sides reading

/-- Each adopted original side bank is the exact original prepared boundary word.

The supplied decomposition keeps its actual constructor provenance. The
proof transports the retained vector entry and uses the original
computed-side readback; it does not rebuild either code bank.
-/
theorem sideIndices_original (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth) (side : Fin 4) :
    sideIndices prepared decomposition side = boundaryIndices prepared side := by
  have entry {first last : Nat} (same : first = last) (values : VectorData (List (Fin first)) 4) :
      ((same ▸ values : VectorData (List (Fin last)) 4) side) = (same ▸ values side : List (Fin last)) := by
    cases same
    rfl
  cases original
  rcases prepared with ⟨actualDepth, leaves, entries, depthOriginal, leavesOriginal⟩
  cases leavesOriginal
  change ((show (PreparedBoxPartitions.decomposeSides actualDepth).width =
      (PreparedBoxPartitions.cells actualDepth box).length from
        (PreparedBoxPartitions.decomposeSides actualDepth).width_eq.trans
          (PreparedBoxPartitions.cells_length actualDepth box).symm) ▸
        (PreparedBoxPartitions.decomposeSides actualDepth).sides :
          VectorData (List (Fin (PreparedBoxPartitions.cells actualDepth box).length)) 4) side =
    PreparedBoxPartitions.boundaryIndices actualDepth box side
  exact (entry _ _).trans (PreparedBoxPartitions.decomposeSides_boundary actualDepth box side)

/-- The original quadrilateral slot corresponding to a bottom, right, top or left parameter side. -/
@[expose] def sideSlot (side : Fin 4) : Slot Quadrilateral.disk :=
  .boundary (Fin.cast Quadrilateral.cell_counts.1.symm
    (if side.val = 0 then (2 : Fin 4) else if side.val = 1 then 3 else if side.val = 2 then 0 else 1))

/-- The original slot's initial parameter vertex is the same actual counterclockwise box-side corner. -/
private theorem sideSlot_start (leaf : Box) (side : Fin 4) :
    vertices leaf (sideSlot side).edge.start = Corners.sideStart leaf side := by
  refine Fin.cases rfl (fun side => Fin.cases rfl (fun side =>
    Fin.cases rfl (fun side => Fin.cases rfl (fun empty => Fin.elim0 empty) side) side) side) side

/-- The original slot's terminal parameter vertex is the same actual counterclockwise box-side corner. -/
private theorem sideSlot_finish (leaf : Box) (side : Fin 4) :
    vertices leaf (sideSlot side).edge.finish = Corners.sideFinish leaf side := by
  refine Fin.cases rfl (fun side => Fin.cases rfl (fun side =>
    Fin.cases rfl (fun side => Fin.cases rfl (fun empty => Fin.elim0 empty) side) side) side) side

/-- Read one same stored original leaf-side polynomial occurrence without rebuilding its parent bank. -/
def boundaryPath (side : Fin 4) (index : Fin prepared.leaves.length) : PolynomialEdge :=
  let retained := getLeaf prepared index
  path retained.originalPaths (sideSlot side)

/-- Read that same original leaf-side occurrence's independently retained scan cache. -/
def boundaryComparison (side : Fin 4) (index : Fin prepared.leaves.length) :
    Comparison (boundaryPath prepared side index) (1 : Rational) :=
  let retained := getLeaf prepared index
  comparison retained.originalComparisons (sideSlot side)

/-- The side comparison reader returns the exact supplied original leaf comparison. -/
theorem boundaryComparison_original (side : Fin 4) (index : Fin prepared.leaves.length) :
    HEq (boundaryComparison prepared side index)
      (comparison (getLeaf prepared index).originalComparisons (sideSlot side)) := HEq.rfl

/-- The same stored side polynomial occurrence retains its actual original unit parameter endpoints. -/
theorem boundaryPath_unit (side : Fin 4) (index : Fin prepared.leaves.length) :
    (boundaryPath prepared side index).start = 0 ∧ (boundaryPath prepared side index).stop = 1 :=
  (getLeaf prepared index).law.2.1 (sideSlot side)

/-- Actual retained side-path endpoints are the physical images of their same original parameter-box corners. -/
theorem boundaryPath_endpoints (canonical : CanonicalVertices prepared) (side : Fin 4)
    (index : Fin prepared.leaves.length) :
    value (boundaryPath prepared side index) (1 : Rational) (boundaryPath prepared side index).start =
      ⟨(image horizontal vertical (Corners.sideStart (prepared.leaves[index.val]'index.isLt) side)).x,
        (image horizontal vertical (Corners.sideStart (prepared.leaves[index.val]'index.isLt) side)).y⟩ ∧
    value (boundaryPath prepared side index) (1 : Rational) (boundaryPath prepared side index).stop =
      ⟨(image horizontal vertical (Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side)).x,
        (image horizontal vertical (Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side)).y⟩ := by
  have original := (getLeaf prepared index).law.2.2.2.1 (sideSlot side)
  have first := (congrArg (fun parameters : VectorData Canonical 4 =>
    parameters (sideSlot side).edge.start) (canonical index)).trans (sideSlot_start _ side)
  have last := (congrArg (fun parameters : VectorData Canonical 4 =>
    parameters (sideSlot side).edge.finish) (canonical index)).trans (sideSlot_finish _ side)
  have firstImage := congrArg (fun point : Canonical =>
    (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) first
  have lastImage := congrArg (fun point : Canonical =>
    (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) last
  exact ⟨original.1.trans firstImage, original.2.trans lastImage⟩

/-- Every point on a saved original leaf-side path is its same polynomial image of the actual box-side interpolation.

The original leaf realization and canonical parameter vertices identify
the whole supplied polynomial path. Its independent comparison and unit
interval stay with the same retained leaf; no path is reconstructed.
-/
theorem boundaryPath_value (canonical : CanonicalVertices prepared) (side : Fin 4)
    (index : Fin prepared.leaves.length) (time : Rational) :
    value (boundaryPath prepared side index) (1 : Rational) time =
      let leaf := prepared.leaves[index.val]'index.isLt
      let point := Affine.line (Corners.sideStart leaf side)
        (Corners.sideFinish leaf side - Corners.sideStart leaf side) time
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1) := by
  have original := (getLeaf prepared index).law.2.2.1 (sideSlot side) time
  have first := (congrArg (fun parameters : VectorData Canonical 4 =>
    parameters (sideSlot side).edge.start) (canonical index)).trans (sideSlot_start _ side)
  have last := (congrArg (fun parameters : VectorData Canonical 4 =>
    parameters (sideSlot side).edge.finish) (canonical index)).trans (sideSlot_finish _ side)
  have actual := congrArg₂ (fun start finish : Canonical => Affine.line start (finish - start) time) first last
  exact original.trans (congrArg (fun point : Canonical =>
    (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) actual)

/-- The adopted same-preparation index bank retains the original geometric endpoint chain. -/
theorem boundary_cells_chain (reading : Canonical → Rational) (side : Fin 4) :
    EndpointInterval.Chain (reading (Corners.sideStart box side)) (reading (Corners.sideFinish box side))
      ((boundaryIndices prepared side).map (fun index =>
        (⟨reading (Corners.sideStart (prepared.leaves[index.val]'index.isLt) side),
          reading (Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side)⟩ : EndpointInterval))) := by
  rcases prepared with ⟨actualDepth, leaves, entries, scheduled, original⟩
  cases original
  exact PreparedBoxPartitions.boundaryIndices_chain reading actualDepth box side

/-- Each bounded adopted boundary index still reads a leaf on the same actual parent side. -/
theorem boundaryIndices_on_side (side : Fin 4) (index : Fin (boundaryIndices prepared side).length) :
    let selected := (boundaryIndices prepared side)[index.val]'index.isLt
    let leaf := prepared.leaves[selected.val]'selected.isLt
    if side.val = 0 then leaf.yLower = box.yLower
    else if side.val = 1 then leaf.xUpper = box.xUpper
    else if side.val = 2 then leaf.yUpper = box.yUpper
    else leaf.xLower = box.xLower := by
  rcases prepared with ⟨actualDepth, leaves, entries, scheduled, original⟩
  cases original
  exact PreparedBoxPartitions.boundaryIndices_on_side actualDepth box side index

/-- Supplied canonical box vertices identify the actual whole side of the same retained polynomial path bank. -/
theorem side_value (parent : Box) (parameters : VectorData Canonical 4)
    (originalPaths : Paths Quadrilateral.disk) (canonical : parameters = vertices parent)
    (realized : Realization horizontal vertical parameters originalPaths) (side : Fin 4) (time : Rational) :
    value (path originalPaths (sideSlot side)) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart parent side)
        (Corners.sideFinish parent side - Corners.sideStart parent side) time
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1) := by
  have actual := realized (sideSlot side) time
  have first := (congrArg (fun retained : VectorData Canonical 4 => retained (sideSlot side).edge.start)
    canonical).trans (sideSlot_start parent side)
  have last := (congrArg (fun retained : VectorData Canonical 4 => retained (sideSlot side).edge.finish)
    canonical).trans (sideSlot_finish parent side)
  have same := congrArg₂ (fun first last : Canonical => Affine.line first (last - first) time) first last
  exact actual.trans (congrArg (fun point : Canonical =>
    (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) same)

/-- A same-side child retains the actual transverse coordinates of both original side endpoints. -/
private theorem side_endpoint_support (parent child : Box) (side : Fin 4)
    (same : if side.val = 0 then child.yLower = parent.yLower
      else if side.val = 1 then child.xUpper = parent.xUpper
      else if side.val = 2 then child.yUpper = parent.yUpper else child.xLower = parent.xLower) :
    (if side.val = 0 then (Corners.sideStart child side).im = parent.yLower
      else if side.val = 1 then (Corners.sideStart child side).re = parent.xUpper
      else if side.val = 2 then (Corners.sideStart child side).im = parent.yUpper
      else (Corners.sideStart child side).re = parent.xLower) ∧
    (if side.val = 0 then (Corners.sideFinish child side).im = parent.yLower
      else if side.val = 1 then (Corners.sideFinish child side).re = parent.xUpper
      else if side.val = 2 then (Corners.sideFinish child side).im = parent.yUpper
      else (Corners.sideFinish child side).re = parent.xLower) := by
  revert same
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  all_goals intro same; exact ⟨same, same⟩

/-- Supplied same-leaf scans in any positive parameter read the original whole physical side exactly.

Actual canonical parameter vertices, the checked parent-side inventory and
true whole-curve values derive each affine restriction. The original
bounded leaf indices and both independent scan banks remain unchanged.
The supplied side owner is its original forward comparison or descending
reversal. Finite raw Chasles preserves signed crossings and complete
winding, including stationary pieces, axes and the included cut.
-/
theorem boundary_side_readbacks_of_comparisons {turnParameter : Rational} (positive : 0 < turnParameter)
    {wholeEdge : PolynomialEdge} (canonical : CanonicalVertices prepared)
    (proper : box.Proper) (side : Fin 4)
    (supplied : ∀ code, Comparison (boundaryPath prepared side code) turnParameter)
    (whole : Comparison wholeEdge turnParameter ⊕ Reversal wholeEdge turnParameter)
    (wholeUnit : Sum.elim (fun _ => wholeEdge.start = 0 ∧ wholeEdge.stop = 1)
      (fun _ => wholeEdge.start = 1 ∧ wholeEdge.stop = 0) whole)
    (wholeValues : ∀ time, value wholeEdge turnParameter time =
      let point := Affine.line (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side)
          (Sum.elim (fun _ => time) (fun _ => 1 - time) whole)
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational turnParameter)) :
    ((boundaryIndices prepared side).map (fun code =>
      (supplied code).traversal.crossings)).foldl
        Int.add 0 =
          (Sum.elim (fun compared : Comparison wholeEdge turnParameter => compared.traversal.crossings)
            (fun reversed : Reversal wholeEdge turnParameter => reversed.crossings) whole) ∧
      Lifted.sum positive (fun code => (supplied code).traversal.turn)
        (boundaryIndices prepared side) =
          (Sum.elim (fun compared : Comparison wholeEdge turnParameter => compared.traversal.turn)
            (fun reversed : Reversal wholeEdge turnParameter => reversed.turn) whole) := by
  let codes := boundaryIndices prepared side
  let indices := List.ofFn (fun index : Fin codes.length => index)
  let entry (index : Fin codes.length) : Fin prepared.leaves.length := codes[index.val]'index.isLt
  let edges (index : Fin codes.length) := boundaryPath prepared side (entry index)
  let comparisons (index : Fin codes.length) := supplied (entry index)
  let first (code : Fin prepared.leaves.length) := Corners.sideStart (prepared.leaves[code.val]'code.isLt) side
  let last (code : Fin prepared.leaves.length) := Corners.sideFinish (prepared.leaves[code.val]'code.isLt) side
  let transform (time : Rational) := Sum.elim (fun _ => time) (fun _ => 1 - time) whole
  have involution (time : Rational) : transform (transform time) = time := by
    cases whole with
    | inl compared => rfl
    | inr reversed => change 1 - (1 - time) = time; ring1
  have affine (first last time : Rational) :
      transform (first + time * (last - first)) =
        transform first + (transform last - transform first) * time := by
    cases whole with
    | inl compared => change first + time * (last - first) = first + (last - first) * time; ring1
    | inr reversed =>
        change 1 - (first + time * (last - first)) = (1 - first) + ((1 - last) - (1 - first)) * time
        ring1
  let project (point : Canonical) := transform (Corners.sideParameter box side point)
  let parameterInterval (code : Fin prepared.leaves.length) : EndpointInterval :=
    ⟨project (first code), project (last code)⟩
  let intervals (index : Fin codes.length) := parameterInterval (entry index)
  let origins (index : Fin codes.length) := (intervals index).start
  let slopes (index : Fin codes.length) := (intervals index).finish - (intervals index).start
  have entryMap : indices.map entry = codes :=
    (OfFn.Basic.map_ofFn (function := fun index : Fin codes.length => index) (transform := entry)).trans
      (OfFn.Basic.ofFn_getElem codes)
  have intervalMap : indices.map intervals = codes.map parameterInterval :=
    (Map.map_map parameterInterval entry indices).symm.trans (congrArg (List.map parameterInterval) entryMap)
  have actualChain := boundary_cells_chain prepared project side
  have firstRead : project (Corners.sideStart box side) = wholeEdge.start := by
    change transform (Corners.sideParameter box side (Corners.sideStart box side)) = wholeEdge.start
    rewrite [Corners.sideParameter_start]
    cases whole with
    | inl compared => exact wholeUnit.1.symm
    | inr reversed => exact (show (1 : Rational) - 0 = 1 by decide).trans wholeUnit.1.symm
  have lastRead : project (Corners.sideFinish box side) = wholeEdge.stop := by
    change transform (Corners.sideParameter box side (Corners.sideFinish box side)) = wholeEdge.stop
    rewrite [Corners.sideParameter_finish box proper side]
    cases whole with
    | inl compared => exact wholeUnit.2.symm
    | inr reversed => exact (show (1 : Rational) - 1 = 0 by decide).trans wholeUnit.2.symm
  have endpoints := congrArg₂ (fun first last => EndpointInterval.Chain first last (codes.map parameterInterval))
    firstRead lastRead
  have chainCode : EndpointInterval.Chain wholeEdge.start wholeEdge.stop (codes.map parameterInterval) :=
    Eq.mp endpoints actualChain
  have chain : EndpointInterval.Chain wholeEdge.start wholeEdge.stop (indices.map intervals) :=
    Eq.ndrec (motive := fun values => EndpointInterval.Chain wholeEdge.start wholeEdge.stop values)
      chainCode intervalMap.symm
  have realized (index : Fin codes.length) (time : Rational) :
      value (edges index) turnParameter time =
        value wholeEdge turnParameter (origins index + slopes index * time) := by
    let leaf := prepared.leaves[(entry index).val]'(entry index).isLt
    have supported := side_endpoint_support box leaf side (boundaryIndices_on_side prepared side index)
    have firstRead := Corners.line_sideParameter box proper side (first (entry index)) supported.1
    have lastRead := Corners.line_sideParameter box proper side (last (entry index)) supported.2
    have same := (congrArg₂ (fun first last : Canonical => Affine.line first (last - first) time)
      firstRead.symm lastRead.symm).trans
      (Affine.line_interpolate (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side)
        (Corners.sideParameter box side (first (entry index)))
        (Corners.sideParameter box side (last (entry index))) time)
    let firstParameter := Corners.sideParameter box side (first (entry index))
    let lastParameter := Corners.sideParameter box side (last (entry index))
    let physicalParameter := firstParameter + time * (lastParameter - firstParameter)
    have parameterRead : physicalParameter = transform (origins index + slopes index * time) := by
      have mapped : transform physicalParameter = origins index + slopes index * time :=
        affine firstParameter lastParameter time
      exact (involution physicalParameter).symm.trans (congrArg transform mapped)
    have mapped := same.trans (congrArg (Affine.line (Corners.sideStart box side)
      (Corners.sideFinish box side - Corners.sideStart box side)) parameterRead)
    have physical := boundaryPath_value prepared canonical side (entry index) time
    have actual := congrArg (fun point : Pair Rational 1 =>
      (⟨point.re, point.im⟩ : Pair Rational turnParameter)) physical
    exact actual.trans ((congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ :
        Pair Rational turnParameter)) mapped).trans
        (wholeValues (origins index + slopes index * time)).symm)
  have initial (index : Fin codes.length) : origins index + slopes index * (edges index).start =
      (intervals index).start := by
    have unit := boundaryPath_unit prepared side (entry index)
    change origins index + slopes index * (boundaryPath prepared side (entry index)).start = origins index
    rewrite [unit.1]
    ring1
  have terminal (index : Fin codes.length) : origins index + slopes index * (edges index).stop =
      (intervals index).finish := by
    have unit := boundaryPath_unit prepared side (entry index)
    change (intervals index).start + ((intervals index).finish - (intervals index).start) *
      (boundaryPath prepared side (entry index)).stop = (intervals index).finish
    rewrite [unit.2]
    ring1
  have counts : (indices.map (fun index => (comparisons index).traversal.crossings)).foldl Int.add 0 =
      (Sum.elim (fun compared : Comparison wholeEdge turnParameter => compared.traversal.crossings)
        (fun reversed : Reversal wholeEdge turnParameter => reversed.crossings) whole) := by
    cases whole with
    | inl compared =>
        exact compared.crossings_sum_of_affine_restrictions indices edges comparisons
          origins slopes intervals chain realized initial terminal
    | inr reversed =>
        exact reversed.crossings_sum_of_affine_restrictions indices edges comparisons
          origins slopes intervals chain realized initial terminal
  have turns : Lifted.sum positive
      (fun index => (comparisons index).traversal.turn) indices =
        (Sum.elim (fun compared : Comparison wholeEdge turnParameter => compared.traversal.turn)
          (fun reversed : Reversal wholeEdge turnParameter => reversed.turn) whole) := by
    cases whole with
    | inl compared =>
        exact compared.sum_turns_eq_of_affine_restrictions indices edges comparisons
          origins slopes intervals chain realized initial terminal
    | inr reversed =>
        exact reversed.sum_turns_eq_of_affine_restrictions indices edges comparisons
          origins slopes intervals chain realized initial terminal
  have countsMap := (Map.map_map (fun code => (supplied code).traversal.crossings) entry
    indices).symm.trans (congrArg (List.map (fun code => (supplied code).traversal.crossings))
      entryMap)
  constructor
  · exact (congrArg (fun values : List Int => values.foldl Int.add 0) countsMap).symm.trans counts
  · exact (Lifted.sum_getElem positive
      (fun code => (supplied code).traversal.turn) codes).symm.trans turns

/-- The same original ordered leaf-side scans read an independently retained whole polynomial side exactly.

Actual canonical parameter vertices, the checked parent-side inventory and
true whole-curve values derive each affine restriction. The original
bounded leaf indices and both independent scan banks remain unchanged.
The supplied side owner is its original forward comparison or descending
reversal. Finite raw Chasles preserves signed crossings and complete
winding, including stationary pieces, axes and the included cut.
-/
theorem boundary_side_readbacks {wholeEdge : PolynomialEdge} (canonical : CanonicalVertices prepared)
    (proper : box.Proper) (side : Fin 4)
    (whole : Comparison wholeEdge (1 : Rational) ⊕ Reversal wholeEdge (1 : Rational))
    (wholeUnit : Sum.elim (fun _ => wholeEdge.start = 0 ∧ wholeEdge.stop = 1)
      (fun _ => wholeEdge.start = 1 ∧ wholeEdge.stop = 0) whole)
    (wholeValues : ∀ time, value wholeEdge (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side)
          (Sum.elim (fun _ => time) (fun _ => 1 - time) whole)
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) :
    ((boundaryIndices prepared side).map (fun code =>
      (boundaryComparison prepared side code).traversal.crossings)).foldl
        Int.add 0 =
          (Sum.elim (fun compared : Comparison wholeEdge (1 : Rational) => compared.traversal.crossings)
            (fun reversed : Reversal wholeEdge (1 : Rational) => reversed.crossings) whole) ∧
      Lifted.sum (by decide : (0 : Rational) < 1) (fun code => (boundaryComparison prepared side code).traversal.turn)
        (boundaryIndices prepared side) =
          (Sum.elim (fun compared : Comparison wholeEdge (1 : Rational) => compared.traversal.turn)
            (fun reversed : Reversal wholeEdge (1 : Rational) => reversed.turn) whole) := by
  exact boundary_side_readbacks_of_comparisons prepared (by decide : (0 : Rational) < 1)
    canonical proper side (fun code => boundaryComparison prepared side code) whole wholeUnit wholeValues

/-- The actual stored polynomial side word chains the physical images of the original parent endpoints.

The same supplied preparations, parameter corners, polynomial occurrences
and independent scans remain retained. This geometric endpoint chain
uses only their genuine realization and the original ordered dyadic
boundary codes; no path factory or winding premise is consumed.
-/
theorem boundary_paths_chain (canonical : CanonicalVertices prepared)
    (reading : Pair Rational 1 → Rational) (side : Fin 4) :
    EndpointInterval.Chain
      (reading ⟨(image horizontal vertical (Corners.sideStart box side)).x,
        (image horizontal vertical (Corners.sideStart box side)).y⟩)
      (reading ⟨(image horizontal vertical (Corners.sideFinish box side)).x,
        (image horizontal vertical (Corners.sideFinish box side)).y⟩)
      ((boundaryIndices prepared side).map (fun index =>
        (⟨reading (value (boundaryPath prepared side index) 1 (boundaryPath prepared side index).start),
          reading (value (boundaryPath prepared side index) 1 (boundaryPath prepared side index).stop)⟩ :
            EndpointInterval))) := by
  have same : (boundaryIndices prepared side).map (fun index =>
      (⟨reading (value (boundaryPath prepared side index) 1 (boundaryPath prepared side index).start),
        reading (value (boundaryPath prepared side index) 1 (boundaryPath prepared side index).stop)⟩ :
          EndpointInterval)) = (boundaryIndices prepared side).map (fun index =>
      (⟨reading ⟨(image horizontal vertical (Corners.sideStart (prepared.leaves[index.val]'index.isLt) side)).x,
          (image horizontal vertical (Corners.sideStart (prepared.leaves[index.val]'index.isLt) side)).y⟩,
        reading ⟨(image horizontal vertical (Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side)).x,
          (image horizontal vertical (Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side)).y⟩⟩ :
            EndpointInterval)) := by
    apply Map.map_congr_left
    intro index member
    have original := boundaryPath_endpoints prepared canonical side index
    rewrite [original.1, original.2]
    rfl
  rewrite [same]
  exact boundary_cells_chain prepared (fun point =>
    reading ⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩) side

end Boundary

section Occurrences

variable {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
  {floor : Rational} (prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor)
  (mesh : CoordinateTriangulation (PreparedBoxTriangulation.boxTriangles prepared.leaves))

/-- Every vertex of the actual retained deduplicated grid belongs to a genuine original face-corner occurrence.

The same supplied raw bank equals the original ordered triangle-vertex
bank. Its deduplicated membership is transported through that exact
readback, and the original coordinate mesh's uniqueness identifies the
actual bounded corner vertex. No incident-link or Euler evidence is
assumed for the retained grid.
-/
theorem vertex_incident (realization : Triangulated prepared) (vertex : Fin realization.mesh.vertices.length) :
    ∃ corner : Corner realization.mesh.triangulation, corner.vertex = vertex := by
  have present : realization.mesh.coordinate vertex ∈ realization.mesh.vertices := List.getElem_mem vertex.isLt
  have selected : realization.mesh.coordinate vertex ∈ Deduplicate.deduplicateCandidates realization.rawVertices :=
    Eq.ndrec (motive := fun bank : List Canonical => realization.mesh.coordinate vertex ∈ bank)
      present realization.vertices_eq
  have raw := (Deduplicate.mem_deduplicateCandidates _ realization.rawVertices).mp selected
  have original : realization.mesh.coordinate vertex ∈
      CoordinateTriangulation.triangleVertices (PreparedBoxTriangulation.boxTriangles prepared.leaves) :=
    Eq.ndrec (motive := fun bank : List Canonical => realization.mesh.coordinate vertex ∈ bank)
      raw realization.rawVertices_eq
  exact CoordinateTriangulation.vertex_incident_of_mem realization.mesh realization.vertices_nodup vertex original

/-- The same actual global face occurrence selects its retained original box leaf by its bounded two-face index. -/
@[expose] def cornerLeaf (corner : Corner mesh.triangulation) : Fin prepared.leaves.length :=
  PreparedBoxTriangulation.boxIndex prepared.leaves corner.face

/-- A global lower or upper face keeps its actual original quadrilateral corner occurrence and cyclic position. -/
@[expose] def leafCorner (corner : Corner mesh.triangulation) : Corner Quadrilateral.disk :=
  ⟨if corner.face.val % 2 = 0 then 1 else 0, corner.position⟩

/-- Read the six-direction code of the actual outgoing corner in its same retained rectangular leaf.

The code records right, northeast, up, left, southwest and down in
counterclockwise order. Only the original face parity and cyclic
position are read; no vertex, path, comparison or mesh is rebuilt.
-/
def cornerDirection (corner : Corner mesh.triangulation) : Fin 6 :=
  localDirection (leafCorner prepared mesh corner)

/-- Embed one original local quadrilateral corner in its same retained global leaf occurrence.

The lower global triangle is the original local face one and the upper
triangle is local face zero. Only the supplied bounded leaf and retained
local corner fields reach the executable constructor.
-/
def ofLeafCorner (index : Fin prepared.leaves.length) (corner : Corner Quadrilateral.disk) :
    Corner mesh.triangulation :=
  ⟨⟨2 * index.val + (if corner.face.val = 0 then 1 else 0), by
      rewrite [PreparedBoxTriangulation.boxTriangles_length]
      have bounded := index.isLt
      split <;> omega0⟩, corner.position⟩

/-- The embedded original local corner retains its exact supplied leaf index. -/
theorem cornerLeaf_ofLeafCorner (index : Fin prepared.leaves.length) (corner : Corner Quadrilateral.disk) :
    cornerLeaf prepared mesh (ofLeafCorner prepared mesh index corner) = index := by
  apply Fin.ext
  change (2 * index.val + (if corner.face.val = 0 then 1 else 0)) / 2 = index.val
  split <;> omega0

/-- The embedded original local corner retains its same original face and cyclic position. -/
theorem leafCorner_ofLeafCorner (index : Fin prepared.leaves.length) (corner : Corner Quadrilateral.disk) :
    leafCorner prepared mesh (ofLeafCorner prepared mesh index corner) = corner := by
  rcases corner with ⟨face, position⟩
  refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) face
  · have odd : ¬ (2 * index.val + 1) % 2 = 0 := by omega0
    change (⟨if (2 * index.val + 1) % 2 = 0 then 1 else 0, position⟩ : Corner Quadrilateral.disk) =
      ⟨0, position⟩
    rewrite [ite_eq_right odd]
    rfl
  · have even : (2 * index.val + 0) % 2 = 0 := by omega0
    change (⟨if (2 * index.val + 0) % 2 = 0 then 1 else 0, position⟩ : Corner Quadrilateral.disk) =
      ⟨1, position⟩
    rewrite [ite_eq_left even]
    rfl

/-- The two original bounded leaf and local-corner readers recover the complete supplied global occurrence. -/
theorem ofLeafCorner_original (corner : Corner mesh.triangulation) :
    ofLeafCorner prepared mesh (cornerLeaf prepared mesh corner) (leafCorner prepared mesh corner) = corner := by
  apply Corner.ext
  · apply Fin.ext
    dsimp only [ofLeafCorner, cornerLeaf, PreparedBoxTriangulation.boxIndex, leafCorner]
    have remainderBound : corner.face.val % 2 < 2 := Nat.mod_lt _ (by decide)
    by_cases even : corner.face.val % 2 = 0
    · rewrite [ite_eq_left even]
      change 2 * (corner.face.val / 2) + 0 = corner.face.val
      omega0
    · rewrite [ite_eq_right even]
      change 2 * (corner.face.val / 2) + 1 = corner.face.val
      omega0
  · rfl

/-- Embed an actual leaf-side occurrence in the same original two-face global mesh.

Bottom and right use the retained lower face; top and left use its
following upper face. The original bounded leaf and cyclic corner code
remain the only executable inputs; no mesh or leaf factory is invoked.
-/
def boundaryCorner (index : Fin prepared.leaves.length) (side : Fin 4) : Corner mesh.triangulation :=
  ⟨⟨2 * index.val + (if side.val < 2 then 0 else 1), by
      rewrite [PreparedBoxTriangulation.boxTriangles_length]
      have actual := index.isLt
      split <;> omega0⟩,
    if side.val = 0 then 0 else if side.val = 3 then 2 else 1⟩

/-- The actual original global side-corner embedding recovers its same retained leaf index. -/
theorem boundaryCorner_leaf (index : Fin prepared.leaves.length) (side : Fin 4) :
    cornerLeaf prepared mesh (boundaryCorner prepared mesh index side) = index := by
  apply Fin.ext
  change (2 * index.val + (if side.val < 2 then 0 else 1)) / 2 = index.val
  split <;> omega0

/-- The actual original global corner embedding retains the same bounded quadrilateral side slot. -/
theorem boundaryCorner_slot (index : Fin prepared.leaves.length) (side : Fin 4) :
    Quadrilateral.surface.incidence.slot (leafCorner prepared mesh (boundaryCorner prepared mesh index side)) =
      sideSlot side := by
  have even : (2 * index.val) % 2 = 0 := by omega0
  have odd : ¬(2 * index.val + 1) % 2 = 0 := by omega0
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · change Quadrilateral.surface.incidence.slot (⟨if (2 * index.val) % 2 = 0 then 1 else 0, 0⟩ :
      Corner Quadrilateral.disk) = sideSlot 0
    rewrite [ite_eq_left even]
    rfl
  · change Quadrilateral.surface.incidence.slot (⟨if (2 * index.val) % 2 = 0 then 1 else 0, 1⟩ :
      Corner Quadrilateral.disk) = sideSlot 1
    rewrite [ite_eq_left even]
    rfl
  · change Quadrilateral.surface.incidence.slot (⟨if (2 * index.val + 1) % 2 = 0 then 1 else 0, 1⟩ :
      Corner Quadrilateral.disk) = sideSlot 2
    rewrite [ite_eq_right odd]
    rfl
  · change Quadrilateral.surface.incidence.slot (⟨if (2 * index.val + 1) % 2 = 0 then 1 else 0, 2⟩ :
      Corner Quadrilateral.disk) = sideSlot 3
    rewrite [ite_eq_right odd]
    rfl

/-- The exact retained leaf index and original side are determined by their embedded global corner occurrence. -/
theorem boundaryCorner_injective : Function.Injective
    (fun entry : Fin prepared.leaves.length × Fin 4 => boundaryCorner prepared mesh entry.1 entry.2) := by
  intro first last same
  have indices := (boundaryCorner_leaf prepared mesh first.1 first.2).symm.trans
    ((congrArg (cornerLeaf prepared mesh) same).trans (boundaryCorner_leaf prepared mesh last.1 last.2))
  have slots := congrArg (fun corner => Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner)) same
  rewrite [boundaryCorner_slot, boundaryCorner_slot] at slots
  have sideCodes : ∀ first last : Fin 4, sideSlot first = sideSlot last → first = last := by decide
  exact Prod.ext indices (sideCodes first.2 last.2 slots)

/-- Every actual global corner is one retained leaf side or one of that leaf's two opposite diagonal occurrences.

The original six local cyclic positions determine this finite
classification. The complete global occurrence is recovered through its
actual retained leaf and local-corner readers.
-/
theorem corner_cases (corner : Corner mesh.triangulation) :
    corner = ofLeafCorner prepared mesh (cornerLeaf prepared mesh corner) ⟨0, 0⟩ ∨
      corner = ofLeafCorner prepared mesh (cornerLeaf prepared mesh corner) ⟨1, 2⟩ ∨
      ∃ side : Fin 4, corner = boundaryCorner prepared mesh (cornerLeaf prepared mesh corner) side := by
  let index := cornerLeaf prepared mesh corner
  have localCases (selected : Corner Quadrilateral.disk) :
      ofLeafCorner prepared mesh index selected = ofLeafCorner prepared mesh index ⟨0, 0⟩ ∨
        ofLeafCorner prepared mesh index selected = ofLeafCorner prepared mesh index ⟨1, 2⟩ ∨
        ∃ side : Fin 4, ofLeafCorner prepared mesh index selected = boundaryCorner prepared mesh index side := by
    rcases selected with ⟨face, position⟩
    refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) face
    · refine Fin.cases (.inl rfl) (fun rest => Fin.cases (.inr (.inr ⟨2, rfl⟩))
        (fun rest => Fin.cases (.inr (.inr ⟨3, rfl⟩)) (fun empty => Fin.elim0 empty) rest) rest) position
    · refine Fin.cases (.inr (.inr ⟨0, rfl⟩)) (fun rest => Fin.cases (.inr (.inr ⟨1, rfl⟩))
        (fun rest => Fin.cases (.inr (.inl rfl)) (fun empty => Fin.elim0 empty) rest) rest) position
  have original := ofLeafCorner_original prepared mesh corner
  rcases localCases (leafCorner prepared mesh corner) with first | last | ⟨side, selected⟩
  · exact .inl (original.symm.trans first)
  · exact .inr (.inl (original.symm.trans last))
  · exact .inr (.inr ⟨side, original.symm.trans selected⟩)

/-- Read the actual stored polynomial occurrence of one global mesh corner without rebuilding any leaf data. -/
def cornerPath (corner : Corner mesh.triangulation) : PolynomialEdge :=
  let retained := getLeaf prepared (cornerLeaf prepared mesh corner)
  path retained.originalPaths (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner))

/-- Read the same original comparison cache of a global corner's retained polynomial occurrence. -/
def cornerComparison (corner : Corner mesh.triangulation) :
    Comparison (cornerPath prepared mesh corner) (1 : Rational) :=
  let retained := getLeaf prepared (cornerLeaf prepared mesh corner)
  comparison retained.originalComparisons (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner))

/-- The same embedded global boundary occurrence reads the exact original stored leaf-side polynomial. -/
theorem boundaryCorner_path (index : Fin prepared.leaves.length) (side : Fin 4) :
    cornerPath prepared mesh (boundaryCorner prepared mesh index side) = boundaryPath prepared side index := by
  have leaf := boundaryCorner_leaf prepared mesh index side
  have slot := boundaryCorner_slot prepared mesh index side
  have first := congrArg (fun code : Fin prepared.leaves.length =>
    path (getLeaf prepared code).originalPaths
      (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh (boundaryCorner prepared mesh index side)))) leaf
  have last := congrArg (fun selected : Slot Quadrilateral.disk =>
    path (getLeaf prepared index).originalPaths selected) slot
  exact first.trans last

/-- The same embedded global boundary occurrence returns its original independent leaf-side scan pointer. -/
theorem boundaryCorner_comparison (index : Fin prepared.leaves.length) (side : Fin 4) :
    HEq (cornerComparison prepared mesh (boundaryCorner prepared mesh index side))
      (boundaryComparison prepared side index) := by
  have adopt (first last : Fin prepared.leaves.length) (same : first = last)
      (left right : Slot Quadrilateral.disk) (slots : left = right) :
      HEq (comparison (getLeaf prepared first).originalComparisons left)
        (comparison (getLeaf prepared last).originalComparisons right) := by
    cases same
    cases slots
    exact HEq.rfl
  exact adopt _ _ (boundaryCorner_leaf prepared mesh index side) _ _
    (boundaryCorner_slot prepared mesh index side)

/-- A genuine child-side occurrence returns the complete original scan stored in its actual parent entry.

Only the proved cell index is transported. The global corner and child
view read the same original comparison, retaining its independent cover,
endpoint samples, cut partition and full lifted turn.
-/
theorem childCorner_comparison
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh yHigh : Bool)
    (index : Fin (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh yHigh)).length)
    (side : Fin 4) :
    HEq (cornerComparison prepared mesh
      (boundaryCorner prepared mesh (childIndex prepared level width levels width_eq xHigh yHigh index) side))
      (comparison (childLeaf prepared level width levels width_eq xHigh yHigh index).originalComparisons
        (sideSlot side)) := by
  have transport {first second : Box} (same : first = second) (entry : LeafData horizontal vertical first floor)
      (slot : Slot Quadrilateral.disk) :
      HEq (comparison
          (Eq.ndrec (motive := fun leaf => LeafData horizontal vertical leaf floor) entry same).originalComparisons
          slot) (comparison entry.originalComparisons slot) := by
    cases same
    exact HEq.rfl
  have original := (boundaryCorner_comparison prepared mesh
    (childIndex prepared level width levels width_eq xHigh yHigh index) side).trans
      (boundaryComparison_original prepared side
        (childIndex prepared level width levels width_eq xHigh yHigh index))
  exact original.trans (transport (childIndex_cell prepared level width levels width_eq xHigh yHigh index)
    (getLeaf prepared (childIndex prepared level width levels width_eq xHigh yHigh index)) (sideSlot side)).symm

/-- Both actual parameter endpoints of each selected original global occurrence remain the original unit endpoints. -/
theorem cornerPath_unit (corner : Corner mesh.triangulation) :
    (cornerPath prepared mesh corner).start = 0 ∧ (cornerPath prepared mesh corner).stop = 1 :=
  (getLeaf prepared (cornerLeaf prepared mesh corner)).law.2.1
    (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner))

/-- Each global corner's actual retained polynomial reads the same original whole-leaf physical image. -/
theorem cornerPath_value (corner : Corner mesh.triangulation) (time : Rational) :
    value (cornerPath prepared mesh corner) (1 : Rational) time =
      ⟨(image horizontal vertical
          (parameter (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices
            (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner)) time)).x,
        (image horizontal vertical
          (parameter (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices
            (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner)) time)).y⟩ :=
  (getLeaf prepared (cornerLeaf prepared mesh corner)).law.2.2.1
    (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner)) time

/-- The matched local corner has the same original parameter coordinate as its actual global mesh vertex.

Canonical provenance belongs to the retained preparation, while the supplied
mesh retains its own actual face-coordinate equations. The original ordered
lower/upper face readback identifies their occurrences without identifying
unrelated vertices or assuming any winding relation.
-/
theorem corner_vertex (canonical : CanonicalVertices prepared) (corner : Corner mesh.triangulation) :
    mesh.coordinate corner.vertex =
      (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices (leafCorner prepared mesh corner).vertex := by
  rewrite [canonical (cornerLeaf prepared mesh corner)]
  rcases corner with ⟨face, position⟩
  have triangle := PreparedBoxTriangulation.boxTriangles_get prepared.leaves face
  have coordinates := mesh.face_coordinates face
  by_cases lower : face.val % 2 = 0
  · rewrite [ite_eq_left lower] at triangle
    have first := coordinates.1.trans (congrArg CoordinateTriangle.first triangle)
    have second := coordinates.2.1.trans (congrArg CoordinateTriangle.second triangle)
    have third := coordinates.2.2.trans (congrArg CoordinateTriangle.third triangle)
    dsimp only [leafCorner]
    rewrite [ite_eq_left lower]
    refine Fin.cases ?_ ?_ position
    · exact first
    · intro position
      refine Fin.cases ?_ ?_ position
      · exact second
      · intro position
        refine Fin.cases ?_ ?_ position
        · exact third
        · intro empty
          exact Fin.elim0 empty
  · rewrite [ite_eq_right lower] at triangle
    have first := coordinates.1.trans (congrArg CoordinateTriangle.first triangle)
    have second := coordinates.2.1.trans (congrArg CoordinateTriangle.second triangle)
    have third := coordinates.2.2.trans (congrArg CoordinateTriangle.third triangle)
    dsimp only [leafCorner]
    rewrite [ite_eq_right lower]
    refine Fin.cases ?_ ?_ position
    · exact first
    · intro position
      refine Fin.cases ?_ ?_ position
      · exact second
      · intro position
        refine Fin.cases ?_ ?_ position
        · exact third
        · intro empty
          exact Fin.elim0 empty

/-- Advancing a global corner retains its same bounded original leaf index. -/
theorem cornerLeaf_next (corner : Corner mesh.triangulation) :
    cornerLeaf prepared mesh corner.next = cornerLeaf prepared mesh corner := rfl

/-- Advancing a global corner retains the same original local leaf corner in its actual cyclic order. -/
theorem leafCorner_next (corner : Corner mesh.triangulation) :
    leafCorner prepared mesh corner.next = (leafCorner prepared mesh corner).next := rfl

/-- Both original global edge vertices read the same retained original local parameter edge. -/
private theorem corner_edge_coordinates (canonical : CanonicalVertices prepared) (corner : Corner mesh.triangulation) :
    mesh.coordinate corner.edge.start =
      (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices (leafCorner prepared mesh corner).edge.start ∧
    mesh.coordinate corner.edge.finish =
      (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices (leafCorner prepared mesh corner).edge.finish := by
  have first := corner_vertex prepared mesh canonical corner
  have last := corner_vertex prepared mesh canonical corner.next
  rewrite [cornerLeaf_next, leafCorner_next] at last
  exact ⟨first, last⟩

/-- Each actual rectangular mesh edge has aligned or zero coordinate displacements.

The same retained canonical leaf endpoints determine the six original
edge directions. Horizontal and vertical cases have zero coordinate
product; the two diagonal cases use the nonnegative original widths.
-/
theorem corner_displacement_product_nonneg (canonical : CanonicalVertices prepared)
    (corner : Corner mesh.triangulation) :
    0 ≤ ((mesh.coordinate corner.edge.finish).re - (mesh.coordinate corner.edge.start).re) *
      ((mesh.coordinate corner.edge.finish).im - (mesh.coordinate corner.edge.start).im) := by
  have endpoints := corner_edge_coordinates prepared mesh canonical corner
  rewrite [endpoints.1, endpoints.2, canonical (cornerLeaf prepared mesh corner)]
  have localProduct (leaf : Box) (localCorner : Corner Quadrilateral.disk) :
      0 ≤ ((vertices leaf localCorner.edge.finish).re - (vertices leaf localCorner.edge.start).re) *
        ((vertices leaf localCorner.edge.finish).im - (vertices leaf localCorner.edge.start).im) := by
    rcases localCorner with ⟨face, position⟩
    refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) face
    · refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun rest =>
        Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) rest) position
      · change 0 ≤ (leaf.xUpper - leaf.xLower) * (leaf.yUpper - leaf.yLower)
        exact Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct leaf.x_valid)
          (Arithmetic.sub_nonneg_direct leaf.y_valid)
      · change 0 ≤ (leaf.xLower - leaf.xUpper) * (leaf.yUpper - leaf.yUpper)
        rewrite [show leaf.yUpper - leaf.yUpper = 0 by ring1, mul_zero]
        exact Basic.le_refl _
      · change 0 ≤ (leaf.xLower - leaf.xLower) * (leaf.yLower - leaf.yUpper)
        rewrite [show leaf.xLower - leaf.xLower = 0 by ring1, zero_mul]
        exact Basic.le_refl _
    · refine Fin.cases ?_ (fun rest => Fin.cases ?_ (fun rest =>
        Fin.cases ?_ (fun empty => Fin.elim0 empty) rest) rest) position
      · change 0 ≤ (leaf.xUpper - leaf.xLower) * (leaf.yLower - leaf.yLower)
        rewrite [show leaf.yLower - leaf.yLower = 0 by ring1, mul_zero]
        exact Basic.le_refl _
      · change 0 ≤ (leaf.xUpper - leaf.xUpper) * (leaf.yUpper - leaf.yLower)
        rewrite [show leaf.xUpper - leaf.xUpper = 0 by ring1, zero_mul]
        exact Basic.le_refl _
      · change 0 ≤ (leaf.xLower - leaf.xUpper) * (leaf.yLower - leaf.yUpper)
        have nonnegative := Arithmetic.mul_nonneg_direct (Arithmetic.sub_nonneg_direct leaf.x_valid)
          (Arithmetic.sub_nonneg_direct leaf.y_valid)
        exact nonnegative.trans_eq (by ring1)
  exact localProduct _ _

/-- The two original diagonal occurrences of one retained leaf are genuinely opposite indexed mesh edges.

Both endpoint equations come from the original local quadrilateral
vertices and the same canonical retained preparation. The supplied
coordinate-bank uniqueness identifies the actual original vertex labels.
-/
theorem leaf_diagonal_opposite (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (index : Fin prepared.leaves.length) :
    (ofLeafCorner prepared mesh index ⟨0, 0⟩).edge =
      (ofLeafCorner prepared mesh index ⟨1, 2⟩).edge.reverse := by
  have first := corner_edge_coordinates prepared mesh canonical (ofLeafCorner prepared mesh index ⟨0, 0⟩)
  have last := corner_edge_coordinates prepared mesh canonical (ofLeafCorner prepared mesh index ⟨1, 2⟩)
  rewrite [cornerLeaf_ofLeafCorner, leafCorner_ofLeafCorner] at first last
  exact mesh.edge_eq_of_coordinates unique _ _ (first.1.trans last.2.symm) (first.2.trans last.1.symm)

/-- A directed edge uniquely identifies its actual original corner occurrence in the proper uniform grid.

Positive leaf dimensions give six distinct signed edge directions. Equal
actual mesh endpoints therefore identify the same local corner and the
complete leaf box. Original interior separation rules out duplicate leaf
indices; the retained global face/parity codes then recover the same corner.
-/
theorem corner_eq_of_edge_eq (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (first second : Corner mesh.triangulation) (same : first.edge = second.edge) : first = second := by
  let firstCode := cornerLeaf prepared mesh first
  let secondCode := cornerLeaf prepared mesh second
  have firstMember := leaf_mem_cells prepared firstCode
  have secondMember := leaf_mem_cells prepared secondCode
  have firstProper := PreparedBoxPartitions.cells_proper prepared.actualDepth proper firstMember
  have secondProper := PreparedBoxPartitions.cells_proper prepared.actualDepth proper secondMember
  have firstEndpoints := corner_edge_coordinates prepared mesh canonical first
  have secondEndpoints := corner_edge_coordinates prepared mesh canonical second
  rewrite [canonical (cornerLeaf prepared mesh first)] at firstEndpoints
  rewrite [canonical (cornerLeaf prepared mesh second)] at secondEndpoints
  have initial := firstEndpoints.1.symm.trans
    ((congrArg (fun edge : OrientedEdge mesh.vertices.length => mesh.coordinate edge.start) same).trans
      secondEndpoints.1)
  have terminal := firstEndpoints.2.symm.trans
    ((congrArg (fun edge : OrientedEdge mesh.vertices.length => mesh.coordinate edge.finish) same).trans
      secondEndpoints.2)
  have localCorners := leaf_corner_eq_of_endpoints _ _ firstProper secondProper
    (leafCorner prepared mesh first) (leafCorner prepared mesh second) initial terminal
  have secondInitial := congrArg (fun selected : Corner Quadrilateral.disk =>
    vertices (prepared.leaves[secondCode.val]'secondCode.isLt) selected.edge.start) localCorners
  have secondTerminal := congrArg (fun selected : Corner Quadrilateral.disk =>
    vertices (prepared.leaves[secondCode.val]'secondCode.isLt) selected.edge.finish) localCorners
  have horizontal := (PreparedBoxPartitions.cells_widthX prepared.actualDepth box firstMember).trans
    (PreparedBoxPartitions.cells_widthX prepared.actualDepth box secondMember).symm
  have vertical := (PreparedBoxPartitions.cells_widthY prepared.actualDepth box firstMember).trans
    (PreparedBoxPartitions.cells_widthY prepared.actualDepth box secondMember).symm
  have cells := leaf_box_eq_of_endpoints _ _ horizontal vertical (leafCorner prepared mesh first)
    (initial.trans secondInitial.symm) (terminal.trans secondTerminal.symm)
  have unique : prepared.leaves.Nodup := by
    rewrite [prepared_leaves prepared]
    exact PreparedBoxPartitions.cells_nodup prepared.actualDepth proper
  have indices : firstCode = secondCode := Fin.ext
    (Nodup.getElem_index_injective unique firstCode.isLt secondCode.isLt cells)
  have halves := congrArg Fin.val indices
  change first.face.val / 2 = second.face.val / 2 at halves
  have parity := congrArg (fun corner : Corner Quadrilateral.disk => corner.face.val) localCorners
  dsimp only [leafCorner] at parity
  apply Corner.ext
  · apply Fin.ext
    by_cases firstEven : first.face.val % 2 = 0
    · by_cases secondEven : second.face.val % 2 = 0
      · omega0
      · rewrite [ite_eq_left firstEven, ite_eq_right secondEven] at parity
        cases parity
    · by_cases secondEven : second.face.val % 2 = 0
      · rewrite [ite_eq_right firstEven, ite_eq_left secondEven] at parity
        cases parity
      · omega0
  · exact congrArg (fun corner : Corner Quadrilateral.disk => corner.position) localCorners

/-- Every genuine original internal successor advances one step clockwise in the six retained grid directions.

Actual opposite mesh endpoints give reversed coordinate differences.
Proper original leaves identify their finite direction signs, and the
original mate-face advance selects the preceding outgoing direction.
The statement uses the same retained checked incidence and corners.
-/
theorem successor_direction_val {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (first second : Corner mesh.triangulation)
    (stepped : checked.successor first = some second) :
    (cornerDirection prepared mesh second).val =
      if (cornerDirection prepared mesh first).val = 0 then 5 else (cornerDirection prepared mesh first).val - 1 := by
  cases matched : checked.mate first with
  | none =>
      change (checked.mate first).map Corner.next = some second at stepped
      rewrite [matched] at stepped
      cases stepped
  | some paired =>
      change (checked.mate first).map Corner.next = some second at stepped
      rewrite [matched] at stepped
      have next : paired.next = second := Option.some.inj stepped
      have opposite := checked.mate_edge first paired matched
      have firstPoint := corner_edge_coordinates prepared mesh canonical first
      have pairedPoint := corner_edge_coordinates prepared mesh canonical paired
      rewrite [canonical (cornerLeaf prepared mesh first)] at firstPoint
      rewrite [canonical (cornerLeaf prepared mesh paired)] at pairedPoint
      have initial := firstPoint.1.symm.trans
        ((congrArg (fun edge : OrientedEdge mesh.vertices.length => mesh.coordinate edge.finish) opposite).symm.trans
          pairedPoint.2)
      have terminal := firstPoint.2.symm.trans
        ((congrArg (fun edge : OrientedEdge mesh.vertices.length => mesh.coordinate edge.start) opposite).symm.trans
          pairedPoint.1)
      have firstProper := PreparedBoxPartitions.cells_proper prepared.actualDepth proper
        (leaf_mem_cells prepared (cornerLeaf prepared mesh first))
      have pairedProper := PreparedBoxPartitions.cells_proper prepared.actualDepth proper
        (leaf_mem_cells prepared (cornerLeaf prepared mesh paired))
      rewrite [← next]
      exact leaf_reverse_direction _ _ firstProper pairedProper
        (leafCorner prepared mesh first) (leafCorner prepared mesh paired) initial terminal

/-- One actual vertex has at most one occurrence of each original rectangular corner kind.

The same retained dyadic leaves have uniform horizontal and vertical
widths. Their fixed local corner and actual common vertex therefore
recover the entire leaf box. Original interior separation identifies
the bounded leaf indices, and the original inverse reader recovers
the complete global corner occurrence.
-/
theorem corner_eq_of_vertex_leafCorner_eq (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (first second : Corner mesh.triangulation) (vertex : first.vertex = second.vertex)
    (kind : leafCorner prepared mesh first = leafCorner prepared mesh second) : first = second := by
  let firstCode := cornerLeaf prepared mesh first
  let secondCode := cornerLeaf prepared mesh second
  have firstMember := leaf_mem_cells prepared firstCode
  have secondMember := leaf_mem_cells prepared secondCode
  have horizontal := (PreparedBoxPartitions.cells_widthX prepared.actualDepth box firstMember).trans
    (PreparedBoxPartitions.cells_widthX prepared.actualDepth box secondMember).symm
  have vertical := (PreparedBoxPartitions.cells_widthY prepared.actualDepth box firstMember).trans
    (PreparedBoxPartitions.cells_widthY prepared.actualDepth box secondMember).symm
  have firstPoint := corner_vertex prepared mesh canonical first
  have secondPoint := corner_vertex prepared mesh canonical second
  rewrite [canonical firstCode] at firstPoint
  rewrite [canonical secondCode, ← kind] at secondPoint
  have initial := firstPoint.symm.trans ((congrArg mesh.coordinate vertex).trans secondPoint)
  have cells := leaf_box_eq_of_vertex _ _ horizontal vertical (leafCorner prepared mesh first) initial
  have unique : prepared.leaves.Nodup := by
    rewrite [prepared_leaves prepared]
    exact PreparedBoxPartitions.cells_nodup prepared.actualDepth proper
  have indices : firstCode = secondCode := Fin.ext
    (Nodup.getElem_index_injective unique firstCode.isLt secondCode.isLt cells)
  exact (ofLeafCorner_original prepared mesh first).symm.trans
    ((congrArg₂ (ofLeafCorner prepared mesh) indices kind).trans (ofLeafCorner_original prepared mesh second))

/-- Every duplicate-free original incident-corner word has at most six entries at one actual grid vertex.

The retained local-corner code maps those exact occurrences into the
six original rectangular corner kinds. Uniform dyadic dimensions and
canonical original coordinates make that map injective at the supplied
vertex, so the constructive bounded injection law derives the size bound.
-/
theorem corner_list_length_le_six (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (vertex : Fin mesh.vertices.length) (corners : List (Corner mesh.triangulation))
    (unique : corners.Nodup) (incident : ∀ corner ∈ corners, corner.vertex = vertex) : corners.length ≤ 6 := by
  let reading (index : Fin corners.length) : Fin 6 :=
    (leafCorner prepared mesh (corners[index.val]'index.isLt)).code
  apply Data.Fin.Cardinality.fin_card_le_of_injective_direct reading
  intro first second same
  have kinds := Corner.code_injective _ _ same
  have firstAt := incident (corners[first.val]'first.isLt) (List.getElem_mem first.isLt)
  have secondAt := incident (corners[second.val]'second.isLt) (List.getElem_mem second.isLt)
  have original := corner_eq_of_vertex_leafCorner_eq prepared mesh proper canonical _ _
    (firstAt.trans secondAt.symm) kinds
  exact Fin.ext (Nodup.getElem_index_injective unique first.isLt second.isLt original)

/-- The six retained rectangular local corner kinds have distinct outgoing direction codes. -/
private theorem localDirection_injective : Function.Injective localDirection := by
  have unique : ∀ firstFace secondFace : Fin 2, ∀ firstPosition secondPosition : Fin 3,
      2 * firstPosition.val + (if firstFace.val = 0 then 1 else 0) =
        2 * secondPosition.val + (if secondFace.val = 0 then 1 else 0) →
      firstFace = secondFace ∧ firstPosition = secondPosition := by decide
  rintro ⟨firstFace, firstPosition⟩ ⟨secondFace, secondPosition⟩ same
  have scalar := congrArg Fin.val same
  have actual := unique firstFace secondFace firstPosition secondPosition scalar
  cases actual.1
  cases actual.2
  rfl

/-- One actual original vertex has at most one retained corner of each genuine outgoing grid direction. -/
theorem corner_eq_of_vertex_direction_eq (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (first second : Corner mesh.triangulation) (vertex : first.vertex = second.vertex)
    (direction : cornerDirection prepared mesh first = cornerDirection prepared mesh second) : first = second :=
  corner_eq_of_vertex_leafCorner_eq prepared mesh proper canonical first second vertex
    (localDirection_injective direction)

/-- Every actual six-direction reading is reached by at most five original cyclic predecessor steps. -/
private theorem six_predecessor_reaches : ∀ first last : Fin 6,
    ∃ steps : Fin 6, Bijection.iterateForward
      (Predecessor.cyclicBijection (by decide : 0 < 6)).reverse steps.val first = last := by
  let previous := Predecessor.cyclicPredecessor (by decide : 0 < 6)
  have table : ∀ first last : Fin 6,
      last = first ∨ last = previous first ∨ last = previous (previous first) ∨
      last = previous (previous (previous first)) ∨ last = previous (previous (previous (previous first))) ∨
      last = previous (previous (previous (previous (previous first)))) := by decide
  intro first last
  let directions := (Predecessor.cyclicBijection (by decide : 0 < 6)).reverse
  have step (index : Fin 6) : directions.forward index = previous index :=
    Predecessor.cyclicBijection_backward (by decide) index
  have one : Bijection.iterateForward directions 1 first = previous first := step first
  have two : Bijection.iterateForward directions 2 first = previous (previous first) :=
    (step _).trans (congrArg previous one)
  have three : Bijection.iterateForward directions 3 first = previous (previous (previous first)) :=
    (step _).trans (congrArg previous two)
  have four : Bijection.iterateForward directions 4 first = previous (previous (previous (previous first))) :=
    (step _).trans (congrArg previous three)
  have five : Bijection.iterateForward directions 5 first =
      previous (previous (previous (previous (previous first)))) := (step _).trans (congrArg previous four)
  rcases table first last with same | same | same | same | same | same
  · exact ⟨0, same.symm⟩
  · exact ⟨1, one.trans same.symm⟩
  · exact ⟨2, two.trans same.symm⟩
  · exact ⟨3, three.trans same.symm⟩
  · exact ⟨4, four.trans same.symm⟩
  · exact ⟨5, five.trans same.symm⟩

/-- A retained grid rotation orbit with only genuine internal steps contains every corner at its original vertex.

The actual successor reads each preceding one of the six outgoing
rectangular directions. Original orbit closure retains all finite
iterates; the six-direction table reaches the supplied corner's actual
direction, and genuine uniform-cell geometry identifies that occurrence.
-/
theorem internal_rotation_orbit_covered {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (boundary : Bijection mesh.triangulation.boundary.length mesh.triangulation.boundary.length)
    (meeting : ∀ index : Fin mesh.triangulation.boundary.length,
      (mesh.triangulation.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (mesh.triangulation.boundary[index.val]'index.isLt).finish)
    {start : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)}
    (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (internal : ∀ entry ∈ orbit.nodes, checked.successor (Corner.ofCode mesh.triangulation entry) ≠ none)
    (corner : Corner mesh.triangulation) (vertex : corner.vertex = (Corner.ofCode mesh.triangulation start).vertex) :
    corner.code ∈ orbit.nodes := by
  let rotation := checked.rotation boundary
  let directions := (Predecessor.cyclicBijection (by decide : 0 < 6)).reverse
  let reading (entry : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)) :=
    cornerDirection prepared mesh (Corner.ofCode mesh.triangulation entry)
  have visited (steps : Nat) : Bijection.iterateForward rotation steps start ∈ orbit.nodes :=
    (orbit.iterate_mem_iff steps start).mpr orbit.start_mem
  have step (entry : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3))
      (member : entry ∈ orbit.nodes) : reading (rotation.forward entry) = directions.forward (reading entry) := by
    cases observed : checked.successor (Corner.ofCode mesh.triangulation entry) with
    | none => exact False.elim (internal entry member observed)
    | some next =>
        have current := checked.rotation_forward boundary entry
        rewrite [checked.closedSuccessor_of_successor boundary observed] at current
        have cornerRead := congrArg (Corner.ofCode mesh.triangulation) current
        rewrite [Corner.ofCode_code] at cornerRead
        have direction := successor_direction_val prepared mesh checked proper canonical _ next observed
        apply Fin.ext
        change (cornerDirection prepared mesh (Corner.ofCode mesh.triangulation (rotation.forward entry))).val = _
        rewrite [cornerRead, direction]
        have owned : directions.forward (reading entry) =
            Predecessor.cyclicPredecessor (by decide : 0 < 6) (reading entry) :=
          Predecessor.cyclicBijection_backward (by decide) (reading entry)
        rewrite [owned]
        change (if (reading entry).val = 0 then 5 else (reading entry).val - 1) =
          (Predecessor.cyclicPredecessor (by decide : 0 < 6) (reading entry)).val
        dsimp only [Predecessor.cyclicPredecessor]
        split <;> rfl
  have readings (steps : Nat) : reading (Bijection.iterateForward rotation steps start) =
      Bijection.iterateForward directions steps (reading start) := by
    induction steps with
    | zero => rfl
    | succ steps retained => exact (step _ (visited steps)).trans (congrArg directions.forward retained)
  obtain ⟨steps, reached⟩ := six_predecessor_reaches (reading start) (cornerDirection prepared mesh corner)
  have direction := (readings steps.val).trans reached
  have incident := checked.rotation_iterate_vertex boundary meeting steps.val start
  have same := corner_eq_of_vertex_direction_eq prepared mesh proper canonical _ corner
    (incident.trans vertex.symm) direction
  have actual := congrArg Corner.code same
  rewrite [Corner.code_ofCode] at actual
  rewrite [← actual]
  exact visited steps.val

/-- Genuinely reversed original mesh corners have opposite readings in their retained independent scans.

Canonical parameter vertices identify the actual endpoints of both
original leaf paths. Their whole physical images then reverse under the
unit parameter map. The original half-plane products derive crossing,
full lifted-turn and raw-factor-four cancellation without rescanning.
-/
theorem corner_reversal_readbacks (canonical : CanonicalVertices prepared)
    (first second : Corner mesh.triangulation) (opposite : first.edge = second.edge.reverse) :
    (cornerComparison prepared mesh first).traversal.crossings +
        (cornerComparison prepared mesh second).traversal.crossings = 0 ∧
      (cornerComparison prepared mesh second).traversal.turn =
        (cornerComparison prepared mesh first).traversal.turn.inverse ∧
      (cornerPath prepared mesh first).doubledWinding + (cornerPath prepared mesh second).doubledWinding = 0 := by
  have firstEndpoints := corner_edge_coordinates prepared mesh canonical first
  have secondEndpoints := corner_edge_coordinates prepared mesh canonical second
  have initial := firstEndpoints.1.symm.trans
    ((congrArg (fun edge : OrientedEdge mesh.vertices.length => mesh.coordinate edge.start) opposite).trans
      secondEndpoints.2)
  have terminal := firstEndpoints.2.symm.trans
    ((congrArg (fun edge : OrientedEdge mesh.vertices.length => mesh.coordinate edge.finish) opposite).trans
      secondEndpoints.1)
  exact leaf_seam_readbacks (getLeaf prepared (cornerLeaf prepared mesh first))
    (getLeaf prepared (cornerLeaf prepared mesh second))
    (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh first))
    (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh second))
    (by rewrite [Incidence.slot_edge, Incidence.slot_edge]; exact initial)
    (by rewrite [Incidence.slot_edge, Incidence.slot_edge]; exact terminal)

/-- The same embedded global corner has the actual original parameter-box side endpoints.

The supplied mesh's original face-coordinate laws and canonical leaf
provenance identify these vertices. The retained leaf, side, global
corner and independent scan owners remain unchanged.
-/
theorem boundaryCorner_vertices (canonical : CanonicalVertices prepared)
    (index : Fin prepared.leaves.length) (side : Fin 4) :
    mesh.coordinate (boundaryCorner prepared mesh index side).edge.start =
      Corners.sideStart (prepared.leaves[index.val]'index.isLt) side ∧
    mesh.coordinate (boundaryCorner prepared mesh index side).edge.finish =
      Corners.sideFinish (prepared.leaves[index.val]'index.isLt) side := by
  have original := corner_edge_coordinates prepared mesh canonical (boundaryCorner prepared mesh index side)
  have leaf := boundaryCorner_leaf prepared mesh index side
  have slot := boundaryCorner_slot prepared mesh index side
  have edges := (Quadrilateral.surface.incidence.slot_edge
    (leafCorner prepared mesh (boundaryCorner prepared mesh index side))).symm.trans
      (congrArg (fun selected : Slot Quadrilateral.disk => selected.edge) slot)
  have firstLeaf := congrArg (fun code : Fin prepared.leaves.length =>
    (getLeaf prepared code).vertices
      (leafCorner prepared mesh (boundaryCorner prepared mesh index side)).edge.start) leaf
  have lastLeaf := congrArg (fun code : Fin prepared.leaves.length =>
    (getLeaf prepared code).vertices
      (leafCorner prepared mesh (boundaryCorner prepared mesh index side)).edge.finish) leaf
  have firstEdge := congrArg (fun selected => (getLeaf prepared index).vertices selected.start) edges
  have lastEdge := congrArg (fun selected => (getLeaf prepared index).vertices selected.finish) edges
  have firstVertex := (congrArg (fun parameters : VectorData Canonical 4 =>
    parameters (sideSlot side).edge.start) (canonical index)).trans (sideSlot_start _ side)
  have lastVertex := (congrArg (fun parameters : VectorData Canonical 4 =>
    parameters (sideSlot side).edge.finish) (canonical index)).trans (sideSlot_finish _ side)
  exact ⟨original.1.trans (firstLeaf.trans (firstEdge.trans firstVertex)),
    original.2.trans (lastLeaf.trans (lastEdge.trans lastVertex))⟩

/-- A counterclockwise boundary start lies on its original side with the next parent corner excluded. -/
private def BoundaryStartRegion (box : Box) (side : Fin 4) (point : Canonical) : Prop :=
  if side.val = 0 then point.im = box.yLower ∧ point.re < box.xUpper
  else if side.val = 1 then point.re = box.xUpper ∧ point.im < box.yUpper
  else if side.val = 2 then point.im = box.yUpper ∧ box.xLower < point.re
  else point.re = box.xLower ∧ box.yLower < point.im

/-- The four genuine half-open parent-side regions have disjoint original side codes. -/
private theorem boundaryStartRegion_side_eq (proper : box.Proper) (point : Canonical)
    (first second : Fin 4) (left : BoundaryStartRegion box first point)
    (right : BoundaryStartRegion box second point) : first = second := by
  revert left right
  refine Fin.cases ?_ (fun first => Fin.cases ?_ (fun first =>
    Fin.cases ?_ (fun first => Fin.cases ?_ (fun empty => Fin.elim0 empty) first) first) first) first
  · refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun second =>
      Fin.cases ?_ (fun second => Fin.cases ?_ (fun empty => Fin.elim0 empty) second) second) second) second
    · intro _ _; rfl
    · intro left right; exact False.elim (left.2.ne right.1)
    · intro left right; exact False.elim (proper.2.ne (left.1.symm.trans right.1))
    · intro left right; exact False.elim (right.2.ne left.1.symm)
  · refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun second =>
      Fin.cases ?_ (fun second => Fin.cases ?_ (fun empty => Fin.elim0 empty) second) second) second) second
    · intro left right; exact False.elim (right.2.ne left.1)
    · intro _ _; rfl
    · intro left right; exact False.elim (left.2.ne right.1)
    · intro left right; exact False.elim (proper.1.ne (right.1.symm.trans left.1))
  · refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun second =>
      Fin.cases ?_ (fun second => Fin.cases ?_ (fun empty => Fin.elim0 empty) second) second) second) second
    · intro left right; exact False.elim (proper.2.ne (right.1.symm.trans left.1))
    · intro left right; exact False.elim (right.2.ne left.1)
    · intro _ _; rfl
    · intro left right; exact False.elim (left.2.ne right.1.symm)
  · refine Fin.cases ?_ (fun second => Fin.cases ?_ (fun second =>
      Fin.cases ?_ (fun second => Fin.cases ?_ (fun empty => Fin.elim0 empty) second) second) second) second
    · intro left right; exact False.elim (left.2.ne right.1.symm)
    · intro left right; exact False.elim (proper.1.ne (left.1.symm.trans right.1))
    · intro left right; exact False.elim (right.2.ne left.1.symm)
    · intro _ _; rfl

/-- Genuine original boundary membership and proper leaf dimensions place its start in the parent half-open region. -/
private theorem boundaryStartRegion_of_member (proper : box.Proper) (side : Fin 4)
    (index : Fin prepared.leaves.length) (member : index ∈ boundaryIndices prepared side) :
    BoundaryStartRegion box side (Corners.sideStart (prepared.leaves[index.val]'index.isLt) side) := by
  let leaf := prepared.leaves[index.val]'index.isLt
  have leafProper : leaf.Proper :=
    PreparedBoxPartitions.cells_proper prepared.actualDepth proper (leaf_mem_cells prepared index)
  have refines : leaf.Refines box :=
    PreparedBoxPartitions.cells_refine prepared.actualDepth box (leaf_mem_cells prepared index)
  rcases Membership.getElem_of_mem member with ⟨position, bound, selected⟩
  have parentSide := boundaryIndices_on_side prepared side ⟨position, bound⟩
  dsimp only at parentSide
  rewrite [selected] at parentSide
  change (if side.val = 0 then leaf.yLower = box.yLower
    else if side.val = 1 then leaf.xUpper = box.xUpper
    else if side.val = 2 then leaf.yUpper = box.yUpper
    else leaf.xLower = box.xLower) at parentSide
  revert parentSide
  refine Fin.cases ?_ (fun side => Fin.cases ?_ (fun side =>
    Fin.cases ?_ (fun side => Fin.cases ?_ (fun empty => Fin.elim0 empty) side) side) side) side
  · intro parentSide
    exact ⟨parentSide, leafProper.1.trans_le refines.2.1⟩
  · intro parentSide
    exact ⟨parentSide, leafProper.2.trans_le refines.2.2.2⟩
  · intro parentSide
    exact ⟨parentSide, refines.1.trans_lt leafProper.1⟩
  · intro parentSide
    exact ⟨parentSide, refines.2.2.1.trans_lt leafProper.2⟩

/-- An actual parent-boundary vertex starts at most one retained outgoing side occurrence.

Proper leaf widths exclude each next parent corner from that side's start
region. These four genuine half-open regions identify the original side
code. Uniform leaf dimensions and the actual common mesh vertex then
identify the complete original corner occurrence.
-/
theorem boundaryCorner_eq_of_vertex_eq (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (firstSide secondSide : Fin 4) (first second : Fin prepared.leaves.length)
    (firstMember : first ∈ boundaryIndices prepared firstSide)
    (secondMember : second ∈ boundaryIndices prepared secondSide)
    (vertex : (boundaryCorner prepared mesh first firstSide).vertex =
      (boundaryCorner prepared mesh second secondSide).vertex) :
    boundaryCorner prepared mesh first firstSide = boundaryCorner prepared mesh second secondSide := by
  have firstPoint := (boundaryCorner_vertices prepared mesh canonical first firstSide).1
  have secondPoint := (boundaryCorner_vertices prepared mesh canonical second secondSide).1
  have point := firstPoint.symm.trans ((congrArg mesh.coordinate vertex).trans secondPoint)
  have left := boundaryStartRegion_of_member prepared proper firstSide first firstMember
  have right := boundaryStartRegion_of_member prepared proper secondSide second secondMember
  rewrite [← point] at right
  have sides := boundaryStartRegion_side_eq proper _ firstSide secondSide left right
  cases sides
  have slots := (boundaryCorner_slot prepared mesh first firstSide).trans
    (boundaryCorner_slot prepared mesh second firstSide).symm
  have kinds := (Quadrilateral.surface.incidence.corner_slot
    (leafCorner prepared mesh (boundaryCorner prepared mesh first firstSide))).symm.trans
      ((congrArg Quadrilateral.surface.incidence.corner slots).trans
        (Quadrilateral.surface.incidence.corner_slot
          (leafCorner prepared mesh (boundaryCorner prepared mesh second firstSide))))
  exact corner_eq_of_vertex_leafCorner_eq prepared mesh proper canonical _ _ vertex kinds

/-- True opposite original parameter sides identify opposite actual indexed global corners.

Canonical cached parameter vertices and the supplied duplicate-free
coordinate bank identify the two bounded endpoint labels. Both original
corner occurrences and their independent path and comparison caches
remain unchanged.
-/
theorem sideOpposite_corners (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    {width : Nat} (size : width = 4 ^ prepared.actualDepth)
    (pair : PreparedBoxPartitions.SideOccurrence width × PreparedBoxPartitions.SideOccurrence width)
    (opposite : PreparedBoxPartitions.SideOpposite prepared.actualDepth box box size pair) :
    (boundaryCorner prepared mesh (leafIndex prepared size pair.1.1) pair.1.2).edge =
      (boundaryCorner prepared mesh (leafIndex prepared size pair.2.1) pair.2.2).edge.reverse := by
  have first := boundaryCorner_vertices prepared mesh canonical (leafIndex prepared size pair.1.1) pair.1.2
  have second := boundaryCorner_vertices prepared mesh canonical (leafIndex prepared size pair.2.1) pair.2.2
  rewrite [leafIndex_cell] at first second
  exact mesh.edge_eq_of_coordinates unique _ _
    (first.1.trans (opposite.1.trans second.2.symm))
    (first.2.trans (opposite.2.trans second.1.symm))

/-- Every pair in the retained computed side decomposition identifies genuine opposite original global corners. -/
theorem decomposedPair_corners (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (pair : PreparedBoxPartitions.SideOccurrence decomposition.width ×
      PreparedBoxPartitions.SideOccurrence decomposition.width) (member : pair ∈ decomposition.pairs) :
    (boundaryCorner prepared mesh (leafIndex prepared decomposition.width_eq pair.1.1) pair.1.2).edge =
      (boundaryCorner prepared mesh (leafIndex prepared decomposition.width_eq pair.2.1) pair.2.2).edge.reverse := by
  cases original
  exact sideOpposite_corners prepared mesh canonical unique _ pair
    (PreparedBoxPartitions.decomposeSides_opposite prepared.actualDepth box pair member)

/-- Every original leaf-side occurrence lies on a retained outer word or has a genuine opposite mesh occurrence.

The complete original code permutation supplies the actual outer member
or paired occurrence. Canonical retained vertices and their original
uniqueness certificate turn that pair's true endpoints into indexed
edge reversal; no boundary status is assumed.
-/
theorem boundaryCorner_alternative (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (index : Fin prepared.leaves.length) (side : Fin 4) :
    index ∈ sideIndices prepared decomposition side ∨
      ∃ other : Corner mesh.triangulation, (boundaryCorner prepared mesh index side).edge = other.edge.reverse := by
  cases original
  let retained := PreparedBoxPartitions.decomposeSides prepared.actualDepth
  let size := retained.width_eq.trans ((PreparedBoxPartitions.cells_length prepared.actualDepth box).symm.trans
    (congrArg List.length (prepared_leaves prepared)).symm)
  let code : Fin retained.width := Fin.cast size.symm index
  have adopted : leafIndex prepared retained.width_eq code = index := Fin.ext rfl
  rcases PreparedBoxPartitions.decomposeSides_cases prepared.actualDepth (code, side) with
      ⟨outer, member, sameSide⟩ | ⟨pair, member, selected⟩
  · cases sameSide
    have present := sideIndices_mem prepared retained side code member
    rewrite [adopted] at present
    exact .inl present
  · have opposite := decomposedPair_corners prepared mesh canonical unique retained rfl pair member
    rcases selected with first | last
    · rewrite [← first] at opposite
      change (boundaryCorner prepared mesh (leafIndex prepared retained.width_eq code) side).edge = _ at opposite
      rewrite [adopted] at opposite
      exact .inr ⟨_, opposite⟩
    · have reversed := ((congrArg (fun edge => edge.reverse) opposite).trans
        (OrientedEdge.reverse_reverse
          (boundaryCorner prepared mesh (leafIndex prepared retained.width_eq pair.2.1) pair.2.2).edge)).symm
      rewrite [← last] at reversed
      change (boundaryCorner prepared mesh (leafIndex prepared retained.width_eq code) side).edge = _ at reversed
      rewrite [adopted] at reversed
      exact .inr ⟨_, reversed⟩

/-- Actual retained sibling side codes identify genuinely opposite original corners in a duplicate-free global mesh.

The two supplied ordered code banks have their original dyadic provenance
and retain their separate bounded readings. True parent-side endpoint
chains identify the parameter coordinates; the same original deduplicated
vertex bank then identifies the actual indexed edges. No incidence or
winding equality is supplied as a premise.
-/
theorem vertical_child_corners (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (yHigh : Bool)
    (firstCodes : List (Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box false yHigh)).length))
    (secondCodes : List (Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box true yHigh)).length))
    (first_eq : firstCodes = PreparedBoxPartitions.boundaryIndices level
      (PreparedBoxPartitions.child box false yHigh) 1)
    (second_eq : secondCodes = (PreparedBoxPartitions.boundaryIndices level
      (PreparedBoxPartitions.child box true yHigh) 3).reverse)
    (position : Nat) (firstBound : position < firstCodes.length) (secondBound : position < secondCodes.length) :
    let first := childIndex prepared level width levels width_eq false yHigh (firstCodes[position]'firstBound)
    let second := childIndex prepared level width levels width_eq true yHigh (secondCodes[position]'secondBound)
    (boundaryCorner prepared mesh first 1).edge = (boundaryCorner prepared mesh second 3).edge.reverse := by
  let firstPair (index : Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box false yHigh)).length) : Canonical × Canonical :=
    let leaf := (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box false yHigh))[index.val]'
      index.isLt
    (Corners.sideStart leaf 1, Corners.sideFinish leaf 1)
  let secondPair (index : Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box true yHigh)).length) : Canonical × Canonical :=
    let leaf := (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box true yHigh))[index.val]'
      index.isLt
    (Corners.sideFinish leaf 3, Corners.sideStart leaf 3)
  have pairs := PreparedBoxPartitions.boundary_vertical_reversed level
    (PreparedBoxPartitions.child box false yHigh) (PreparedBoxPartitions.child box true yHigh) rfl rfl rfl
  rewrite [← first_eq, ← second_eq] at pairs
  change firstCodes.map firstPair = secondCodes.map secondPair at pairs
  have firstMapBound : position < (firstCodes.map firstPair).length :=
    Eq.ndrec (motive := fun size => position < size) firstBound (Map.length_map firstPair firstCodes).symm
  have secondMapBound : position < (secondCodes.map secondPair).length :=
    Eq.ndrec (motive := fun size => position < size) secondBound (Map.length_map secondPair secondCodes).symm
  have atPosition (first second : List (Canonical × Canonical)) (same : first = second)
      (leftBound : position < first.length) (rightBound : position < second.length) :
      first[position]'leftBound = second[position]'rightBound := by
    cases same
    rfl
  have sampled := (Map.getElem_map firstPair firstCodes position firstBound firstMapBound).symm.trans
    ((atPosition _ _ pairs firstMapBound secondMapBound).trans
      (Map.getElem_map secondPair secondCodes position secondBound secondMapBound))
  let first := childIndex prepared level width levels width_eq false yHigh (firstCodes[position]'firstBound)
  let second := childIndex prepared level width levels width_eq true yHigh (secondCodes[position]'secondBound)
  have firstCell := childIndex_cell prepared level width levels width_eq false yHigh
    (firstCodes[position]'firstBound)
  have secondCell := childIndex_cell prepared level width levels width_eq true yHigh
    (secondCodes[position]'secondBound)
  have firstMesh := boundaryCorner_vertices prepared mesh canonical first 1
  have secondMesh := boundaryCorner_vertices prepared mesh canonical second 3
  have firstInitial := firstMesh.1.trans (congrArg (fun leaf => Corners.sideStart leaf 1) firstCell)
  have firstTerminal := firstMesh.2.trans (congrArg (fun leaf => Corners.sideFinish leaf 1) firstCell)
  have secondInitial := secondMesh.1.trans (congrArg (fun leaf => Corners.sideStart leaf 3) secondCell)
  have secondTerminal := secondMesh.2.trans (congrArg (fun leaf => Corners.sideFinish leaf 3) secondCell)
  apply CoordinateTriangulation.edge_eq_of_coordinates mesh unique
  · exact firstInitial.trans ((congrArg Prod.fst sampled).trans secondTerminal.symm)
  · exact firstTerminal.trans ((congrArg Prod.snd sampled).trans secondInitial.symm)

/-- Actual retained sibling side codes identify genuinely opposite original corners in a duplicate-free global mesh.

The two supplied ordered code banks have their original dyadic provenance
and retain their separate bounded readings. True parent-side endpoint
chains identify the parameter coordinates; the same original deduplicated
vertex bank then identifies the actual indexed edges. No incidence or
winding equality is supplied as a premise.
-/
theorem horizontal_child_corners (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (level width : Nat) (levels : prepared.actualDepth = level + 1) (width_eq : width = 4 ^ level)
    (xHigh : Bool)
    (firstCodes : List (Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box xHigh false)).length))
    (secondCodes : List (Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box xHigh true)).length))
    (first_eq : firstCodes = PreparedBoxPartitions.boundaryIndices level
      (PreparedBoxPartitions.child box xHigh false) 2)
    (second_eq : secondCodes = (PreparedBoxPartitions.boundaryIndices level
      (PreparedBoxPartitions.child box xHigh true) 0).reverse)
    (position : Nat) (firstBound : position < firstCodes.length) (secondBound : position < secondCodes.length) :
    let first := childIndex prepared level width levels width_eq xHigh false (firstCodes[position]'firstBound)
    let second := childIndex prepared level width levels width_eq xHigh true (secondCodes[position]'secondBound)
    (boundaryCorner prepared mesh first 2).edge = (boundaryCorner prepared mesh second 0).edge.reverse := by
  let firstPair (index : Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box xHigh false)).length) : Canonical × Canonical :=
    let leaf := (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh false))[index.val]'
      index.isLt
    (Corners.sideStart leaf 2, Corners.sideFinish leaf 2)
  let secondPair (index : Fin (PreparedBoxPartitions.cells level
      (PreparedBoxPartitions.child box xHigh true)).length) : Canonical × Canonical :=
    let leaf := (PreparedBoxPartitions.cells level (PreparedBoxPartitions.child box xHigh true))[index.val]'
      index.isLt
    (Corners.sideFinish leaf 0, Corners.sideStart leaf 0)
  have pairs := PreparedBoxPartitions.boundary_horizontal_reversed level
    (PreparedBoxPartitions.child box xHigh false) (PreparedBoxPartitions.child box xHigh true) rfl rfl rfl
  rewrite [← first_eq, ← second_eq] at pairs
  change firstCodes.map firstPair = secondCodes.map secondPair at pairs
  have firstMapBound : position < (firstCodes.map firstPair).length :=
    Eq.ndrec (motive := fun size => position < size) firstBound (Map.length_map firstPair firstCodes).symm
  have secondMapBound : position < (secondCodes.map secondPair).length :=
    Eq.ndrec (motive := fun size => position < size) secondBound (Map.length_map secondPair secondCodes).symm
  have atPosition (first second : List (Canonical × Canonical)) (same : first = second)
      (leftBound : position < first.length) (rightBound : position < second.length) :
      first[position]'leftBound = second[position]'rightBound := by
    cases same
    rfl
  have sampled := (Map.getElem_map firstPair firstCodes position firstBound firstMapBound).symm.trans
    ((atPosition _ _ pairs firstMapBound secondMapBound).trans
      (Map.getElem_map secondPair secondCodes position secondBound secondMapBound))
  let first := childIndex prepared level width levels width_eq xHigh false (firstCodes[position]'firstBound)
  let second := childIndex prepared level width levels width_eq xHigh true (secondCodes[position]'secondBound)
  have firstCell := childIndex_cell prepared level width levels width_eq xHigh false
    (firstCodes[position]'firstBound)
  have secondCell := childIndex_cell prepared level width levels width_eq xHigh true
    (secondCodes[position]'secondBound)
  have firstMesh := boundaryCorner_vertices prepared mesh canonical first 2
  have secondMesh := boundaryCorner_vertices prepared mesh canonical second 0
  have firstInitial := firstMesh.1.trans (congrArg (fun leaf => Corners.sideStart leaf 2) firstCell)
  have firstTerminal := firstMesh.2.trans (congrArg (fun leaf => Corners.sideFinish leaf 2) firstCell)
  have secondInitial := secondMesh.1.trans (congrArg (fun leaf => Corners.sideStart leaf 0) secondCell)
  have secondTerminal := secondMesh.2.trans (congrArg (fun leaf => Corners.sideFinish leaf 0) secondCell)
  apply CoordinateTriangulation.edge_eq_of_coordinates mesh unique
  · exact firstInitial.trans ((congrArg Prod.fst sampled).trans secondTerminal.symm)
  · exact firstTerminal.trans ((congrArg Prod.snd sampled).trans secondInitial.symm)

/-- Every actual same-mesh corner lies inside the original parent parameter box. -/
theorem corner_inside (canonical : CanonicalVertices prepared) (corner : Corner mesh.triangulation) :
    box.Contains (mesh.coordinate corner.vertex) := by
  let index := cornerLeaf prepared mesh corner
  have member := leaf_mem_cells prepared index
  have refined := PreparedBoxPartitions.cells_refine prepared.actualDepth box member
  have localInside := (getLeaf prepared index).law.1 (leafCorner prepared mesh corner).vertex
  have inside := refined.contains localInside
  exact (corner_vertex prepared mesh canonical corner).symm ▸ inside

/-- The actual retained cyclic parameter vertices of every same-mesh corner have strictly positive signed area. -/
theorem corner_area_pos (proper : box.Proper) (corner : Corner mesh.triangulation) :
    0 < AffineTriangle.coordinateTriangleArea (mesh.coordinate corner.vertex)
      (mesh.coordinate corner.next.vertex) (mesh.coordinate corner.previous.vertex) := by
  have leafProper : ∀ leaf ∈ prepared.leaves, leaf.Proper := by
    intro leaf member
    have actual : leaf ∈ PreparedBoxPartitions.cells prepared.actualDepth box := prepared_leaves prepared ▸ member
    exact PreparedBoxPartitions.cells_proper prepared.actualDepth proper actual
  rcases corner with ⟨face, position⟩
  have positive := PreparedBoxTriangulation.boxTriangles_positive prepared.leaves leafProper
    (List.getElem_mem face.isLt)
  have coordinates := mesh.face_coordinates face
  let first := mesh.coordinate (mesh.triangulation.faces face).first
  let second := mesh.coordinate (mesh.triangulation.faces face).second
  let third := mesh.coordinate (mesh.triangulation.faces face).third
  have baseArea : 0 < AffineTriangle.coordinateTriangleArea first second third := by
    dsimp only [first, second, third]
    rewrite [coordinates.1, coordinates.2.1, coordinates.2.2]
    exact positive
  refine Fin.cases ?_ (fun position => Fin.cases ?_ (fun position =>
    Fin.cases ?_ (fun empty => Fin.elim0 empty) position) position) position
  · exact baseArea
  · exact (AffineTriangle.coordinateTriangleArea_cyclic first second third).symm ▸ baseArea
  · have same := (AffineTriangle.coordinateTriangleArea_cyclic second third first).trans
      (AffineTriangle.coordinateTriangleArea_cyclic first second third)
    exact same.symm ▸ baseArea

/-- A genuinely selected parent-side corner has no reversed face-edge occurrence in the same original mesh.

The original proper leaf and parent-side coordinate are derived from the
same retained dyadic bank. Every actual third vertex stays inside the
parent box; positive signed face area then forbids the reversed edge's
opposite supporting-line orientation.
-/
theorem boundaryCorner_no_opposite (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (side : Fin 4) (index : Fin prepared.leaves.length)
    (member : index ∈ boundaryIndices prepared side) (other : Corner mesh.triangulation) :
    other.edge ≠ (boundaryCorner prepared mesh index side).edge.reverse := by
  intro same
  let leaf := prepared.leaves[index.val]'index.isLt
  have leafProper : leaf.Proper :=
    PreparedBoxPartitions.cells_proper prepared.actualDepth proper (leaf_mem_cells prepared index)
  have vertices := boundaryCorner_vertices prepared mesh canonical index side
  have first := (congrArg (fun edge : OrientedEdge mesh.vertices.length =>
    mesh.coordinate edge.start) same).trans vertices.2
  have last := (congrArg (fun edge : OrientedEdge mesh.vertices.length =>
    mesh.coordinate edge.finish) same).trans vertices.1
  have thirdInside := corner_inside prepared mesh canonical other.previous
  have positive := corner_area_pos prepared mesh proper other
  change 0 < AffineTriangle.coordinateTriangleArea (mesh.coordinate other.edge.start)
    (mesh.coordinate other.edge.finish) (mesh.coordinate other.previous.vertex) at positive
  rewrite [first, last] at positive
  rcases Membership.getElem_of_mem member with ⟨position, bound, selected⟩
  have parentSide := boundaryIndices_on_side prepared side ⟨position, bound⟩
  dsimp only at parentSide
  rewrite [selected] at parentSide
  change (if side.val = 0 then leaf.yLower = box.yLower
    else if side.val = 1 then leaf.xUpper = box.xUpper
    else if side.val = 2 then leaf.yUpper = box.yUpper
    else leaf.xLower = box.xLower) at parentSide
  by_cases bottom : side.val = 0
  · rewrite [ite_eq_left bottom] at parentSide
    dsimp only [Corners.sideFinish, Corners.sideStart] at positive
    rewrite [ite_eq_left bottom, ite_eq_left bottom] at positive
    have reversed := AffineTriangle.lower_edge_rightward (Corners.lowerRight leaf) (Corners.lowerLeft leaf)
      (mesh.coordinate other.previous.vertex) box.yLower positive parentSide parentSide thirdInside.2.2.1
    exact lt_asymm leafProper.1 reversed
  · by_cases right : side.val = 1
    · rewrite [ite_eq_right bottom, ite_eq_left right] at parentSide
      dsimp only [Corners.sideFinish, Corners.sideStart] at positive
      rewrite [ite_eq_right bottom, ite_eq_right bottom, ite_eq_left right, ite_eq_left right] at positive
      have reversed := AffineTriangle.right_edge_upward (Corners.upperRight leaf) (Corners.lowerRight leaf)
        (mesh.coordinate other.previous.vertex) box.xUpper positive parentSide parentSide thirdInside.2.1
      exact lt_asymm leafProper.2 reversed
    · by_cases top : side.val = 2
      · rewrite [ite_eq_right bottom, ite_eq_right right, ite_eq_left top] at parentSide
        dsimp only [Corners.sideFinish, Corners.sideStart] at positive
        rewrite [ite_eq_right bottom, ite_eq_right bottom, ite_eq_right right, ite_eq_right right,
          ite_eq_left top, ite_eq_left top] at positive
        have reversed := AffineTriangle.upper_edge_leftward (Corners.upperLeft leaf) (Corners.upperRight leaf)
          (mesh.coordinate other.previous.vertex) box.yUpper positive parentSide parentSide thirdInside.2.2.2
        exact lt_asymm leafProper.1 reversed
      · rewrite [ite_eq_right bottom, ite_eq_right right, ite_eq_right top] at parentSide
        dsimp only [Corners.sideFinish, Corners.sideStart] at positive
        rewrite [ite_eq_right bottom, ite_eq_right bottom, ite_eq_right right, ite_eq_right right,
          ite_eq_right top, ite_eq_right top] at positive
        have reversed := AffineTriangle.left_edge_downward (Corners.lowerLeft leaf) (Corners.upperLeft leaf)
          (mesh.coordinate other.previous.vertex) box.xLower positive parentSide parentSide thirdInside.1
        exact lt_asymm leafProper.2 reversed

/-- Every actual original boundary slot comes from one retained parent-side occurrence.

All six original triangle corners are classified using their retained
leaf and cyclic position. Diagonals and computed side pairs have genuine
opposite occurrences, so the original reduced boundary and checked
incidence rule out their boundary status. The remaining original outer
word retains the exact same checked slot equation.
-/
theorem boundary_occurrences_complete {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (boundary : Fin mesh.triangulation.boundary.length) :
    ∃ side : Fin 4, ∃ index : Fin prepared.leaves.length,
      index ∈ sideIndices prepared decomposition side ∧
        checked.slot (boundaryCorner prepared mesh index side) = .boundary boundary := by
  have impossible (first last : Corner mesh.triangulation) (opposite : first.edge = last.edge.reverse)
      (selected : checked.slot first = .boundary boundary) : False := by
    have internal := (checked.internalOfOpposite reduced
      (corner_eq_of_edge_eq prepared mesh proper canonical) first last opposite).property.1
    have different := selected.symm.trans internal
    nomatch different
  let corner := checked.corner (.boundary boundary)
  have selected : checked.slot corner = .boundary boundary := checked.slot_corner (.boundary boundary)
  rcases corner_cases prepared mesh corner with first | last | ⟨side, same⟩
  · have opposite := leaf_diagonal_opposite prepared mesh canonical unique (cornerLeaf prepared mesh corner)
    rewrite [← first] at opposite
    exact False.elim (impossible _ _ opposite selected)
  · have opposite := leaf_diagonal_opposite prepared mesh canonical unique (cornerLeaf prepared mesh corner)
    have reversed := ((congrArg (fun edge => edge.reverse) opposite).trans
      (OrientedEdge.reverse_reverse
        (ofLeafCorner prepared mesh (cornerLeaf prepared mesh corner) ⟨1, 2⟩).edge)).symm
    rewrite [← last] at reversed
    exact False.elim (impossible _ _ reversed selected)
  · have actual : checked.slot (boundaryCorner prepared mesh (cornerLeaf prepared mesh corner) side) =
        .boundary boundary := (congrArg checked.slot same.symm).trans selected
    rcases boundaryCorner_alternative prepared mesh canonical unique decomposition original
        (cornerLeaf prepared mesh corner) side with outer | ⟨other, opposite⟩
    · exact ⟨side, cornerLeaf prepared mesh corner, outer, actual⟩
    · exact False.elim (impossible _ _ opposite actual)

/-- The actual supplied four boundary-slot words permute to the complete original boundary-index bank.

The same original outer code words are duplicate-free, and their actual
checked slot readings preserve distinct occurrences. Geometric boundary
completeness supplies every original slot. The resulting permutation
retains the supplied word order and all original incidence parents.
-/
theorem boundary_slots_permutation {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (readback : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
        (sideIndices prepared decomposition side) (slots side)) :
    List.Perm ((List.ofFn (fun side : Fin 4 => slots side)).flatten)
      (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index)) := by
  cases original
  let retained := PreparedBoxPartitions.decomposeSides prepared.actualDepth
  let codes := (List.ofFn (fun side : Fin 4 => (retained.sides side).map (fun code => (code, side)))).flatten
  let boundarySlot (index : Fin mesh.triangulation.boundary.length) : Slot mesh.triangulation := .boundary index
  let occurrence (entry : PreparedBoxPartitions.SideOccurrence retained.width) :=
    checked.slot (boundaryCorner prepared mesh (leafIndex prepared retained.width_eq entry.1) entry.2)
  have injective : Function.Injective occurrence := by
    intro first last same
    have corners := (checked.corner_slot _).symm.trans
      ((congrArg checked.corner same).trans (checked.corner_slot _))
    have entries := boundaryCorner_injective prepared mesh
      (a₁ := (leafIndex prepared retained.width_eq first.1, first.2))
      (a₂ := (leafIndex prepared retained.width_eq last.1, last.2)) corners
    apply Prod.ext
    · apply Fin.ext
      have values := congrArg (fun entry : Fin prepared.leaves.length × Fin 4 => entry.1.val) entries
      exact values
    · have sides := congrArg (fun entry : Fin prepared.leaves.length × Fin 4 => entry.2) entries
      exact sides
  have row (side : Fin 4) :
      (sideIndices prepared retained side).map (fun code => checked.slot (boundaryCorner prepared mesh code side)) =
        (slots side).map boundarySlot := by
    have read {codes : List (Fin prepared.leaves.length)}
        {indices : List (Fin mesh.triangulation.boundary.length)}
        (ordered : List.Forall₂ (fun code boundary =>
          checked.slot (boundaryCorner prepared mesh code side) = boundarySlot boundary) codes indices) :
        codes.map (fun code => checked.slot (boundaryCorner prepared mesh code side)) =
          indices.map boundarySlot := by
      induction ordered with
      | nil => rfl
      | cons related remaining retained => exact congrArg₂ List.cons related retained
    exact read (readback side)
  have rows :
      List.ofFn (fun side : Fin 4 => ((retained.sides side).map (fun code => (code, side))).map occurrence) =
        List.ofFn (fun side : Fin 4 => (slots side).map boundarySlot) := by
    apply OfFn.Basic.ofFn_congr
    intro side
    exact (Map.map_map occurrence (fun code => (code, side)) (retained.sides side)).trans
      ((sideIndices_map prepared retained side _).symm.trans (row side))
  have sourceMap := Flatten.map_flatten occurrence
    (List.ofFn (fun side : Fin 4 => (retained.sides side).map (fun code => (code, side))))
  have sourceRows := OfFn.Basic.map_ofFn
    (function := fun side : Fin 4 => (retained.sides side).map (fun code => (code, side)))
    (transform := List.map occurrence)
  have targetMap := Flatten.map_flatten boundarySlot (List.ofFn (fun side : Fin 4 => slots side))
  have targetRows := OfFn.Basic.map_ofFn (function := fun side : Fin 4 => slots side)
    (transform := List.map boundarySlot)
  have whole : codes.map occurrence = ((List.ofFn (fun side : Fin 4 => slots side)).flatten).map boundarySlot :=
    sourceMap.trans ((congrArg List.flatten sourceRows).trans ((congrArg List.flatten rows).trans
      ((congrArg List.flatten targetRows.symm).trans targetMap.symm)))
  have mappedUnique := Nodup.nodup_map_of_injective injective
    (PreparedBoxPartitions.decomposeSides_outer_nodup prepared.actualDepth)
  rewrite [whole] at mappedUnique
  have distinct := Pairwise.pairwise_map.mp mappedUnique
  have outerUnique : ((List.ofFn (fun side : Fin 4 => slots side)).flatten).Nodup :=
    List.Pairwise.imp (fun apart equal => apart (congrArg boundarySlot equal)) distinct
  have complete (index : Fin mesh.triangulation.boundary.length) :
      index ∈ (List.ofFn (fun side : Fin 4 => slots side)).flatten := by
    obtain ⟨side, code, member, selected⟩ := boundary_occurrences_complete prepared mesh checked proper canonical
      unique reduced retained rfl index
    have memberMapped := Map.mem_map_of_mem
      (f := fun code => checked.slot (boundaryCorner prepared mesh code side)) member
    rewrite [selected] at memberMapped
    have inTargets : boundarySlot index ∈ (slots side).map boundarySlot := row side ▸ memberMapped
    rcases Map.mem_map.mp inTargets with ⟨other, present, same⟩
    have equal : other = index := Slot.boundary.inj same
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨side, rfl⟩) (equal ▸ present)
  apply Permutation.of_nodup_mem_iff outerUnique
    (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ equal => equal))
  intro index
  exact ⟨fun _ => OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩, fun _ => complete index⟩

/-- The actual supplied side-slot word chains the same original parameter side endpoints.

Each retained checked slot reads the original embedded leaf-side corner.
Canonical original endpoints identify its same parameter-box interval;
structural ordered occurrence transport preserves the genuine side chain.
-/
theorem boundary_slots_chain {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (canonical : CanonicalVertices prepared)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (readback : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
        (sideIndices prepared decomposition side) (slots side))
    (reading : Canonical → Rational) (side : Fin 4) :
    EndpointInterval.Chain (reading (Corners.sideStart box side)) (reading (Corners.sideFinish box side))
      ((slots side).map (fun boundary =>
        (⟨reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.start),
          reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.finish)⟩ : EndpointInterval))) := by
  let parameterInterval (code : Fin prepared.leaves.length) : EndpointInterval :=
    ⟨reading (Corners.sideStart (prepared.leaves[code.val]'code.isLt) side),
      reading (Corners.sideFinish (prepared.leaves[code.val]'code.isLt) side)⟩
  let retainedInterval (boundary : Fin mesh.triangulation.boundary.length) : EndpointInterval :=
    ⟨reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.start),
      reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.finish)⟩
  have intervals {codes : List (Fin prepared.leaves.length)}
      {boundaries : List (Fin mesh.triangulation.boundary.length)}
      (ordered : List.Forall₂ (fun code boundary =>
        checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) codes boundaries) :
      codes.map parameterInterval = boundaries.map retainedInterval := by
    induction ordered with
    | nil => rfl
    | @cons code boundary codes boundaries located remaining retained =>
        have same := (congrArg checked.corner located).symm.trans
          (checked.corner_slot (boundaryCorner prepared mesh code side))
        have endpoints := boundaryCorner_vertices prepared mesh canonical code side
        have first := (congrArg (fun corner : Corner mesh.triangulation =>
          reading (mesh.coordinate corner.edge.start)) same).trans (congrArg reading endpoints.1)
        have last := (congrArg (fun corner : Corner mesh.triangulation =>
          reading (mesh.coordinate corner.edge.finish)) same).trans (congrArg reading endpoints.2)
        have entry := congrArg₂ (fun first last : Rational => (⟨first, last⟩ : EndpointInterval)) first.symm last.symm
        exact congrArg₂ List.cons entry retained
  have source := boundary_cells_chain prepared reading side
  rewrite [← sideIndices_original prepared decomposition original side] at source
  have same := intervals (readback side)
  change (sideIndices prepared decomposition side).map parameterInterval = (slots side).map retainedInterval at same
  rewrite [same] at source
  exact source

/-- The same retained four-side word is a genuine closed original parameter-boundary chain.

The four actual side chains meet at the original box corners. Their
ordered concatenation retains every supplied occurrence and its checked
original endpoint indices, independently of any link or Euler reading.
-/
theorem boundary_word_chain {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (canonical : CanonicalVertices prepared)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (readback : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
        (sideIndices prepared decomposition side) (slots side))
    (word : List (Fin mesh.triangulation.boundary.length))
    (wordOriginal : word = (List.ofFn (fun side : Fin 4 => slots side)).flatten)
    (reading : Canonical → Rational) :
    EndpointInterval.Chain (reading (Corners.lowerLeft box)) (reading (Corners.lowerLeft box))
      (word.map (fun boundary =>
        (⟨reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.start),
          reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.finish)⟩ : EndpointInterval))) := by
  have first := boundary_slots_chain prepared mesh checked canonical decomposition original slots readback reading 0
  have second := boundary_slots_chain prepared mesh checked canonical decomposition original slots readback reading 1
  have third := boundary_slots_chain prepared mesh checked canonical decomposition original slots readback reading 2
  have fourth := boundary_slots_chain prepared mesh checked canonical decomposition original slots readback reading 3
  have joined := EndpointInterval.Chain.append first
    (EndpointInterval.Chain.append second (EndpointInterval.Chain.append third fourth))
  rewrite [wordOriginal, OfFn.Basic.flatten_four, Map.map_append, Map.map_append, Map.map_append,
    Append.append_assoc, Append.append_assoc]
  exact joined

/-- A genuine proper original box gives a nonempty retained four-side boundary word. -/
theorem boundary_word_nonempty {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (readback : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
        (sideIndices prepared decomposition side) (slots side))
    (word : List (Fin mesh.triangulation.boundary.length))
    (wordOriginal : word = (List.ofFn (fun side : Fin 4 => slots side)).flatten) : 0 < word.length := by
  have first := boundary_slots_chain prepared mesh checked canonical decomposition original slots readback
    Canonical.re 0
  have positive := EndpointInterval.Chain.nonempty first proper.1.ne
  rewrite [Map.length_map] at positive
  have size : word.length = (slots 0).length + (slots 1).length + (slots 2).length + (slots 3).length := by
    rewrite [wordOriginal, OfFn.Basic.flatten_four, Append.length_append, Append.length_append,
      Append.length_append]
    rfl
  rewrite [size]
  omega0

/-- The actual retained ordered boundary cycle has genuine original finish/start vertex meetings.

The original side-slot chains derive the closed boundary word. Its supplied
position bijection reads that exact word, and the retained cycle is the
actual conjugate of the original cyclic index step. Consecutive and
last-to-first chain endpoints therefore meet in both coordinates; the
same duplicate-free vertex bank identifies their original bounded labels.
-/
theorem boundary_cycle_meeting {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (readback : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
        (sideIndices prepared decomposition side) (slots side))
    (word : List (Fin mesh.triangulation.boundary.length))
    (wordOriginal : word = (List.ofFn (fun side : Fin 4 => slots side)).flatten)
    (positive : 0 < word.length) (order : Bijection word.length mesh.triangulation.boundary.length)
    (orderValue : ∀ position, order.forward position = word.get position)
    (cycle : Bijection mesh.triangulation.boundary.length mesh.triangulation.boundary.length)
    (cycleOriginal : cycle = order.comp ((Predecessor.cyclicBijection positive).comp order.reverse))
    (index : Fin mesh.triangulation.boundary.length) :
    (mesh.triangulation.boundary[(cycle.forward index).val]'(cycle.forward index).isLt).start =
      (mesh.triangulation.boundary[index.val]'index.isLt).finish := by
  let position := order.backward index
  let next := Predecessor.cyclicSuccessor positive position
  have currentValue : index = word.get position := (order.forward_backward index).symm.trans (orderValue position)
  have constructed : cycle.forward index =
      order.forward ((Predecessor.cyclicBijection positive).forward position) := by
    cases cycleOriginal
    rfl
  have nextValue : cycle.forward index = word.get next := constructed.trans
    ((congrArg order.forward (Predecessor.cyclicBijection_forward positive position)).trans (orderValue next))
  have coordinates (reading : Canonical → Rational) :
      reading (mesh.coordinate (checked.corner (.boundary (cycle.forward index))).edge.start) =
        reading (mesh.coordinate (checked.corner (.boundary index)).edge.finish) := by
    let interval (boundary : Fin mesh.triangulation.boundary.length) : EndpointInterval :=
      ⟨reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.start),
        reading (mesh.coordinate (checked.corner (.boundary boundary)).edge.finish)⟩
    have chain := boundary_word_chain prepared mesh checked canonical decomposition original slots readback
      word wordOriginal reading
    have currentRead := congrArg (fun boundary => (interval boundary).finish) currentValue
    have nextRead := congrArg (fun boundary => (interval boundary).start) nextValue
    have meeting : (interval (word.get next)).start = (interval (word.get position)).finish := by
      by_cases following : position.val + 1 < word.length
      · have mappedBound : position.val + 1 < (word.map interval).length := by
          rewrite [Map.length_map]
          exact following
        have adjacent := EndpointInterval.Chain.adjacent chain position.val mappedBound
        have current := Map.getElem_map interval word position.val position.isLt
          (Nat.lt_trans (Nat.lt_succ_self position.val) mappedBound)
        have later := Map.getElem_map interval word (position.val + 1) following mappedBound
        rewrite [current, later] at adjacent
        have actual : next = ⟨position.val + 1, following⟩ := by
          dsimp only [next, Predecessor.cyclicSuccessor]
          rewrite [dite_eq_left following]
          rfl
        rewrite [actual]
        exact adjacent.symm
      · have mappedBound : position.val < (word.map interval).length := by
          rewrite [Map.length_map]
          exact position.isLt
        have mappedPositive : 0 < (word.map interval).length := by
          rewrite [Map.length_map]
          exact positive
        have terminal : position.val + 1 = word.length := by
          have bounded := position.isLt
          omega0
        have first := EndpointInterval.Chain.first_start chain mappedPositive
        have last := EndpointInterval.Chain.last_finish chain position.val mappedBound
          (terminal.trans (Map.length_map interval word).symm)
        have current := Map.getElem_map interval word position.val position.isLt mappedBound
        have initial := Map.getElem_map interval word 0 positive mappedPositive
        rewrite [current] at last
        rewrite [initial] at first
        have actual : next = ⟨0, positive⟩ := by
          dsimp only [next, Predecessor.cyclicSuccessor]
          rewrite [dite_eq_right following]
          rfl
        rewrite [actual]
        exact first.trans last.symm
    exact nextRead.trans (meeting.trans currentRead.symm)
  have point := Canonical.ext (coordinates Canonical.re) (coordinates Canonical.im)
  have first := congrArg OrientedEdge.start (checked.corner_edge (.boundary (cycle.forward index)))
  have last := congrArg OrientedEdge.finish (checked.corner_edge (.boundary index))
  have actual := (congrArg mesh.coordinate first).symm.trans (point.trans (congrArg mesh.coordinate last))
  exact Fin.ext (Nodup.getElem_index_injective unique
    (mesh.triangulation.boundary[(cycle.forward index).val]'(cycle.forward index).isLt).start.isLt
    (mesh.triangulation.boundary[index.val]'index.isLt).finish.isLt actual)

/-- Distinct actual checked boundary occurrences start at distinct vertices of the same retained grid.

The original complete boundary inventory identifies each occurrence
with a genuine parent-side member. Half-open side geometry and uniform
leaf dimensions recover the same corner from an equal actual vertex;
the original checked slot inverse then recovers its boundary index.
-/
theorem boundary_vertex_injective {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth) :
    Function.Injective (fun boundary : Fin mesh.triangulation.boundary.length =>
      (checked.corner (.boundary boundary)).vertex) := by
  intro first second vertex
  obtain ⟨firstSide, firstCode, firstMember, firstSlot⟩ := boundary_occurrences_complete prepared mesh checked
    proper canonical unique reduced decomposition original first
  obtain ⟨secondSide, secondCode, secondMember, secondSlot⟩ := boundary_occurrences_complete prepared mesh checked
    proper canonical unique reduced decomposition original second
  have firstCorner := (congrArg checked.corner firstSlot).symm.trans
    (checked.corner_slot (boundaryCorner prepared mesh firstCode firstSide))
  have secondCorner := (congrArg checked.corner secondSlot).symm.trans
    (checked.corner_slot (boundaryCorner prepared mesh secondCode secondSide))
  have actual := (congrArg Corner.vertex firstCorner).symm.trans
    (vertex.trans (congrArg Corner.vertex secondCorner))
  have same := boundaryCorner_eq_of_vertex_eq prepared mesh proper canonical firstSide secondSide firstCode secondCode
    (by rewrite [← sideIndices_original prepared decomposition original firstSide]; exact firstMember)
    (by rewrite [← sideIndices_original prepared decomposition original secondSide]; exact secondMember) actual
  exact Slot.boundary.inj (firstSlot.symm.trans ((congrArg checked.slot same).trans secondSlot))

/-- One actual grid vertex has at most one original corner whose outgoing link successor is absent.

The original incidence explains absence by a true boundary slot. The
independently derived boundary-start uniqueness identifies both retained
slots and corners; no connected-link or Euler premise is assumed.
-/
theorem successor_none_injective {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (first second : Corner mesh.triangulation) (vertex : first.vertex = second.vertex)
    (firstAbsent : checked.successor first = none) (secondAbsent : checked.successor second = none) :
    first = second := by
  obtain ⟨firstIndex, firstSlot⟩ := checked.slot_boundary_of_successor_none first firstAbsent
  obtain ⟨secondIndex, secondSlot⟩ := checked.slot_boundary_of_successor_none second secondAbsent
  have firstCorner := (congrArg checked.corner firstSlot).symm.trans (checked.corner_slot first)
  have secondCorner := (congrArg checked.corner secondSlot).symm.trans (checked.corner_slot second)
  have indices := boundary_vertex_injective prepared mesh checked proper canonical unique reduced decomposition original
    ((congrArg Corner.vertex firstCorner).trans (vertex.trans (congrArg Corner.vertex secondCorner).symm))
  exact firstCorner.symm.trans
    ((congrArg (fun index => checked.corner (Slot.boundary index)) indices).trans secondCorner)

/-- The same finite retained corner-code word either has only internal successors or contains an actual missing step. -/
private theorem successor_partition {gluing : Gluing mesh.triangulation} (checked : Incidence gluing) :
    ∀ codes : List (Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)),
      (∀ code ∈ codes, checked.successor (Corner.ofCode mesh.triangulation code) ≠ none) ∨
        ∃ code ∈ codes, checked.successor (Corner.ofCode mesh.triangulation code) = none
  | [] => .inl (fun _ impossible => by nomatch impossible)
  | first :: remaining => by
      cases observed : checked.successor (Corner.ofCode mesh.triangulation first) with
      | none => exact .inr ⟨first, .head remaining, observed⟩
      | some next =>
          rcases successor_partition checked remaining with internal | ⟨code, member, missing⟩
          · refine .inl ?_
            intro code member absent
            rcases Membership.mem_cons.mp member with same | member
            · cases same
              rewrite [observed] at absent
              cases absent
            · exact internal code member absent
          · exact .inr ⟨code, .tail first member, missing⟩

/-- Each actual original grid-rotation orbit exhausts its genuine incident-corner vertex.

The original boundary inventory gives at most one missing successor at
that vertex. An orbit with no missing step contains all six directions.
If the retained orbit has the missing step, any disjoint orbit would have
only internal steps and hence would meet it, contradicting the actual
original orbit membership laws. Connected vertex links are a derived
conclusion of the true grid geometry and incidence.
-/
theorem rotation_orbit_covered {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (boundary : Bijection mesh.triangulation.boundary.length mesh.triangulation.boundary.length)
    (meeting : ∀ index : Fin mesh.triangulation.boundary.length,
      (mesh.triangulation.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (mesh.triangulation.boundary[index.val]'index.isLt).finish)
    {start : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)}
    (orbit : Bijection.Orbit (checked.rotation boundary) start)
    (corner : Corner mesh.triangulation) (vertex : corner.vertex = (Corner.ofCode mesh.triangulation start).vertex) :
    corner.code ∈ orbit.nodes := by
  let : Decidable (corner.code ∈ orbit.nodes) := Membership.decideEq _ _
  by_cases retained : corner.code ∈ orbit.nodes
  · exact retained
  · rcases successor_partition prepared mesh checked orbit.nodes with internal | ⟨missing, member, absent⟩
    · exact internal_rotation_orbit_covered prepared mesh checked proper canonical boundary meeting
        orbit internal corner vertex
    · let other := Bijection.Orbit.ofPermutation (checked.rotation boundary) corner.code
      have originalVertex : (Corner.ofCode mesh.triangulation corner.code).vertex = corner.vertex :=
        congrArg Corner.vertex (Corner.ofCode_code corner)
      have allInternal (entry : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3))
          (shared : entry ∈ other.nodes) : checked.successor (Corner.ofCode mesh.triangulation entry) ≠ none := by
        intro absentEntry
        have firstVertex := checked.rotation_orbit_vertex boundary meeting orbit missing member
        have lastVertex := checked.rotation_orbit_vertex boundary meeting other entry shared
        have sameVertex := firstVertex.trans (vertex.symm.trans (originalVertex.symm.trans lastVertex.symm))
        have same := successor_none_injective prepared mesh checked proper canonical unique reduced
          decomposition original (Corner.ofCode mesh.triangulation missing) (Corner.ofCode mesh.triangulation entry)
          sameVertex absent absentEntry
        have codes := congrArg Corner.code same
        rewrite [Corner.code_ofCode, Corner.code_ofCode] at codes
        have common : missing ∈ other.nodes := by
          rewrite [codes]
          exact shared
        exact retained (orbit.mem_of_common other missing member common)
      have firstVertex := checked.rotation_orbit_vertex boundary meeting orbit missing member
      have otherVertex := firstVertex.trans (vertex.symm.trans originalVertex.symm)
      have common := internal_rotation_orbit_covered prepared mesh checked proper canonical boundary meeting
        other allInternal (Corner.ofCode mesh.triangulation missing) otherVertex
      rewrite [Corner.code_ofCode] at common
      exact False.elim (retained (orbit.mem_of_common other missing member common))

/-- Distinct actual retained grid-rotation components have distinct original start vertices. -/
private theorem component_vertices_unique {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (verticesUnique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (boundary : Bijection mesh.triangulation.boundary.length mesh.triangulation.boundary.length)
    (meeting : ∀ index : Fin mesh.triangulation.boundary.length,
      (mesh.triangulation.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (mesh.triangulation.boundary[index.val]'index.isLt).finish) :
    ∀ components : List (Bijection.Component (checked.rotation boundary)),
      (components.flatMap Bijection.Component.nodes).Nodup →
        (components.map fun component => (Corner.ofCode mesh.triangulation component.start).vertex).Nodup
  | [], _ => .nil
  | first :: remaining, unique => by
      change (first.orbit.nodes ++ remaining.flatMap Bijection.Component.nodes).Nodup at unique
      have parts := Permutation.nodup_append_parts unique
      refine List.pairwise_cons.mpr ⟨?_, component_vertices_unique checked proper canonical verticesUnique
        reduced decomposition original boundary meeting remaining parts.2.1⟩
      intro vertex member equal
      obtain ⟨other, retained, actual⟩ := Map.mem_map.mp member
      have covered := rotation_orbit_covered prepared mesh checked proper canonical verticesUnique reduced
        decomposition original boundary meeting first.orbit (Corner.ofCode mesh.triangulation other.start)
        (actual.trans equal.symm)
      rewrite [Corner.code_ofCode] at covered
      have otherMember : other.start ∈ remaining.flatMap Bijection.Component.nodes :=
        Flatten.mem_flatMap.mpr ⟨other, retained, other.orbit.start_mem⟩
      exact parts.2.2 other.start covered other.start otherMember rfl

/-- The actual retained corner components enumerate every original active grid vertex exactly once.

Genuine incident-corner membership comes from the same raw and deduplicated
mesh banks. Original component coverage puts that corner in an actual
retained orbit; rotation preserves its original vertex. Exhaustive local
orbit coverage and the original disjoint node bank exclude two components
at one vertex, deriving the complete permutation without a vertex-count
or Euler premise.
-/
theorem component_vertices_permutation (realization : Triangulated prepared) (proper : box.Proper)
    (canonical : CanonicalVertices prepared)
    (reduced : realization.mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (boundary : Bijection realization.mesh.triangulation.boundary.length
      realization.mesh.triangulation.boundary.length)
    (meeting : ∀ index : Fin realization.mesh.triangulation.boundary.length,
      (realization.mesh.triangulation.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (realization.mesh.triangulation.boundary[index.val]'index.isLt).finish)
    (components : Bijection.Decomposition (realization.incidence.rotation boundary)
      (List.ofFn fun index : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3) => index)) :
    List.Perm (components.components.map fun component =>
      (Corner.ofCode realization.mesh.triangulation component.start).vertex)
        (List.ofFn fun vertex : Fin realization.mesh.vertices.length => vertex) := by
  let actualMesh := realization.mesh
  let checked := realization.incidence
  have unique := component_vertices_unique prepared actualMesh checked proper canonical
    realization.vertices_nodup reduced decomposition original boundary meeting
    components.components components.unique
  apply Permutation.of_nodup_mem_iff unique (OfFn.Nodup.nodup_ofFn_of_injective (fun _ _ same => same))
  intro vertex
  constructor
  · intro _
    exact OfFn.Basic.mem_ofFn.mpr ⟨vertex, rfl⟩
  · intro _
    obtain ⟨corner, incident⟩ := vertex_incident prepared realization vertex
    have retained := (components.covered corner.code).mpr (OfFn.Basic.mem_ofFn.mpr ⟨corner.code, rfl⟩)
    obtain ⟨component, member, visited⟩ := Flatten.mem_flatMap.mp retained
    have actual := checked.rotation_orbit_vertex boundary meeting component.orbit corner.code visited
    rewrite [Corner.ofCode_code] at actual
    exact Map.mem_map.mpr ⟨component, member, actual.symm.trans incident⟩

/-- Genuine original grid geometry constructs a checked vertex link from its same retained corner orbit.

The original component start identifies the actual active vertex. True
rotation preserves that label and exhausts all its incident corners;
proper uniform cells and the retained boundary incidence derive uniqueness
of a missing step. The original finite check therefore yields a genuine
cycle or boundary path without a link, turn or Euler premise.
-/
theorem vertexLink_of_orbit (realization : Triangulated prepared) (proper : box.Proper)
    (canonical : CanonicalVertices prepared)
    (reduced : realization.mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (boundary : Bijection realization.mesh.triangulation.boundary.length
      realization.mesh.triangulation.boundary.length)
    (meeting : ∀ index : Fin realization.mesh.triangulation.boundary.length,
      (realization.mesh.triangulation.boundary[(boundary.forward index).val]'(boundary.forward index).isLt).start =
        (realization.mesh.triangulation.boundary[index.val]'index.isLt).finish)
    {start : Fin ((PreparedBoxTriangulation.boxTriangles prepared.leaves).length * 3)}
    (orbit : Bijection.Orbit (realization.incidence.rotation boundary) start)
    (steps : realization.incidence.OrbitSteps boundary orbit)
    (vertex : Fin realization.mesh.vertices.length)
    (startVertex : (Corner.ofCode realization.mesh.triangulation start).vertex = vertex) :
    VertexLink realization.incidence vertex
      (LinkOrder.ofOrbit realization.incidence boundary orbit steps) := by
  let actualMesh := realization.mesh
  let checked := realization.incidence
  apply VertexLink.ofOrbit checked boundary orbit steps vertex
  · intro code member
    exact (checked.rotation_orbit_vertex boundary meeting orbit code member).trans startVertex
  · intro corner incident
    exact rotation_orbit_covered prepared actualMesh checked proper canonical
      realization.vertices_nodup reduced decomposition original boundary meeting orbit corner
      (incident.trans startVertex.symm)
  · intro first firstMember last lastMember firstAbsent lastAbsent
    have firstVertex := checked.rotation_orbit_vertex boundary meeting orbit first firstMember
    have lastVertex := checked.rotation_orbit_vertex boundary meeting orbit last lastMember
    have same := successor_none_injective prepared actualMesh checked proper canonical
      realization.vertices_nodup reduced decomposition original
      (Corner.ofCode actualMesh.triangulation first) (Corner.ofCode actualMesh.triangulation last)
      (firstVertex.trans lastVertex.symm) firstAbsent lastAbsent
    have codes := congrArg Corner.code same
    rewrite [Corner.code_ofCode, Corner.code_ofCode] at codes
    exact codes

/-- Read the actual original boundary-slot index of a geometrically selected retained parent-side occurrence.

The supplied original leaf index is already present in the actual side
bank. Its positive-area obstruction derives the boundary case of the
same checked incidence lookup; the returned subtype retains that exact
lookup and its original bounded boundary index.
-/
def boundarySlot {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared) (side : Fin 4)
    (index : Fin prepared.leaves.length) (member : index ∈ boundaryIndices prepared side) :
    {boundary : Fin mesh.triangulation.boundary.length //
      checked.slot (boundaryCorner prepared mesh index side) = .boundary boundary} :=
  checked.boundaryOfNoOpposite (boundaryCorner prepared mesh index side)
    (boundaryCorner_no_opposite prepared mesh proper canonical side index member)

/-- Adopt the four supplied original side-code words as actual checked boundary-slot words.

Each retained code is read once from its original ordered side bank. The
same incidence lookup derives its bounded boundary index from genuine
positive-area geometry; no occurrence data are extracted from a permutation.
-/
@[inline] def boundarySlots {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (original : ∀ side, codes side = boundaryIndices prepared side) :
    VectorData (List (Fin mesh.triangulation.boundary.length)) 4 :=
  vectorOfFn fun side => (codes side).attach.map fun entry =>
    (boundarySlot prepared mesh checked proper canonical side entry.val
      ((original side) ▸ entry.property)).val

/-- The actual adopted slot words retain every same code's exact original incidence reading. -/
theorem boundarySlots_retained {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
    (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (original : ∀ side, codes side = boundaryIndices prepared side) (side : Fin 4) :
    List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
      (codes side) (boundarySlots prepared mesh checked proper canonical codes original side) := by
  let selected := fun entry : {index // index ∈ codes side} =>
    boundarySlot prepared mesh checked proper canonical side entry.val ((original side) ▸ entry.property)
  let entries := (codes side).attach
  have ordered : List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
      (entries.map Subtype.val) (entries.map fun entry => (selected entry).val) := by
    induction entries with
    | nil => exact .nil
    | cons entry remaining retained => exact .cons (selected entry).property retained
  have readback : boundarySlots prepared mesh checked proper canonical codes original side =
      (codes side).attach.map (fun entry => (selected entry).val) := vectorOfFn_apply _ side
  change List.Forall₂ _ ((codes side).attach.map Subtype.val)
    ((codes side).attach.map fun entry => (selected entry).val) at ordered
  rewrite [Purelib.Data.List.attach_map_subtype_val (codes side), ← readback] at ordered
  exact ordered

/-- Each actual stored global occurrence is the original image of its true mesh endpoint segment. -/
theorem cornerPath_value_mesh (canonical : CanonicalVertices prepared) (corner : Corner mesh.triangulation)
    (time : Rational) : value (cornerPath prepared mesh corner) (1 : Rational) time =
      ⟨(image horizontal vertical
          (Affine.line (mesh.coordinate corner.edge.start)
            (mesh.coordinate corner.edge.finish - mesh.coordinate corner.edge.start) time)).x,
        (image horizontal vertical
          (Affine.line (mesh.coordinate corner.edge.start)
            (mesh.coordinate corner.edge.finish - mesh.coordinate corner.edge.start) time)).y⟩ := by
  have first := corner_vertex prepared mesh canonical corner
  have last := corner_vertex prepared mesh canonical corner.next
  rewrite [cornerLeaf_next, leafCorner_next] at last
  have edge := Quadrilateral.surface.incidence.slot_edge (leafCorner prepared mesh corner)
  have actual : parameter (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices
      (Quadrilateral.surface.incidence.slot (leafCorner prepared mesh corner)) time =
      Affine.line (mesh.coordinate corner.edge.start)
            (mesh.coordinate corner.edge.finish - mesh.coordinate corner.edge.start) time := by
    dsimp only [parameter]
    rewrite [edge]
    change Affine.line
      ((getLeaf prepared (cornerLeaf prepared mesh corner)).vertices (leafCorner prepared mesh corner).vertex)
      ((getLeaf prepared (cornerLeaf prepared mesh corner)).vertices (leafCorner prepared mesh corner).next.vertex -
        (getLeaf prepared (cornerLeaf prepared mesh corner)).vertices (leafCorner prepared mesh corner).vertex) time =
      Affine.line (mesh.coordinate corner.vertex)
        (mesh.coordinate corner.next.vertex - mesh.coordinate corner.vertex) time
    rewrite [← first, ← last]
    rfl
  exact (cornerPath_value prepared mesh corner time).trans
    (congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) actual)

/-- Materialize global slot paths from the cached inverse occurrence table and original retained leaf paths.

Every slot keeps its original occurrence, including repeated edges. The
entry reader invokes no polynomial, leaf, scan, coordinate-mesh or matching
factory; it returns the path selected from the same supplied preparation.
-/
def pathsOfMesh (gluing : Gluing mesh.triangulation) : Paths mesh.triangulation :=
  vectorOfFn fun index =>
    cornerPath prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))

/-- Reading an adopted global path returns the original retained path of its exact inverse-matched occurrence. -/
theorem pathsOfMesh_original (gluing : Gluing mesh.triangulation) (index : Fin (slotCount mesh.triangulation)) :
    pathsOfMesh prepared mesh gluing index =
      cornerPath prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index)) :=
  vectorOfFn_apply _ index

/-- Exact path-bank provenance concerns each same bounded original slot and retained inverse-matched corner. -/
abbrev PathReadback (gluing : Gluing mesh.triangulation) (originalPaths : Paths mesh.triangulation) : Prop :=
  ∀ index : Fin (slotCount mesh.triangulation), originalPaths index =
    cornerPath prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))

/-- Adopt actual retained independent leaf comparisons under a supplied exact original global path bank.

Each dependent entry reads its old comparison once. The equality transport
changes only its nominal displayed path index; every original interval,
resolution, cover and normalized sample remains that supplied cache.
-/
def comparisonsOfPaths (gluing : Gluing mesh.triangulation) (originalPaths : Paths mesh.triangulation)
    (readback : PathReadback prepared mesh gluing originalPaths) : Comparisons originalPaths (1 : Rational) :=
  DependentVector.ofFn fun index =>
    (cornerComparison prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))).cast
      (readback index).symm

/-- The global comparison adopter retains the complete original comparison cache at every actual occurrence. -/
theorem comparisonsOfPaths_original (gluing : Gluing mesh.triangulation) (originalPaths : Paths mesh.triangulation)
    (readback : PathReadback prepared mesh gluing originalPaths) (index : Fin (slotCount mesh.triangulation)) :
    HEq ((comparisonsOfPaths prepared mesh gluing originalPaths readback).get index)
      (cornerComparison prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))) := by
  dsimp only [comparisonsOfPaths]
  rewrite [DependentVector.ofFn_get]
  exact Comparison.cast_original _ (readback index).symm

/-- Complete global comparison provenance retains each same original inverse-matched leaf scan cache. -/
abbrev ComparisonReadback (gluing : Gluing mesh.triangulation) {originalPaths : Paths mesh.triangulation}
    (originalComparisons : Comparisons originalPaths (1 : Rational)) : Prop :=
  ∀ index : Fin (slotCount mesh.triangulation), HEq (originalComparisons.get index)
    (cornerComparison prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index)))

set_option genInjectivity false in
/-- A filled original grid retains its actual mesh, global path bank and independently adopted scan bank.

This nominal structure keeps the original triangulation and every
bounded path/comparison index. Its readbacks identify the same retained
leaf caches, and the true reduced boundary comes from the original edge
cancellation; no turn, count or global balance is part of this view.
-/
structure Filled where
  /-- The retained triangulated coordinate mesh and checked incidence realization. -/
  realization : Triangulated prepared
  /-- The global polynomial path bank on the triangulated mesh. -/
  originalPaths : Paths realization.mesh.triangulation
  /-- The independently adopted global comparison bank on the path bank. -/
  originalComparisons : Comparisons originalPaths (1 : Rational)
  /-- Every global path reads back its original inverse-matched leaf path. -/
  pathReadback : PathReadback prepared realization.mesh realization.gluing originalPaths
  /-- Every global comparison reads back its original inverse-matched leaf comparison. -/
  comparisonReadback : ComparisonReadback prepared realization.mesh realization.gluing originalComparisons
  /-- The reduced triangulation boundary contains no opposite edge pairs. -/
  noReversePair : realization.mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse)

/-- Construct the actual coordinate filling by adopting the supplied original grid's paths and independent scans.

The original mesh and its inverse incidence tables are materialized once.
Both global banks then read the same retained leaf paths/comparisons with
proof-only index transport. Genuine proper-cell edge cancellation derives
the stored reduced boundary without a proposed winding or Euler reading.
-/
def fill (proper : box.Proper) : Filled prepared :=
  let realization := triangulate prepared proper
  let originalPaths := pathsOfMesh prepared realization.mesh realization.gluing
  have pathsOriginal := pathsOfMesh_original prepared realization.mesh realization.gluing
  let originalComparisons := comparisonsOfPaths prepared realization.mesh realization.gluing
    originalPaths pathsOriginal
  ⟨realization, originalPaths, originalComparisons, pathsOriginal,
    comparisonsOfPaths_original prepared realization.mesh realization.gluing originalPaths pathsOriginal,
    triangulate_noReversePair prepared proper⟩

section Readings

variable (gluing : Gluing mesh.triangulation) (originalPaths : Paths mesh.triangulation)
  (readback : PathReadback prepared mesh gluing originalPaths)
  (originalComparisons : Comparisons originalPaths (1 : Rational))
  (retained : ComparisonReadback prepared mesh gluing originalComparisons)

include readback retained

/-- The two exact owner readbacks identify the supplied original comparison with its proof-only index transport. -/
private theorem comparison_at_eq (index : Fin (slotCount mesh.triangulation)) :
    originalComparisons.get index =
      (cornerComparison prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))).cast
        (readback index).symm := by
  apply eq_of_heq
  exact (retained index).trans (Comparison.cast_original _ (readback index).symm).symm

/-- Actual retained global comparisons preserve their original covered interval, full lifted turn and signed cut count.

Both the supplied path-bank identity and complete comparison-cache identity
are retained. These are exact owner readbacks; the three scalar/geometric
readings follow from the original cast laws rather than supplied equations.
-/
theorem comparison_readbacks (index : Fin (slotCount mesh.triangulation)) :
    (originalComparisons.get index).interval =
        (cornerComparison prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))).interval ∧
      (originalComparisons.get index).traversal.turn =
        (cornerComparison prepared mesh (Corner.ofCode mesh.triangulation (gluing.corners index))).traversal.turn ∧
      (originalComparisons.get index).traversal.crossings =
        (cornerComparison prepared mesh
          (Corner.ofCode mesh.triangulation (gluing.corners index))).traversal.crossings := by
  have same := comparison_at_eq prepared mesh gluing originalPaths readback originalComparisons retained index
  have interval := congrArg (fun item : Comparison (originalPaths index) (1 : Rational) => item.interval) same
  have turn := congrArg (fun item : Comparison (originalPaths index) (1 : Rational) => item.traversal.turn) same
  have counts := congrArg (fun item : Comparison (originalPaths index) (1 : Rational) => item.traversal.crossings) same
  exact ⟨interval.trans (Comparison.cast_interval _ _), turn.trans (Comparison.cast_turn _ _),
    counts.trans (Comparison.cast_crossings _ _)⟩

end Readings

section Geometry

variable (gluing : Gluing mesh.triangulation) (checked : Incidence gluing)
  (originalPaths : Paths mesh.triangulation) (readback : PathReadback prepared mesh gluing originalPaths)

include readback

/-- Every adopted original global path retains the actual unit parameter endpoints of its stored leaf occurrence. -/
theorem paths_unit_of_readback : UnitParameters originalPaths := by
  intro slot
  change (originalPaths slot.code).start = 0 ∧ (originalPaths slot.code).stop = 1
  rewrite [readback slot.code]
  exact cornerPath_unit prepared mesh _

include checked

/-- An actual global slot reads the original polynomial image of its true oriented mesh endpoint segment. -/
theorem path_value_mesh (canonical : CanonicalVertices prepared) (slot : Slot mesh.triangulation)
    (time : Rational) : value (path originalPaths slot) (1 : Rational) time =
      ⟨(image horizontal vertical
          (Affine.line (mesh.coordinate slot.edge.start)
            (mesh.coordinate slot.edge.finish - mesh.coordinate slot.edge.start) time)).x,
        (image horizontal vertical
          (Affine.line (mesh.coordinate slot.edge.start)
            (mesh.coordinate slot.edge.finish - mesh.coordinate slot.edge.start) time)).y⟩ := by
  have original : path originalPaths slot = cornerPath prepared mesh (checked.corner slot) := readback slot.code
  have physical := cornerPath_value_mesh prepared mesh canonical (checked.corner slot) time
  rewrite [checked.corner_edge slot] at physical
  exact (congrArg (fun edge : PolynomialEdge => value edge (1 : Rational) time) original).trans physical

/-- Genuine original slot endpoints read the same physical image vertex bank of the supplied coordinate mesh. -/
theorem paths_endpoints_mesh (canonical : CanonicalVertices prepared) :
    Endpoints originalPaths (fun vertex =>
      (⟨(image horizontal vertical (mesh.coordinate vertex)).x,
        (image horizontal vertical (mesh.coordinate vertex)).y⟩ : Pair Rational 1)) := by
  intro slot
  have unit := paths_unit_of_readback prepared mesh gluing originalPaths readback slot
  constructor
  · rewrite [unit.1, path_value_mesh prepared mesh gluing checked originalPaths readback canonical slot 0]
    exact congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
      (Affine.line_zero (mesh.coordinate slot.edge.start) _)
  · rewrite [unit.2, path_value_mesh prepared mesh gluing checked originalPaths readback canonical slot 1]
    exact congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
      (Affine.line_one (mesh.coordinate slot.edge.start) (mesh.coordinate slot.edge.finish))

/-- Actual paired global slot occurrences have the same whole physical image under genuine reversed traversal.

Both original retained polynomial tables remain independent. Their true
mesh edge endpoints are the original forward and reverse incidence slots,
so the owned affine reversal law identifies their complete physical images
without a table-equality, scan-count or winding premise.
-/
theorem paths_opposite_values (canonical : CanonicalVertices prepared) :
    OppositeValues originalPaths (1 : Rational) := by
  intro index time
  have forward := path_value_mesh prepared mesh gluing checked originalPaths readback canonical
    (.interior index false) (1 - time)
  have backward := path_value_mesh prepared mesh gluing checked originalPaths readback canonical
    (.interior index true) time
  have reversed := congrArg (fun point : Canonical =>
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1))
    (Affine.line_reverse
      (mesh.coordinate ((Slot.interior index false : Slot mesh.triangulation).edge.start))
      (mesh.coordinate ((Slot.interior index false : Slot mesh.triangulation).edge.finish)) time)
  exact backward.trans (reversed.trans forward.symm)

end Geometry

section BoundaryReadings

variable {gluing : Gluing mesh.triangulation} (checked : Incidence gluing)
  (originalPaths : Paths mesh.triangulation) (readback : PathReadback prepared mesh gluing originalPaths)

include readback

/-- An actual selected original boundary slot reads the same retained original leaf-side polynomial. -/
theorem boundarySlot_path (side : Fin 4) (index : Fin prepared.leaves.length)
    (boundary : Fin mesh.triangulation.boundary.length)
    (selected : checked.slot (boundaryCorner prepared mesh index side) = .boundary boundary) :
    path originalPaths (.boundary boundary) = boundaryPath prepared side index := by
  let slot : Slot mesh.triangulation := .boundary boundary
  have corner := (congrArg checked.corner selected.symm).trans
    (checked.corner_slot (boundaryCorner prepared mesh index side))
  have original : path originalPaths slot = cornerPath prepared mesh (checked.corner slot) := readback slot.code
  exact original.trans ((congrArg (cornerPath prepared mesh) corner).trans
    (boundaryCorner_path prepared mesh index side))

omit readback

/-- An actual selected original boundary slot returns its same complete independently retained leaf-side scan cache. -/
theorem boundarySlot_comparison (originalComparisons : Comparisons originalPaths (1 : Rational))
    (retained : ComparisonReadback prepared mesh gluing originalComparisons)
    (side : Fin 4) (index : Fin prepared.leaves.length) (boundary : Fin mesh.triangulation.boundary.length)
    (selected : checked.slot (boundaryCorner prepared mesh index side) = .boundary boundary) :
    HEq (comparison originalComparisons (.boundary boundary)) (boundaryComparison prepared side index) := by
  let slot : Slot mesh.triangulation := .boundary boundary
  have corner := (congrArg checked.corner selected.symm).trans
    (checked.corner_slot (boundaryCorner prepared mesh index side))
  have original : HEq (comparison originalComparisons slot)
      (cornerComparison prepared mesh (checked.corner slot)) := retained slot.code
  have changed (first last : Corner mesh.triangulation) (same : first = last) :
      HEq (cornerComparison prepared mesh first) (cornerComparison prepared mesh last) := by
    cases same
    exact HEq.rfl
  exact original.trans ((changed _ _ corner).trans (boundaryCorner_comparison prepared mesh index side))

include readback in
/-- An actual ordered side-slot reading preserves the full sum of its same independently retained leaf scans.

The original occurrence adopter supplies each complete comparison cache.
Structural recursion follows the two supplied words and their actual slot
readings, retaining original cut phases and integer winding in every term.
-/
theorem boundary_slots_turns (originalComparisons : Comparisons originalPaths (1 : Rational))
    (retained : ComparisonReadback prepared mesh gluing originalComparisons)
    (side : Fin 4) (codes : List (Fin prepared.leaves.length))
    (slots : List (Fin mesh.triangulation.boundary.length))
    (selected : List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) codes slots) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun boundary => (comparison originalComparisons (.boundary boundary)).traversal.turn) slots =
        Lifted.sum (by decide : (0 : Rational) < 1)
          (fun code => (boundaryComparison prepared side code).traversal.turn) codes := by
  induction selected with
  | nil => rfl
  | cons actual remaining same =>
      exact congrArg₂ Lifted.compose
        (Comparison.turn_eq_of_heq (boundarySlot_path prepared mesh checked originalPaths readback side _ _ actual)
          _ _ (boundarySlot_comparison prepared mesh checked originalPaths
            originalComparisons retained side _ _ actual)) same

end BoundaryReadings

/-- Read the actual coordinate axis selected by the retained center of one original lower or upper mesh face. -/
def faceAxis (face : Fin (PreparedBoxTriangulation.boxTriangles prepared.leaves).length) : Bool :=
  let retained := getLeaf prepared (PreparedBoxTriangulation.boxIndex prepared.leaves face)
  Point.Vector.Pivot.axis (retained.centers (if face.val % 2 = 0 then 1 else 0))

/-- A true original leaf half-plane supplies coordinate products for its same retained global corner comparison. -/
theorem corner_products (corner : Corner mesh.triangulation) :
    Winding.Comparison.CoordinateProducts (cornerComparison prepared mesh corner) (faceAxis prepared corner.face) :=
  (getLeaf prepared (cornerLeaf prepared mesh corner)).law.2.2.2.2.2.2.2
    (leafCorner prepared mesh corner)

section Sewing

variable (gluing : Gluing mesh.triangulation) (checked : Incidence gluing)
  (originalPaths : Paths mesh.triangulation) (readback : PathReadback prepared mesh gluing originalPaths)
  (originalComparisons : Comparisons originalPaths (1 : Rational))
  (retained : ComparisonReadback prepared mesh gluing originalComparisons)

include checked readback

/-- The actual inverse incidence readback identifies each matched original global corner path. -/
private theorem corner_path_readback (corner : Corner mesh.triangulation) :
    path originalPaths (checked.slot corner) = cornerPath prepared mesh corner :=
  (readback (checked.slot corner).code).trans
    (congrArg (cornerPath prepared mesh) (checked.corner_slot corner))

include retained

/-- The actual whole comparison cache retains the same covered interval at every matched original global corner. -/
private theorem corner_interval_readback (corner : Corner mesh.triangulation) :
    (comparison originalComparisons (checked.slot corner)).interval =
      (cornerComparison prepared mesh corner).interval :=
  (comparison_readbacks prepared mesh gluing originalPaths readback originalComparisons retained
    (checked.slot corner).code).1.trans
      (congrArg (fun selected : Corner mesh.triangulation => (cornerComparison prepared mesh selected).interval)
        (checked.corner_slot corner))

/-- Actual global scans inherit true local whole-edge products through the same retained occurrence maps. -/
theorem mesh_products : CoordinateProducts checked originalComparisons (faceAxis prepared) := by
  intro corner time inside
  have interval := corner_interval_readback prepared mesh gluing checked originalPaths readback
    originalComparisons retained corner
  have originalInside : (cornerComparison prepared mesh corner).interval.Contains time := interval ▸ inside
  have paid := corner_products prepared mesh corner time originalInside
  have lower := congrArg (fun covered : Interval.Bounds => covered.lower) interval
  change 0 <
    (if faceAxis prepared corner.face then (path originalPaths (checked.slot corner)).imagPart
      else (path originalPaths (checked.slot corner)).realPart).eval
        (comparison originalComparisons (checked.slot corner)).interval.lower *
      (if faceAxis prepared corner.face then (path originalPaths (checked.slot corner)).imagPart
        else (path originalPaths (checked.slot corner)).realPart).eval time
  rewrite [lower, corner_path_readback prepared mesh gluing checked originalPaths readback corner]
  exact paid

/-- Supplied scans in any retained parameter inherit the same original geometric whole-edge coordinate products. -/
private theorem mesh_products_of_comparisons {parameter : Rational}
    (supplied : Comparisons originalPaths parameter) :
    CoordinateProducts checked supplied (faceAxis prepared) := by
  have geometry := mesh_products prepared mesh gluing checked originalPaths readback originalComparisons retained
  intro corner
  exact Winding.Comparison.coordinateProducts_of_comparison
    (comparison originalComparisons (checked.slot corner)) (comparison supplied (checked.slot corner)) _
    (geometry corner)

/-- The same actual filling geometry and arbitrary positive-parameter scans derive all three zero boundary readings.

The independent comparison bank retains its original intervals, covers,
sample normalizations and raw indices. Only coordinate readbacks change
their displayed quadratic carrier; no multiplication or parameter-unit
identification is asserted. Physical endpoint incidence and full reversed
internal images derive cancellation before the boundary is selected.
-/
private theorem boundary_readings_of_comparisons {parameter : Rational} (positive : 0 < parameter)
    (supplied : Comparisons originalPaths parameter) (canonical : CanonicalVertices prepared) :
    Lifted.sum positive (fun slot => (comparison supplied slot).traversal.turn)
        (Slot.boundaryOccurrences mesh.triangulation) = Lifted.zero positive ∧
      boundaryCrossings supplied = 0 ∧
        sumFin (fun index => (path originalPaths (.boundary index)).doubledWinding) = 0 := by
  let coordinates := fun value : Pair Rational 1 => (⟨value.re, value.im⟩ : Pair Rational parameter)
  have endpoints : Endpoints originalPaths (fun vertex =>
      (⟨(image horizontal vertical (mesh.coordinate vertex)).x,
        (image horizontal vertical (mesh.coordinate vertex)).y⟩ : Pair Rational parameter)) := by
    intro slot
    have original := paths_endpoints_mesh prepared mesh gluing checked originalPaths readback canonical slot
    exact ⟨congrArg coordinates original.1, congrArg coordinates original.2⟩
  have opposite : OppositeValues originalPaths parameter := by
    intro index time
    exact congrArg coordinates
      (paths_opposite_values prepared mesh gluing checked originalPaths readback canonical index time)
  have unit := paths_unit_of_readback prepared mesh gluing originalPaths readback
  have products := mesh_products_of_comparisons prepared mesh gluing checked originalPaths readback
    originalComparisons retained supplied
  exact ⟨boundary_turn_eq_zero_of_values positive checked supplied endpoints unit opposite
      (faceAxis prepared) products,
    boundary_crossings_eq_zero_of_values checked supplied endpoints unit opposite (faceAxis prepared) products,
    boundary_raw_eq_zero_of_values checked supplied endpoints unit opposite (faceAxis prepared) products⟩

/-- Genuine geometry and incidence give zero outer lifted turn for the same retained image grid.

Canonical corner provenance derives actual physical endpoint meetings and
whole reverse internal images. Original leaf products transfer to the same
supplied scan caches. The original occurrence permutation then cancels the
internal terms; no boundary count, reference winding or Euler value is input.
-/
theorem boundary_turn_zero (canonical : CanonicalVertices prepared) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun slot => (comparison originalComparisons slot).traversal.turn)
      (Slot.boundaryOccurrences mesh.triangulation) = Lifted.zero (by decide : (0 : Rational) < 1) :=
  (boundary_readings_of_comparisons prepared mesh gluing checked originalPaths readback
    originalComparisons retained (by decide : (0 : Rational) < 1) originalComparisons canonical).1

/-- The four retained ordered leaf-side words have zero complete turn by actual finite incidence and geometry.

The original code and slot banks are supplied with their exact constructor
and occurrence readbacks. Genuine leaf products and reverse internal
paths derive the outer zero; no boundary turn or count is an input.
-/
theorem boundary_sides_turn_zero (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (codesOriginal : codes = sideIndices prepared decomposition)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (selected : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) (codes side) (slots side)) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun side : Fin 4 => Lifted.sum (by decide)
        (fun code => (boundaryComparison prepared side code).traversal.turn) (codes side))
      (List.ofFn (fun side : Fin 4 => side)) = Lifted.zero (by decide) := by
  let boundaryValue := fun boundary : Fin mesh.triangulation.boundary.length =>
    (comparison originalComparisons (.boundary boundary)).traversal.turn
  let slotValue := fun slot : Slot mesh.triangulation =>
    (comparison originalComparisons slot).traversal.turn
  let allSides := List.ofFn (fun side : Fin 4 => side)
  let words := List.ofFn (fun side : Fin 4 => slots side)
  have originalSelected (side : Fin 4) : List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
      (sideIndices prepared decomposition side) (slots side) := by
    have same := congrArg (fun values : VectorData (List (Fin prepared.leaves.length)) 4 => values side)
      codesOriginal
    exact Eq.ndrec (motive := fun values : List (Fin prepared.leaves.length) =>
      List.Forall₂ (fun code boundary =>
        checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) values (slots side))
      (selected side) same
  have permutation := boundary_slots_permutation prepared mesh checked proper canonical unique reduced
    decomposition original slots originalSelected
  have each (side : Fin 4) := boundary_slots_turns prepared mesh checked originalPaths readback
    originalComparisons retained side (codes side) (slots side) (selected side)
  have rows := Lifted.sum_congr (by decide : (0 : Rational) < 1) allSides
    (fun side => Lifted.sum (by decide)
      (fun code => (boundaryComparison prepared side code).traversal.turn) (codes side))
    (fun side => Lifted.sum (by decide) boundaryValue (slots side)) (fun side _ => (each side).symm)
  have rowMap : allSides.map (fun side => slots side) = words :=
    OfFn.Basic.map_ofFn (function := fun side : Fin 4 => side) (transform := fun side => slots side)
  have nested : Lifted.sum (by decide) (fun side => Lifted.sum (by decide) boundaryValue (slots side)) allSides =
      Lifted.sum (by decide) boundaryValue words.flatten :=
    (Lifted.sum_map (by decide) (fun word => Lifted.sum (by decide) boundaryValue word)
      (fun side => slots side) allSides).symm.trans
        ((congrArg (Lifted.sum (by decide) (fun word => Lifted.sum (by decide) boundaryValue word)) rowMap).trans
          (Lifted.sum_flatten (by decide) boundaryValue words).symm)
  have outerMap : (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index)).map Slot.boundary =
      Slot.boundaryOccurrences mesh.triangulation :=
    OfFn.Basic.map_ofFn (function := fun index : Fin mesh.triangulation.boundary.length => index)
      (transform := Slot.boundary)
  have whole : Lifted.sum (by decide) boundaryValue
      (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index)) = Lifted.zero (by decide) :=
    (Lifted.sum_map (by decide) slotValue Slot.boundary
      (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index))).symm.trans
        ((congrArg (Lifted.sum (by decide) slotValue) outerMap).trans
          (boundary_turn_zero prepared mesh gluing checked originalPaths readback
            originalComparisons retained canonical))
  exact rows.trans (nested.trans ((Lifted.sum_permutation (by decide) boundaryValue permutation).trans whole))

/-- Supplied positive-parameter whole sides inherit the same original filled-grid turn telescope.

Every needed leaf comparison is an erased edge-index adoption of the
supplied global mesh cache. Genuine affine restrictions, checked side
incidence and the retained grid half-planes derive the full signed zero
word; no scan, leaf traversal or balance premise is constructed.
-/
theorem boundary_whole_turn_zero_of_comparisons {turnParameter : Rational} (positive : 0 < turnParameter)
    (supplied : Comparisons originalPaths turnParameter) (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (codesOriginal : codes = sideIndices prepared decomposition)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (selected : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) (codes side) (slots side))
    (wholeEdges : Fin 4 → PolynomialEdge)
    (whole : ∀ side, Comparison (wholeEdges side) turnParameter ⊕ Reversal (wholeEdges side) turnParameter)
    (wholeUnit : ∀ side, Sum.elim (fun _ => (wholeEdges side).start = 0 ∧ (wholeEdges side).stop = 1)
      (fun _ => (wholeEdges side).start = 1 ∧ (wholeEdges side).stop = 0) (whole side))
    (wholeValues : ∀ side time, value (wholeEdges side) turnParameter time =
      let point := Affine.line (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side)
        (Sum.elim (fun _ => time) (fun _ => 1 - time) (whole side))
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational turnParameter)) :
    Lifted.sum positive
      (fun side : Fin 4 => Sum.elim
        (fun compared : Comparison (wholeEdges side) turnParameter => compared.traversal.turn)
        (fun reversed : Reversal (wholeEdges side) turnParameter => reversed.turn) (whole side))
      (List.ofFn (fun side : Fin 4 => side)) = Lifted.zero positive := by
  let leafSide (side : Fin 4) (code : Fin prepared.leaves.length) :
      Comparison (boundaryPath prepared side code) turnParameter :=
    let corner := boundaryCorner prepared mesh code side
    let same := (corner_path_readback prepared mesh gluing checked originalPaths readback corner).trans
      (boundaryCorner_path prepared mesh code side)
    (comparison supplied (checked.slot corner)).cast same
  let boundaryValue := fun boundary : Fin mesh.triangulation.boundary.length =>
    (comparison supplied (.boundary boundary)).traversal.turn
  let slotValue := fun slot : Slot mesh.triangulation => (comparison supplied slot).traversal.turn
  let wholeValue := fun side : Fin 4 => Sum.elim
    (fun compared : Comparison (wholeEdges side) turnParameter => compared.traversal.turn)
    (fun reversed : Reversal (wholeEdges side) turnParameter => reversed.turn) (whole side)
  let allSides := List.ofFn (fun side : Fin 4 => side)
  let words := List.ofFn (fun side : Fin 4 => slots side)
  have originalSelected (side : Fin 4) : List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary)
      (sideIndices prepared decomposition side) (slots side) := by
    have same := congrArg (fun values : VectorData (List (Fin prepared.leaves.length)) 4 => values side)
      codesOriginal
    exact Eq.ndrec (motive := fun values : List (Fin prepared.leaves.length) =>
      List.Forall₂ (fun code boundary =>
        checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) values (slots side))
      (selected side) same
  have permutation := boundary_slots_permutation prepared mesh checked proper canonical unique reduced
    decomposition original slots originalSelected
  have row (side : Fin 4) {codes : List (Fin prepared.leaves.length)}
      {slots : List (Fin mesh.triangulation.boundary.length)}
      (selected : List.Forall₂ (fun code boundary =>
        checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) codes slots) :
      Lifted.sum positive boundaryValue slots =
        Lifted.sum positive (fun code => (leafSide side code).traversal.turn) codes := by
    induction selected with
    | nil => rfl
    | @cons code boundary codes slots located remaining same =>
        have cache : (leafSide side code).traversal.turn = boundaryValue boundary := by
          have cast := Comparison.cast_turn
            ((corner_path_readback prepared mesh gluing checked originalPaths readback
              (boundaryCorner prepared mesh code side)).trans (boundaryCorner_path prepared mesh code side))
            (comparison supplied (checked.slot (boundaryCorner prepared mesh code side)))
          exact cast.trans (congrArg slotValue located)
        exact congrArg₂ Lifted.compose cache.symm same
  have each (side : Fin 4) : Lifted.sum positive boundaryValue (slots side) = wholeValue side := by
    have cached := (congrArg (fun values : VectorData (List (Fin prepared.leaves.length)) 4 => values side)
      codesOriginal).trans (sideIndices_original prepared decomposition original side)
    have actual := (boundary_side_readbacks_of_comparisons prepared positive canonical proper side
      (leafSide side) (whole side) (wholeUnit side) (wholeValues side)).2
    exact (row side (selected side)).trans
      ((congrArg (Lifted.sum positive (fun code => (leafSide side code).traversal.turn)) cached).trans actual)
  have rows := Lifted.sum_congr positive allSides wholeValue
    (fun side => Lifted.sum positive boundaryValue (slots side)) (fun side _ => (each side).symm)
  have rowMap : allSides.map (fun side => slots side) = words :=
    OfFn.Basic.map_ofFn (function := fun side : Fin 4 => side) (transform := fun side => slots side)
  have nested : Lifted.sum positive (fun side => Lifted.sum positive boundaryValue (slots side)) allSides =
      Lifted.sum positive boundaryValue words.flatten :=
    (Lifted.sum_map positive (fun word => Lifted.sum positive boundaryValue word)
      (fun side => slots side) allSides).symm.trans
        ((congrArg (Lifted.sum positive (fun word => Lifted.sum positive boundaryValue word)) rowMap).trans
          (Lifted.sum_flatten positive boundaryValue words).symm)
  have outerMap : (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index)).map Slot.boundary =
      Slot.boundaryOccurrences mesh.triangulation :=
    OfFn.Basic.map_ofFn (function := fun index : Fin mesh.triangulation.boundary.length => index)
      (transform := Slot.boundary)
  have zero := (boundary_readings_of_comparisons prepared mesh gluing checked originalPaths readback
    originalComparisons retained positive supplied canonical).1
  have wholeZero : Lifted.sum positive boundaryValue
      (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index)) = Lifted.zero positive :=
    (Lifted.sum_map positive slotValue Slot.boundary
      (List.ofFn (fun index : Fin mesh.triangulation.boundary.length => index))).symm.trans
        ((congrArg (Lifted.sum positive slotValue) outerMap).trans zero)
  exact rows.trans (nested.trans ((Lifted.sum_permutation positive boundaryValue permutation).trans wholeZero))

/-- Four independent original signed side owners inherit the genuine filled-grid boundary turn zero.

Each side supplies its actual forward comparison or retained descending
reversal, unit endpoints and physical image. True affine restrictions and
ordered incidence sewing derive cancellation with full winding; no extra
diagonal whole path or proposed boundary reading is supplied.
-/
theorem boundary_whole_turn_zero (proper : box.Proper) (canonical : CanonicalVertices prepared)
    (unique : mesh.vertices.Nodup)
    (reduced : mesh.triangulation.boundary.Pairwise (fun first last => first ≠ last.reverse))
    (decomposition : PreparedBoxPartitions.SideDecomposition prepared.actualDepth)
    (original : decomposition = PreparedBoxPartitions.decomposeSides prepared.actualDepth)
    (codes : VectorData (List (Fin prepared.leaves.length)) 4)
    (codesOriginal : codes = sideIndices prepared decomposition)
    (slots : VectorData (List (Fin mesh.triangulation.boundary.length)) 4)
    (selected : ∀ side, List.Forall₂ (fun code boundary =>
      checked.slot (boundaryCorner prepared mesh code side) = .boundary boundary) (codes side) (slots side))
    (wholeEdges : Fin 4 → PolynomialEdge)
    (whole : ∀ side, Comparison (wholeEdges side) (1 : Rational) ⊕ Reversal (wholeEdges side) (1 : Rational))
    (wholeUnit : ∀ side, Sum.elim (fun _ => (wholeEdges side).start = 0 ∧ (wholeEdges side).stop = 1)
      (fun _ => (wholeEdges side).start = 1 ∧ (wholeEdges side).stop = 0) (whole side))
    (wholeValues : ∀ side time, value (wholeEdges side) (1 : Rational) time =
      let point := Affine.line (Corners.sideStart box side)
        (Corners.sideFinish box side - Corners.sideStart box side)
        (Sum.elim (fun _ => time) (fun _ => 1 - time) (whole side))
      (⟨(image horizontal vertical point).x, (image horizontal vertical point).y⟩ : Pair Rational 1)) :
    Lifted.sum (by decide : (0 : Rational) < 1)
      (fun side : Fin 4 => Sum.elim
        (fun compared : Comparison (wholeEdges side) (1 : Rational) => compared.traversal.turn)
        (fun reversed : Reversal (wholeEdges side) (1 : Rational) => reversed.turn) (whole side))
      (List.ofFn (fun side : Fin 4 => side)) = Lifted.zero (by decide) :=
  boundary_whole_turn_zero_of_comparisons prepared mesh gluing checked originalPaths readback
    originalComparisons retained (by decide : (0 : Rational) < 1) originalComparisons
    proper canonical unique reduced decomposition original codes codesOriginal slots selected
    wholeEdges whole wholeUnit wholeValues

/-- The same global occurrence bank has zero outer raw index with its actual endpoint phases and factor four. -/
theorem boundary_raw_zero (canonical : CanonicalVertices prepared) :
    Purelib.Algebra.FiniteSum.Fin.sumFin
      (fun index => (path originalPaths (.boundary index)).doubledWinding) = 0 :=
  boundary_raw_eq_zero_of_values checked originalComparisons
    (paths_endpoints_mesh prepared mesh gluing checked originalPaths readback canonical)
    (paths_unit_of_readback prepared mesh gluing originalPaths readback)
    (paths_opposite_values prepared mesh gluing checked originalPaths readback canonical)
    (faceAxis prepared) (mesh_products prepared mesh gluing checked originalPaths readback
      originalComparisons retained)

end Sewing

end Occurrences

namespace Filled

/-- A retained filled grid derives zero full turn, signed cut count and raw boundary index in any positive parameter.

The supplied comparisons concern the same original path bank, while the
original filling retains its independent leaf comparisons and all genuine
geometry/readbacks. Canonical endpoints, whole-edge products and opposite
internal images derive each signed cancellation through the actual mesh
incidence. No scanner, source observation, desired count or unit change is
constructed or assumed.
-/
theorem boundary_readings_of_comparisons
    {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
    {floor : Rational} {prepared : Prepared box horizontal vertical horizontalBounds verticalBounds floor}
    (filling : Filled prepared) {parameter : Rational} (positive : 0 < parameter)
    (supplied : Comparisons filling.originalPaths parameter) (canonical : CanonicalVertices prepared) :
    Lifted.sum positive (fun slot => (comparison supplied slot).traversal.turn)
        (Slot.boundaryOccurrences filling.realization.mesh.triangulation) = Lifted.zero positive ∧
      boundaryCrossings supplied = 0 ∧
        sumFin (fun index => (path filling.originalPaths (.boundary index)).doubledWinding) = 0 :=
  Grid.boundary_readings_of_comparisons prepared filling.realization.mesh filling.realization.gluing
    filling.realization.incidence filling.originalPaths filling.pathReadback filling.originalComparisons
    filling.comparisonReadback positive supplied canonical

end Filled

namespace WholeSides

/-- Read the actual source endpoint of each original whole-grid restriction. -/
abbrev start (box : Box) (side : Fin 4) : Canonical :=
  Fin.cases ⟨box.xLower, box.yLower⟩
    (fun rest => Fin.cases ⟨box.xUpper, box.yLower⟩
      (fun last => Fin.cases ⟨box.xUpper, box.yUpper⟩ (fun _ => ⟨box.xLower, box.yLower⟩) last) rest) side

/-- Read the actual target endpoint, preserving the forward convention on the fourth raw side. -/
abbrev finish (box : Box) (side : Fin 4) : Canonical :=
  Fin.cases ⟨box.xUpper, box.yLower⟩
    (fun rest => Fin.cases ⟨box.xUpper, box.yUpper⟩ (fun _ => ⟨box.xLower, box.yUpper⟩) rest) side

/-- Every whole restriction begins at an actual point of its same original box. -/
theorem start_inside (box : Box) (side : Fin 4) : box.Contains (start box side) := by
  have low : box.Contains (⟨box.xLower, box.yLower⟩ : Canonical) :=
    ⟨Basic.le_refl _, box.x_valid, Basic.le_refl _, box.y_valid⟩
  have right : box.Contains (⟨box.xUpper, box.yLower⟩ : Canonical) :=
    ⟨box.x_valid, Basic.le_refl _, Basic.le_refl _, box.y_valid⟩
  have upper : box.Contains (⟨box.xUpper, box.yUpper⟩ : Canonical) :=
    ⟨box.x_valid, Basic.le_refl _, box.y_valid, Basic.le_refl _⟩
  exact Fin.cases low (fun rest => Fin.cases right (fun last => Fin.cases upper (fun _ => low) last) rest) side

/-- Every whole restriction ends at an actual point of its same original box. -/
theorem finish_inside (box : Box) (side : Fin 4) : box.Contains (finish box side) := by
  have right : box.Contains (⟨box.xUpper, box.yLower⟩ : Canonical) :=
    ⟨box.x_valid, Basic.le_refl _, Basic.le_refl _, box.y_valid⟩
  have upper : box.Contains (⟨box.xUpper, box.yUpper⟩ : Canonical) :=
    ⟨box.x_valid, Basic.le_refl _, box.y_valid, Basic.le_refl _⟩
  have left : box.Contains (⟨box.xLower, box.yUpper⟩ : Canonical) :=
    ⟨Basic.le_refl _, box.x_valid, box.y_valid, Basic.le_refl _⟩
  exact Fin.cases right (fun rest => Fin.cases upper (fun _ => left) rest) side

end WholeSides

set_option genInjectivity false in
/-- Four original whole-grid restrictions, their independent scans and the same retained raw reversal.

This nominal structure preserves the original coordinate pair and box as indices.
The first three paths follow bottom, right and top; the fourth is the
forward lower-left to upper-left raw path. Constructor equations and the
actual reversal parent are retained without a proposed turn or count.
-/
structure WholeSides (horizontal vertical : Sparse Rational 2) (box : Box) where
  /-- Read the same four retained original polynomial restrictions. -/
  edges : VectorData PolynomialEdge 4
  /-- Read the same four independently computed original whole-side scans. -/
  comparisons : DependentVector (fun side : Fin 4 => Comparison (edges side) (1 : Rational))
  /-- Read the same cached reversal of the supplied forward raw-side comparison. -/
  backward : Reversal (edges 3).reverse (1 : Rational)
  /-- The retained reversal has its exact supplied forward-scan parent. -/
  backward_original : backward = Reversal.ofComparison (comparisons.get 3)
  /-- Every original edge retains its actual coordinate-restriction constructor. -/
  original : ∀ side : Fin 4, edges side = segment horizontal vertical (WholeSides.start box side)
    (WholeSides.finish box side)

namespace WholeSides

variable {horizontal vertical : Sparse Rational 2} {box : Box}

/-- Adopt all four original restrictions, independent comparisons and their same raw reversal.

Only genuine constructor and parent identities are supplied. Every
computing payload is returned unchanged, without a scan, restriction,
reversal, frame or output factory.
-/
def ofComparisons (horizontal vertical : Sparse Rational 2) (box : Box)
    (edges : VectorData PolynomialEdge 4)
    (comparisons : DependentVector (fun side : Fin 4 => Comparison (edges side) (1 : Rational)))
    (backward : Reversal (edges 3).reverse (1 : Rational))
    (backwardOriginal : backward = Reversal.ofComparison (comparisons.get 3))
    (original : ∀ side : Fin 4, edges side = segment horizontal vertical (start box side) (finish box side)) :
    WholeSides horizontal vertical box := ⟨edges, comparisons, backward, backwardOriginal, original⟩

/-- Genuine whole-image clearance constructs one independent original side comparison. -/
private def compare (horizontal vertical : Sparse Rational 2) (box : Box) (side : Fin 4)
    (edge : PolynomialEdge) (original : edge = segment horizontal vertical (start box side) (finish box side))
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    Comparison edge (1 : Rational) :=
  have unit : edge.start = 0 ∧ edge.stop = 1 := by
    cases original
    exact segment_unit _ _ _ _
  have proper : edge.start < edge.stop := by rewrite [unit.1, unit.2]; decide
  let clearance := segment_clearance horizontal vertical box (start box side) (finish box side)
    edge original proper (start_inside box side) (finish_inside box side) floor positive uniform
  Comparison.ofClearance edge (by decide) proper clearance

/-- Build only the three missing whole sides, retaining the actual supplied raw edge, scan and reversal.

The same positive whole-image floor pays the three new restrictions.
Their four-row tuple stores the supplied raw parents directly, including
stationary restrictions and every original axis/cut convention.
-/
def ofRaw (horizontal vertical : Sparse Rational 2) (box : Box)
    (raw : PolynomialEdge) (rawOriginal : raw = segment horizontal vertical (start box 3) (finish box 3))
    (rawComparison : Comparison raw (1 : Rational)) (rawBackward : Reversal raw.reverse (1 : Rational))
    (rawBackwardOriginal : rawBackward = Reversal.ofComparison rawComparison)
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    WholeSides horizontal vertical box :=
  let first := segment horizontal vertical (start box 0) (finish box 0)
  let physical := segment horizontal vertical (start box 1) (finish box 1)
  let top := segment horizontal vertical (start box 2) (finish box 2)
  let firstComparison := compare horizontal vertical box 0 first rfl floor positive uniform
  let physicalComparison := compare horizontal vertical box 1 physical rfl floor positive uniform
  let topComparison := compare horizontal vertical box 2 top rfl floor positive uniform
  let edges : VectorData PolynomialEdge 4 := .cons first (.cons physical (.cons top (.cons raw .nil)))
  let comparisons : DependentVector (fun side : Fin 4 => Comparison (edges side) (1 : Rational)) :=
    .cons firstComparison (.cons physicalComparison (.cons topComparison (.cons rawComparison .nil)))
  ofComparisons horizontal vertical box edges comparisons rawBackward rawBackwardOriginal (fun side => by
    refine Fin.cases rfl (fun rest => Fin.cases rfl (fun last => Fin.cases rfl (fun remaining => ?_) last) rest) side
    refine Fin.cases ?_ (fun empty => Fin.elim0 empty) remaining
    exact rawOriginal)

/-- Construct a complete missing whole-side bank and delegate its shared branch after retaining raw data once.

Only the original coordinate pair, box and genuine positive uniform image
floor are needed. The forward raw edge, its independent scan and actual
reversal are built once before the other three sides are prepared.
-/
def prepare (horizontal vertical : Sparse Rational 2) (box : Box)
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    WholeSides horizontal vertical box :=
  let raw := segment horizontal vertical (start box 3) (finish box 3)
  let rawComparison := compare horizontal vertical box 3 raw rfl floor positive uniform
  let rawBackward := Reversal.ofComparison rawComparison
  ofRaw horizontal vertical box raw rfl rawComparison rawBackward rfl floor positive uniform

/-- Every retained whole-side comparison uses the original unit source parameters. -/
theorem unit (actual : WholeSides horizontal vertical box) (side : Fin 4) :
    (actual.edges side).start = 0 ∧ (actual.edges side).stop = 1 := by
  rewrite [actual.original side]
  exact segment_unit _ _ _ _

/-- Read the complete original polynomial image along the actual retained box-side parameter line. -/
theorem value (actual : WholeSides horizontal vertical box) (side : Fin 4) (time : Rational) :
    Path.value (actual.edges side) (1 : Rational) time =
      let point := Affine.line (start box side) (finish box side - start box side) time
      let actual := image horizontal vertical point
      (⟨actual.x, actual.y⟩ : Pair Rational 1) := by
  rewrite [actual.original side]
  exact segment_value _ _ _ _ _

/-- The unit box retains all actual endpoint coordinates, including the forward raw-side convention. -/
theorem unit_parameters :
    start Box.unit 0 = (⟨0, 0⟩ : Canonical) ∧ finish Box.unit 0 = (⟨1, 0⟩ : Canonical) ∧
      start Box.unit 1 = (⟨1, 0⟩ : Canonical) ∧ finish Box.unit 1 = (⟨1, 1⟩ : Canonical) ∧
      start Box.unit 2 = (⟨1, 1⟩ : Canonical) ∧ finish Box.unit 2 = (⟨0, 1⟩ : Canonical) ∧
      start Box.unit 3 = (⟨0, 0⟩ : Canonical) ∧ finish Box.unit 3 = (⟨0, 1⟩ : Canonical) := by decide

/-- Complete supplied edge, comparison and reversal banks survive their original tuple adopter unchanged. -/
theorem ofComparisons_readback (horizontal vertical : Sparse Rational 2) (box : Box)
    (edges : VectorData PolynomialEdge 4)
    (comparisons : DependentVector (fun side : Fin 4 => Comparison (edges side) (1 : Rational)))
    (backward : Reversal (edges 3).reverse (1 : Rational))
    (backwardOriginal : backward = Reversal.ofComparison (comparisons.get 3))
    (original : ∀ side : Fin 4, edges side = segment horizontal vertical (start box side) (finish box side)) :
    let actual := ofComparisons horizontal vertical box edges comparisons backward backwardOriginal original
    actual.edges = edges ∧ HEq actual.comparisons comparisons ∧ HEq actual.backward backward :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩

/-- Constructing the other three sides preserves the complete supplied original raw edge, scan and reversal. -/
theorem ofRaw_readback (horizontal vertical : Sparse Rational 2) (box : Box)
    (raw : PolynomialEdge) (rawOriginal : raw = segment horizontal vertical (start box 3) (finish box 3))
    (rawComparison : Comparison raw (1 : Rational)) (rawBackward : Reversal raw.reverse (1 : Rational))
    (rawBackwardOriginal : rawBackward = Reversal.ofComparison rawComparison)
    (floor : Rational) (positive : 0 < floor) (uniform : ImageFloor horizontal vertical box floor) :
    let actual := ofRaw horizontal vertical box raw rawOriginal rawComparison rawBackward rawBackwardOriginal
      floor positive uniform
    actual.edges 3 = raw ∧ HEq (actual.comparisons.get 3) rawComparison ∧ HEq actual.backward rawBackward :=
  ⟨rfl, HEq.rfl, HEq.rfl⟩

end WholeSides

/-- Multiply the two supplied original coordinate tables by one retained constant complex factor.

Both original polynomial parents remain supplied. The factor's scalar
constants are built once before the two coordinate products; no grid,
leaf, comparison, source programme or endpoint observation is rebuilt.
-/
def multiply (factor : Pair Rational 1) (horizontal vertical : Sparse Rational 2) :
    VectorData (Sparse Rational 2) 2 :=
  let real := Sparse.constant factor.re
  let imaginary := Sparse.constant factor.im
  .cons (Sparse.sub (Sparse.mul real horizontal) (Sparse.mul imaginary vertical))
    (.cons (Sparse.add (Sparse.mul imaginary horizontal) (Sparse.mul real vertical)) .nil)

/-- The supplied coordinate-table product reads the actual complete complex action at every parameter point. -/
private theorem multiply_value_proof (factor : Pair Rational 1) (horizontal vertical : Sparse Rational 2)
    (point : Canonical) :
    image (multiply factor horizontal vertical 0) (multiply factor horizontal vertical 1) point =
      let original := image horizontal vertical point
      (⟨factor.re * original.x - factor.im * original.y,
        factor.im * original.x + factor.re * original.y⟩ : Point Rational) := by
  apply Point.ext
  all_goals
    dsimp only [image, multiply, VectorData.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
      | rewrite [Sparse.eval_constant]
    rfl

/-- Read the exact complete coordinate product without exposing its construction body. -/
theorem multiply_value (factor : Pair Rational 1) (horizontal vertical : Sparse Rational 2)
    (point : Canonical) :
    image (multiply factor horizontal vertical 0) (multiply factor horizontal vertical 1) point =
      let original := image horizontal vertical point
      (⟨factor.re * original.x - factor.im * original.y,
        factor.im * original.x + factor.re * original.y⟩ : Point Rational) :=
  multiply_value_proof factor horizontal vertical point

/-- The actual complex action scales the same original whole-box image floor by its genuine squared norm.

The original pointwise floor and both exact coordinate tables remain
retained. No replacement lower bound, winding, source output or branch
reading is supplied as a premise.
-/
theorem multiply_floor (factor : Pair Rational 1) (horizontal vertical : Sparse Rational 2)
    (box : Box) (floor : Rational) (original : ImageFloor horizontal vertical box floor) :
    ImageFloor (multiply factor horizontal vertical 0) (multiply factor horizontal vertical 1)
      box ((factor.re ^ 2 + factor.im ^ 2) * floor) := by
  intro point inside
  have retained := original point inside
  have nonnegative : 0 ≤ factor.re ^ 2 + factor.im ^ 2 :=
    (show (0 : Rational) ≤ 0 + 0 by decide).trans
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct factor.re) (Arithmetic.sq_nonneg_direct factor.im))
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct retained nonnegative
  have scalar (a b x y : Rational) :
      (a * x - b * y) ^ 2 + (b * x + a * y) ^ 2 = (a ^ 2 + b ^ 2) * (x ^ 2 + y ^ 2) := by
    ring1
  have value := multiply_value factor horizontal vertical point
  change _ ≤ (image (multiply factor horizontal vertical 0) (multiply factor horizontal vertical 1) point).x ^ 2 +
    (image (multiply factor horizontal vertical 0) (multiply factor horizontal vertical 1) point).y ^ 2
  rewrite [value]
  exact bounded.trans_eq (scalar factor.re factor.im (image horizontal vertical point).x
    (image horizontal vertical point).y).symm

/-- Multiply two supplied original polynomial-coordinate pairs without replacing either parent.

The same four coefficient tables determine the complete two-parameter
complex product. Each cross-product is constructed once before the two
result coordinates are retained in the original vector container.
-/
def product (first last : VectorData (Sparse Rational 2) 2) : VectorData (Sparse Rational 2) 2 :=
  let real := Sparse.sub (Sparse.mul (first 0) (last 0)) (Sparse.mul (first 1) (last 1))
  let imaginary := Sparse.add (Sparse.mul (first 1) (last 0)) (Sparse.mul (first 0) (last 1))
  .cons real (.cons imaginary .nil)

/-- The retained polynomial-coordinate product has the full complex value of both original images. -/
private theorem product_value_proof (first last : VectorData (Sparse Rational 2) 2) (point : Canonical) :
    image (product first last 0) (product first last 1) point =
      let a := image (first 0) (first 1) point
      let b := image (last 0) (last 1) point
      (⟨a.x * b.x - a.y * b.y, a.y * b.x + a.x * b.y⟩ : Point Rational) := by
  apply Point.ext
  all_goals
    dsimp only [image, product, VectorData.get]
    repeat first
      | rewrite [Sparse.eval_sub]
      | rewrite [Sparse.eval_add]
      | rewrite [Sparse.eval_mul]
    rfl

/-- Read the full product of both supplied original coordinate owners at their same actual parameter point. -/
theorem product_value (first last : VectorData (Sparse Rational 2) 2) (point : Canonical) :
    image (product first last 0) (product first last 1) point =
      let a := image (first 0) (first 1) point
      let b := image (last 0) (last 1) point
      (⟨a.x * b.x - a.y * b.y, a.y * b.x + a.x * b.y⟩ : Point Rational) :=
  product_value_proof first last point

/-- Two genuine whole-box image payments give the product payment on the same retained coordinate product.

The first supplied payment is nonnegative. Both original pointwise
bounds remain retained at the same box and parameters; squared-norm
multiplicativity derives the new floor without a path or count premise.
-/
theorem product_floor (first last : VectorData (Sparse Rational 2) 2) (box : Box)
    (firstFloor lastFloor : Rational) (nonnegative : 0 ≤ firstFloor)
    (firstBound : ImageFloor (first 0) (first 1) box firstFloor)
    (lastBound : ImageFloor (last 0) (last 1) box lastFloor) :
    ImageFloor (product first last 0) (product first last 1) box (firstFloor * lastFloor) := by
  intro point inside
  have firstPaid := firstBound point inside
  have lastPaid := lastBound point inside
  have lastNonnegative : 0 ≤ (image (last 0) (last 1) point).x ^ 2 +
      (image (last 0) (last 1) point).y ^ 2 :=
    (show (0 : Rational) ≤ 0 + 0 by decide).trans
      (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) (Arithmetic.sq_nonneg_direct _))
  have initial := Arithmetic.mul_le_mul_of_nonneg_left_direct lastPaid nonnegative
  have final := Arithmetic.mul_le_mul_of_nonneg_right_direct firstPaid lastNonnegative
  have scalar (a b c d : Rational) :
      (a * c - b * d) ^ 2 + (b * c + a * d) ^ 2 = (a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2) := by
    ring1
  change _ ≤ (image (product first last 0) (product first last 1) point).x ^ 2 +
    (image (product first last 0) (product first last 1) point).y ^ 2
  rewrite [product_value]
  exact (initial.trans final).trans_eq (scalar (image (first 0) (first 1) point).x
    (image (first 0) (first 1) point).y (image (last 0) (last 1) point).x
    (image (last 0) (last 1) point).y).symm

/-- Construct the original leaf once from genuine signed-coordinate bounds and same-sign products.

The bounds concern the actual whole box and its original six paths.
The current scanner retains the same margin-based cover and clearance.
-/
private def ofCoordinateBounds (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary negative : Bool)
    (lower : Rational) (positive : 0 < lower) (centerPoint : Canonical)
    (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      if negative then Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -lower
      else lower ≤ Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (squared : ∀ point, leaf.Contains point → lower ^ 2 ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ^ 2)
    (sameSign : ∀ first last, leaf.Contains first → leaf.Contains last →
      0 < Point.Vector.Pivot.coordinate imaginary (image horizontal vertical first) *
        Point.Vector.Pivot.coordinate imaginary (image horizontal vertical last))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    LeafData horizontal vertical leaf (lower ^ 2) :=
  let parameters := vertices leaf
  have inside := vertices_inside leaf
  let floor := lower ^ 2
  have uniform : ImageFloor horizontal vertical leaf floor := by
    intro point pointInside
    have square := squared point pointInside
    cases imaginary with
    | false =>
      exact (show lower ^ 2 = lower ^ 2 + 0 by ring1).trans_le
        (Arithmetic.add_le_add_direct square (Arithmetic.sq_nonneg_direct _))
    | true =>
      exact (show lower ^ 2 = 0 + lower ^ 2 by ring1).trans_le
        (Arithmetic.add_le_add_direct (Arithmetic.sq_nonneg_direct _) square)
  let originalComparisons := coordinateScans horizontal vertical leaf parameters originalPaths unit realized inside
    imaginary negative lower positive uniform bounded
  let center := image horizontal vertical centerPoint
  let centers : VectorData (Point Rational) 2 := .cons center (.cons center .nil)
  have centers_eq : ∀ face : Fin 2, centers face = center := by
    intro face
    refine Fin.cases rfl (fun rest => Fin.cases rfl (fun empty => Fin.elim0 empty) rest) face
  have parameterInside (slot : Slot Quadrilateral.disk) (time : Rational)
      (timeInside : (comparison originalComparisons slot).interval.Contains time) :
      leaf.Contains (parameter parameters slot time) := by
    let actual := comparison originalComparisons slot
    have first := timeInside.1
    have last := timeInside.2
    rewrite [actual.start_eq, (unit slot).1] at first
    rewrite [actual.stop_eq, (unit slot).2] at last
    exact parameter_inside leaf parameters inside slot time first last
  have products : CoordinateProducts Quadrilateral.surface.incidence originalComparisons
      (fun face => Point.Vector.Pivot.axis (centers face)) := by
    intro corner time timeInside
    let slot := Quadrilateral.surface.incidence.slot corner
    let actual := comparison originalComparisons slot
    have paid := sameSign (parameter parameters slot actual.interval.lower)
      (parameter parameters slot time)
      (parameterInside slot actual.interval.lower ⟨Basic.le_refl _, actual.interval.valid⟩)
      (parameterInside slot time timeInside)
    have before := realized slot actual.interval.lower
    have after := realized slot time
    have axisOriginal : Point.Vector.Pivot.axis (centers corner.face) = imaginary :=
      (congrArg Point.Vector.Pivot.axis (centers_eq corner.face)).trans selected
    change 0 < (if Point.Vector.Pivot.axis (centers corner.face) then (path originalPaths slot).imagPart
      else (path originalPaths slot).realPart).eval actual.interval.lower *
        (if Point.Vector.Pivot.axis (centers corner.face) then (path originalPaths slot).imagPart
          else (path originalPaths slot).realPart).eval time
    rewrite [axisOriginal]
    cases imaginary with
    | false =>
      exact paid.trans_eq ((congrArg₂ (fun a b : Pair Rational 1 => a.re * b.re) before after).symm)
    | true =>
      exact paid.trans_eq ((congrArg₂ (fun a b : Pair Rational 1 => a.im * b.im) before after).symm)
  ⟨parameters, originalPaths, originalComparisons, centers, inside, unit, realized,
    endpoints, opposite, ⟨centerPoint, centerOnDiagonal, fun face => centers_eq face⟩,
    (by
      intro face
      rewrite [centers_eq]
      obtain ⟨time, lowerTime, upperTime, point_eq⟩ := centerOnDiagonal
      have centerInside : leaf.Contains centerPoint := by
        rewrite [point_eq]
        exact Box.contains_line (inside 0) (inside 1) ⟨lowerTime, upperTime⟩
      exact uniform centerPoint centerInside), products⟩

/-- Adopt the supplied original paths into a leaf with a genuine positive coordinate floor.

The supplied unit parameters, physical realization, endpoints and opposite
occurrences remain the certificate evidence for the same path bank. The
whole-box coordinate floor constructs its scans and same-pivot products.
The shared center is the image of the supplied point on the original diagonal.
-/
def ofCoordinateLowerFromCenter (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    LeafData horizontal vertical leaf (lower ^ 2) :=
  ofCoordinateBounds horizontal vertical leaf imaginary false lower positive centerPoint centerOnDiagonal
    selected bounded
    (fun point inside => Arithmetic.pow_le_pow_direct positive.le (bounded point inside) 2)
    (fun first last firstInside lastInside => Arithmetic.mul_pos_direct
      (positive.trans_le (bounded first firstInside)) (positive.trans_le (bounded last lastInside)))
    originalPaths unit realized endpoints opposite

/-- Adopt supplied original paths using the original lower-left image as center. -/
def ofCoordinateLowerFrom (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      lower ≤ Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    LeafData horizontal vertical leaf (lower ^ 2) :=
  ofCoordinateLowerFromCenter horizontal vertical leaf imaginary lower positive (vertices leaf 0)
    ⟨0, by decide, by decide, (Affine.line_zero _ _).symm⟩ selected bounded
    originalPaths unit realized endpoints opposite

/-- Construct the original leaf paths using a supplied actual shared-diagonal center.

The selected coordinate has the supplied strict whole-box bound. The
original paths and independent comparisons retain that same coordinate.
-/
def ofCoordinateLowerCenter (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    LeafData horizontal vertical leaf (lower ^ 2) :=
  ofCoordinateLowerFromCenter horizontal vertical leaf imaginary lower positive centerPoint centerOnDiagonal
    selected bounded
    (paths horizontal vertical (vertices leaf)) (paths_unit horizontal vertical (vertices leaf))
    (paths_value horizontal vertical (vertices leaf)) (paths_endpoints horizontal vertical (vertices leaf))
    (paths_opposite horizontal vertical (vertices leaf))

/-- A genuine positive coordinate floor constructs the original leaf paths, scans and same-pivot certificates.

The selected coordinate is bounded below on the entire supplied box. Its
square gives the original scan clearance, and its strict sign supplies the
same face-coordinate products. No displacement estimate, refinement depth,
turn, count or boundary balance is assumed.
-/
def ofCoordinateLower (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    LeafData horizontal vertical leaf (lower ^ 2) :=
  ofCoordinateLowerFrom horizontal vertical leaf imaginary lower positive selected bounded
    (paths horizontal vertical (vertices leaf)) (paths_unit horizontal vertical (vertices leaf))
    (paths_value horizontal vertical (vertices leaf)) (paths_endpoints horizontal vertical (vertices leaf))
    (paths_opposite horizontal vertical (vertices leaf))

/-- Adopt supplied paths into a leaf with a genuine negative coordinate ceiling.

The original unit parameters, physical realization, endpoints and opposite
occurrences stay with the supplied path bank. Its actual negative coordinate
ceiling supplies the same clearance and same-pivot certificates. The shared
center is the image of the supplied point on the original diagonal.
-/
def ofCoordinateUpperFromCenter (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    LeafData horizontal vertical leaf (upper ^ 2) :=
  ofCoordinateBounds horizontal vertical leaf imaginary true upper positive centerPoint centerOnDiagonal
    selected bounded (by
    intro point inside
    have negative := Arithmetic.neg_le_neg_direct (bounded point inside)
    have magnitude : upper ≤ -Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) :=
      (show upper = -(-upper) by ring1).trans_le negative
    exact (Arithmetic.pow_le_pow_direct positive.le magnitude 2).trans_eq (by ring1)) (by
    intro first last firstInside lastInside
    have firstBound := Arithmetic.neg_le_neg_direct (bounded first firstInside)
    have lastBound := Arithmetic.neg_le_neg_direct (bounded last lastInside)
    have firstPositive := positive.trans_le
      ((show upper = -(-upper) by ring1).trans_le firstBound)
    have lastPositive := positive.trans_le
      ((show upper = -(-upper) by ring1).trans_le lastBound)
    exact (Arithmetic.mul_pos_direct firstPositive lastPositive).trans_eq (by ring1))
    originalPaths unit realized endpoints opposite

/-- Adopt supplied original paths using the original lower-left image as center. -/
def ofCoordinateUpperFrom (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    LeafData horizontal vertical leaf (upper ^ 2) :=
  ofCoordinateUpperFromCenter horizontal vertical leaf imaginary upper positive (vertices leaf 0)
    ⟨0, by decide, by decide, (Affine.line_zero _ _).symm⟩ selected bounded
    originalPaths unit realized endpoints opposite

/-- Construct the original leaf paths using a supplied actual shared-diagonal center.

The selected coordinate has the supplied strict whole-box bound. The
original paths and independent comparisons retain that same coordinate.
-/
def ofCoordinateUpperCenter (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper) :
    LeafData horizontal vertical leaf (upper ^ 2) :=
  ofCoordinateUpperFromCenter horizontal vertical leaf imaginary upper positive centerPoint centerOnDiagonal
    selected bounded
    (paths horizontal vertical (vertices leaf)) (paths_unit horizontal vertical (vertices leaf))
    (paths_value horizontal vertical (vertices leaf)) (paths_endpoints horizontal vertical (vertices leaf))
    (paths_opposite horizontal vertical (vertices leaf))

/-- A genuine negative coordinate ceiling constructs the same original leaf paths, scans and same-pivot certificates.

The selected coordinate is at most minus the positive retained magnitude
throughout the whole box. Its actual square and two-negative-factor product
supply clearance and common pivot; no sign-changing endpoint is admitted.
-/
def ofCoordinateUpper (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper) :
    LeafData horizontal vertical leaf (upper ^ 2) :=
  ofCoordinateUpperFrom horizontal vertical leaf imaginary upper positive selected bounded
    (paths horizontal vertical (vertices leaf)) (paths_unit horizontal vertical (vertices leaf))
    (paths_value horizontal vertical (vertices leaf)) (paths_endpoints horizontal vertical (vertices leaf))
    (paths_opposite horizontal vertical (vertices leaf))

/-- The supplied-center constructor retains the original canonical box vertices. -/
theorem ofCoordinateLowerFromCenter_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateLowerFromCenter horizontal vertical leaf imaginary lower positive centerPoint centerOnDiagonal
      selected bounded
      originalPaths unit realized endpoints opposite).vertices = vertices leaf := by
  dsimp only [ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the same ordered original paths. -/
theorem ofCoordinateLowerFromCenter_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateLowerFromCenter horizontal vertical leaf imaginary lower positive centerPoint centerOnDiagonal
      selected bounded
      originalPaths unit realized endpoints opposite).originalPaths =
      originalPaths := by
  dsimp only [ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the original canonical box vertices. -/
theorem ofCoordinateLowerCenter_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    (ofCoordinateLowerCenter horizontal vertical leaf imaginary lower positive centerPoint centerOnDiagonal
      selected bounded).vertices = vertices leaf := by
  dsimp only [ofCoordinateLowerCenter, ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the same ordered original paths. -/
theorem ofCoordinateLowerCenter_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    (ofCoordinateLowerCenter horizontal vertical leaf imaginary lower positive centerPoint centerOnDiagonal
      selected bounded).originalPaths =
      paths horizontal vertical (vertices leaf) := by
  dsimp only [ofCoordinateLowerCenter, ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the original canonical box vertices. -/
theorem ofCoordinateUpperFromCenter_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateUpperFromCenter horizontal vertical leaf imaginary upper positive centerPoint centerOnDiagonal
      selected bounded
      originalPaths unit realized endpoints opposite).vertices = vertices leaf := by
  dsimp only [ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the same ordered original paths. -/
theorem ofCoordinateUpperFromCenter_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateUpperFromCenter horizontal vertical leaf imaginary upper positive centerPoint centerOnDiagonal
      selected bounded
      originalPaths unit realized endpoints opposite).originalPaths =
      originalPaths := by
  dsimp only [ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the original canonical box vertices. -/
theorem ofCoordinateUpperCenter_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper) :
    (ofCoordinateUpperCenter horizontal vertical leaf imaginary upper positive centerPoint centerOnDiagonal
      selected bounded).vertices = vertices leaf := by
  dsimp only [ofCoordinateUpperCenter, ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The supplied-center constructor retains the same ordered original paths. -/
theorem ofCoordinateUpperCenter_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (centerPoint : Canonical) (centerOnDiagonal : DiagonalPoint (vertices leaf) centerPoint)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical centerPoint) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper) :
    (ofCoordinateUpperCenter horizontal vertical leaf imaginary upper positive centerPoint centerOnDiagonal
      selected bounded).originalPaths =
      paths horizontal vertical (vertices leaf) := by
  dsimp only [ofCoordinateUpperCenter, ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The adopted coordinate-floor leaf retains the original canonical box vertices. -/
theorem ofCoordinateLowerFrom_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateLowerFrom horizontal vertical leaf imaginary lower positive selected bounded
      originalPaths unit realized endpoints opposite).vertices = vertices leaf := by
  dsimp only [ofCoordinateLowerFrom, ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The adopted coordinate-floor leaf retains the supplied six ordered path occurrences. -/
theorem ofCoordinateLowerFrom_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point))
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateLowerFrom horizontal vertical leaf imaginary lower positive selected bounded
      originalPaths unit realized endpoints opposite).originalPaths = originalPaths := by
  dsimp only [ofCoordinateLowerFrom, ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The coordinate-floor constructor retains the same original canonical box vertices. -/
theorem ofCoordinateLower_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    (ofCoordinateLower horizontal vertical leaf imaginary lower positive selected bounded).vertices =
      vertices leaf := by
  dsimp only [ofCoordinateLower, ofCoordinateLowerFrom, ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The coordinate-floor constructor retains the original path factory and all six ordered occurrences. -/
theorem ofCoordinateLower_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (lower : Rational) (positive : 0 < lower)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point → lower ≤
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point)) :
    (ofCoordinateLower horizontal vertical leaf imaginary lower positive selected bounded).originalPaths =
      paths horizontal vertical (vertices leaf) := by
  dsimp only [ofCoordinateLower, ofCoordinateLowerFrom, ofCoordinateLowerFromCenter, ofCoordinateBounds]

/-- The adopted negative-coordinate leaf retains the original canonical box vertices. -/
theorem ofCoordinateUpperFrom_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateUpperFrom horizontal vertical leaf imaginary upper positive selected bounded
      originalPaths unit realized endpoints opposite).vertices = vertices leaf := by
  dsimp only [ofCoordinateUpperFrom, ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The adopted negative-coordinate leaf retains the supplied six ordered occurrences. -/
theorem ofCoordinateUpperFrom_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper)
    (originalPaths : Paths Quadrilateral.disk) (unit : UnitParameters originalPaths)
    (realized : Realization horizontal vertical (vertices leaf) originalPaths)
    (endpoints : Endpoints originalPaths (fun index =>
      (⟨(image horizontal vertical (vertices leaf index)).x,
        (image horizontal vertical (vertices leaf index)).y⟩ : Pair Rational 1)))
    (opposite : Opposite originalPaths) :
    (ofCoordinateUpperFrom horizontal vertical leaf imaginary upper positive selected bounded
      originalPaths unit realized endpoints opposite).originalPaths = originalPaths := by
  dsimp only [ofCoordinateUpperFrom, ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The negative-coordinate constructor retains the same original canonical box vertices. -/
theorem ofCoordinateUpper_vertices (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper) :
    (ofCoordinateUpper horizontal vertical leaf imaginary upper positive selected bounded).vertices =
      vertices leaf := by
  dsimp only [ofCoordinateUpper, ofCoordinateUpperFrom, ofCoordinateUpperFromCenter, ofCoordinateBounds]

/-- The negative-coordinate constructor retains all six original ordered path occurrences. -/
theorem ofCoordinateUpper_paths (horizontal vertical : Sparse Rational 2) (leaf : Box) (imaginary : Bool)
    (upper : Rational) (positive : 0 < upper)
    (selected : Point.Vector.Pivot.axis (image horizontal vertical (vertices leaf 0)) = imaginary)
    (bounded : ∀ point, leaf.Contains point →
      Point.Vector.Pivot.coordinate imaginary (image horizontal vertical point) ≤ -upper) :
    (ofCoordinateUpper horizontal vertical leaf imaginary upper positive selected bounded).originalPaths =
      paths horizontal vertical (vertices leaf) := by
  dsimp only [ofCoordinateUpper, ofCoordinateUpperFrom, ofCoordinateUpperFromCenter, ofCoordinateBounds]

namespace FilledBoundary

variable {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
  {floor : Rational} (prepared : Grid.Prepared box horizontal vertical horizontalBounds verticalBounds floor)

/-- A retained decomposition keeps its exact same-preparation stored-depth factory. -/
@[expose] def Decomposition : Type :=
  {value : PreparedBoxPartitions.SideDecomposition prepared.actualDepth //
    value = PreparedBoxPartitions.decomposeSides prepared.actualDepth}

/-- A retained side-code bank keeps the same original preparation and exact decomposition parent. -/
@[expose] def Codes (decomposed : Decomposition prepared) : Type :=
  {value : VectorData (List (Fin prepared.leaves.length)) 4 //
    value = Grid.sideIndices prepared decomposed.val}

/-- Every original retained code word is the actual same grid's ordered boundary. -/
theorem codes_boundary (decomposed : Decomposition prepared) (coded : Codes prepared decomposed) (side : Fin 4) :
    coded.val side = Grid.boundaryIndices prepared side :=
  (congrArg (fun bank => bank side) coded.property).trans
    (Grid.sideIndices_original prepared decomposed.val decomposed.property side)

/-- The bounded slot word keeps the actual supplied filling's original boundary owner. -/
@[expose] def SlotBank (filled : Grid.Filled prepared) : Type :=
  VectorData (List (Fin filled.realization.mesh.triangulation.boundary.length)) 4

/-- A retained complete selector keeps the original code and same-filling incidence factory. -/
@[expose] def Slots (proper : box.Proper) (canonical : Grid.CanonicalVertices prepared)
    (filled : Grid.Filled prepared) (decomposed : Decomposition prepared) (coded : Codes prepared decomposed) : Type :=
  {value : SlotBank prepared filled // value = Grid.boundarySlots prepared filled.realization.mesh
    filled.realization.incidence proper canonical coded.val (codes_boundary prepared decomposed coded)}

end FilledBoundary

set_option genInjectivity false in
/-- One original prepared image keeps its coherent filled mesh, ordered boundary selectors and whole-side scans.

This nominal structure retains every nominal preparation, filling,
decomposition, code, slot and whole-polynomial parent. Factory equations
certify the selected boundary data; no turn, winding, period or balance
reading is included in this cache view.
-/
structure FilledBoundary {box : Box} {horizontal vertical : Sparse Rational 2}
    {horizontalBounds verticalBounds : Horner} {floor : Rational}
    (prepared : Grid.Prepared box horizontal vertical horizontalBounds verticalBounds floor)
    (proper : box.Proper) (canonical : Grid.CanonicalVertices prepared) where
  /-- The retained filled grid mesh, paths and comparisons. -/
  filled : Grid.Filled prepared
  /-- The retained dyadic side decomposition at the prepared depth. -/
  decomposed : FilledBoundary.Decomposition prepared
  /-- The retained ordered side-code bank for the decomposition. -/
  coded : FilledBoundary.Codes prepared decomposed
  /-- The retained checked boundary slot selectors for the filling. -/
  slots : FilledBoundary.Slots prepared proper canonical filled decomposed coded
  /-- Read the same original complete whole-side structure from the coherent cached boundary. -/
  whole : Grid.WholeSides horizontal vertical box

namespace FilledBoundary

variable {box : Box} {horizontal vertical : Sparse Rational 2} {horizontalBounds verticalBounds : Horner}
  {floor : Rational} (prepared : Grid.Prepared box horizontal vertical horizontalBounds verticalBounds floor)
  (proper : box.Proper) (canonical : Grid.CanonicalVertices prepared)

/-- Construct only absent stages of the same prepared image's coherent boundary cache.

A complete supplied cache is returned before the stage callbacks are
called. Otherwise each explicit Some branch preserves its original
payload, while None invokes only the existing filling, decomposition,
side-code, checked-slot or whole-side constructor at the selected parents.
-/
def prepare (saved : Option (FilledBoundary prepared proper canonical))
    (fillingSeed : Option (Grid.Filled prepared))
    (decompositionSeed : Option (Decomposition prepared))
    (codeSeed : (decomposed : Decomposition prepared) → Option (Codes prepared decomposed))
    (slotSeed : (filled : Grid.Filled prepared) → (decomposed : Decomposition prepared) →
      (coded : Codes prepared decomposed) → Option (Slots prepared proper canonical filled decomposed coded))
    (wholeSeed : Option (Grid.WholeSides horizontal vertical box))
    (positive : 0 < floor) (uniform : Grid.ImageFloor horizontal vertical box floor) :
    FilledBoundary prepared proper canonical :=
  match saved with
  | some actual => actual
  | none =>
    let filled := match fillingSeed with
      | some actual => actual
      | none => Grid.fill prepared proper
    let decomposed : Decomposition prepared := match decompositionSeed with
      | some actual => actual
      | none => ⟨PreparedBoxPartitions.decomposeSides prepared.actualDepth, rfl⟩
    let coded : Codes prepared decomposed := match codeSeed decomposed with
      | some actual => actual
      | none => ⟨Grid.sideIndices prepared decomposed.val, rfl⟩
    let selected : Slots prepared proper canonical filled decomposed coded :=
      match slotSeed filled decomposed coded with
      | some actual => actual
      | none => ⟨Grid.boundarySlots prepared filled.realization.mesh filled.realization.incidence
          proper canonical coded.val (codes_boundary prepared decomposed coded), rfl⟩
    let whole := match wholeSeed with
      | some actual => actual
      | none => Grid.WholeSides.prepare horizontal vertical box floor positive uniform
    ⟨filled, decomposed, coded, selected, whole⟩

section FactoryEquations

variable
  (fillingSeed : Option (Grid.Filled prepared))
  (decompositionSeed : Option (Decomposition prepared))
  (codeSeed : (decomposed : Decomposition prepared) → Option (Codes prepared decomposed))
  (slotSeed : (filled : Grid.Filled prepared) → (decomposed : Decomposition prepared) →
    (coded : Codes prepared decomposed) → Option (Slots prepared proper canonical filled decomposed coded))
  (wholeSeed : Option (Grid.WholeSides horizontal vertical box))
  (positive : 0 < floor) (uniform : Grid.ImageFloor horizontal vertical box floor)

/-- The supplied coherent structure is the constructor's complete Some branch. -/
private theorem prepare_some_proof (actual : FilledBoundary prepared proper canonical) :
    prepare prepared proper canonical (some actual) fillingSeed decompositionSeed codeSeed slotSeed wholeSeed
      positive uniform = actual := rfl

/-- A supplied complete boundary is returned before any missing-stage callback or constructor. -/
theorem prepare_some (actual : FilledBoundary prepared proper canonical) :
    prepare prepared proper canonical (some actual) fillingSeed decompositionSeed codeSeed slotSeed wholeSeed
      positive uniform = actual :=
  prepare_some_proof prepared proper canonical fillingSeed decompositionSeed codeSeed slotSeed wholeSeed
    positive uniform actual

/-- The missing coherent structure uses the constructor's exact original stage choices. -/
private theorem prepare_none_proof :
    prepare prepared proper canonical none fillingSeed decompositionSeed codeSeed slotSeed wholeSeed
      positive uniform =
      let filled := match fillingSeed with
        | some actual => actual
        | none => Grid.fill prepared proper
      let decomposed : Decomposition prepared := match decompositionSeed with
        | some actual => actual
        | none => ⟨PreparedBoxPartitions.decomposeSides prepared.actualDepth, rfl⟩
      let coded : Codes prepared decomposed := match codeSeed decomposed with
        | some actual => actual
        | none => ⟨Grid.sideIndices prepared decomposed.val, rfl⟩
      let selected : Slots prepared proper canonical filled decomposed coded :=
        match slotSeed filled decomposed coded with
        | some actual => actual
        | none => ⟨Grid.boundarySlots prepared filled.realization.mesh filled.realization.incidence
            proper canonical coded.val (codes_boundary prepared decomposed coded), rfl⟩
      let whole := match wholeSeed with
        | some actual => actual
        | none => Grid.WholeSides.prepare horizontal vertical box floor positive uniform
      ⟨filled, decomposed, coded, selected, whole⟩ := rfl

/-- An absent complete boundary uses the same original selected parents and only their missing stage factories. -/
theorem prepare_none :
    prepare prepared proper canonical none fillingSeed decompositionSeed codeSeed slotSeed wholeSeed
      positive uniform =
      let filled := match fillingSeed with
        | some actual => actual
        | none => Grid.fill prepared proper
      let decomposed : Decomposition prepared := match decompositionSeed with
        | some actual => actual
        | none => ⟨PreparedBoxPartitions.decomposeSides prepared.actualDepth, rfl⟩
      let coded : Codes prepared decomposed := match codeSeed decomposed with
        | some actual => actual
        | none => ⟨Grid.sideIndices prepared decomposed.val, rfl⟩
      let selected : Slots prepared proper canonical filled decomposed coded :=
        match slotSeed filled decomposed coded with
        | some actual => actual
        | none => ⟨Grid.boundarySlots prepared filled.realization.mesh filled.realization.incidence
            proper canonical coded.val (codes_boundary prepared decomposed coded), rfl⟩
      let whole := match wholeSeed with
        | some actual => actual
        | none => Grid.WholeSides.prepare horizontal vertical box floor positive uniform
      ⟨filled, decomposed, coded, selected, whole⟩ :=
  prepare_none_proof prepared proper canonical fillingSeed decompositionSeed codeSeed slotSeed wholeSeed
    positive uniform

end FactoryEquations

/-- The same stored selector certifies every retained ordered boundary occurrence. -/
theorem selected (actual : FilledBoundary prepared proper canonical) (side : Fin 4) :
    List.Forall₂ (fun code slot => actual.filled.realization.incidence.slot
      (Grid.boundaryCorner prepared actual.filled.realization.mesh code side) = .boundary slot)
      (actual.coded.val side) (VectorData.get actual.slots.val side) := by
  have original := Grid.boundarySlots_retained prepared actual.filled.realization.mesh
    actual.filled.realization.incidence proper canonical actual.coded.val
    (codes_boundary prepared actual.decomposed actual.coded) side
  have same := congrArg (fun bank : SlotBank prepared actual.filled => VectorData.get bank side)
    actual.slots.property
  exact Eq.ndrec (motive := fun values => List.Forall₂ (fun code slot =>
    actual.filled.realization.incidence.slot
      (Grid.boundaryCorner prepared actual.filled.realization.mesh code side) = .boundary slot)
      (actual.coded.val side) values) original same.symm

end FilledBoundary

/-- Nonempty original sparse coordinates give two normalized tables in the same opaque grid segment.

The readback consumes the actual retained sparse term banks and the
original endpoint substitution. The segment and dense-substitution
builders remain opaque; neither coordinate table is recomputed.
-/
theorem segment_normalized_of_nonempty (horizontal vertical : Sparse Rational 2) (first last : Canonical)
    (horizontalNonempty : horizontal.terms ≠ []) (verticalNonempty : vertical.terms ≠ []) :
    (segment horizontal vertical first last).realPart.normalize = (segment horizontal vertical first last).realPart ∧
    (segment horizontal vertical first last).imagPart.normalize =
      (segment horizontal vertical first last).imagPart := by
  exact ⟨Sparse.toDense_normalize_of_nonempty horizontal _ horizontalNonempty,
    Sparse.toDense_normalize_of_nonempty vertical _ verticalNonempty⟩

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid

public section

namespace Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational
open Purelib.Polynomial.Dense.Basic (DensePolynomial)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data renaming Vector → VectorData

/-- The actual horizontal dense restriction reads its same original sparse coefficient table. -/
private theorem horizontal_dense_value (table : Sparse Rational 2) (fixed time : Rational) :
    (Dense.toDense (Sparse.horizontal fixed table)).eval time =
      table.eval (Point.environment (⟨time, fixed⟩ : Point Rational)) := by
  rewrite [Dense.eval]
  have actual := congrArg Basic.re (Sparse.horizontal_eval fixed time table)
  change (GaussianEvaluation.eval (Sparse.horizontal fixed table)
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The same dense horizontal restriction retains its genuine original coordinate derivative. -/
private theorem horizontal_dense_partial (table : Sparse Rational 2) (fixed time : Rational) :
    (Dense.Derivative.derivative (Dense.toDense (Sparse.horizontal fixed table))).eval time =
      (table.derivative 0).eval (Point.environment (⟨time, fixed⟩ : Point Rational)) := by
  rewrite [Dense.derivative_eval]
  have actual := congrArg Basic.re (Sparse.horizontal_derivative_eval fixed time table)
  change (GaussianEvaluation.eval
    (Derivative.derivative (Sparse.horizontal fixed table))
      (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The actual vertical dense restriction reads its same original sparse coefficient table. -/
private theorem vertical_dense_value (table : Sparse Rational 2) (fixed time : Rational) :
    (Dense.toDense (Sparse.vertical fixed table)).eval time =
      table.eval (Point.environment (⟨fixed, time⟩ : Point Rational)) := by
  rewrite [Dense.eval]
  have actual := congrArg Basic.re (Sparse.vertical_eval fixed time table)
  change (GaussianEvaluation.eval (Sparse.vertical fixed table)
    (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The same dense vertical restriction retains its genuine original coordinate derivative. -/
private theorem vertical_dense_partial (table : Sparse Rational 2) (fixed time : Rational) :
    (Dense.Derivative.derivative (Dense.toDense (Sparse.vertical fixed table))).eval time =
      (table.derivative 1).eval (Point.environment (⟨fixed, time⟩ : Point Rational)) := by
  rewrite [Dense.derivative_eval]
  have actual := congrArg Basic.re (Sparse.vertical_derivative_eval fixed time table)
  change (GaussianEvaluation.eval
    (Derivative.derivative (Sparse.vertical fixed table))
      (RationalEmbedding.ComplexLog.scalar time)).re = _ at actual
  rewrite [GaussianEvaluation.eval_scalar] at actual
  exact actual

/-- The original horizontal polynomial image segment has its actual signed angular differential.

The supplied original edge and derivative bank remain the same operands.
Genuine sparse restrictions and formal derivatives derive the affine
speed, including negative or zero width. Nonzero evidence is needed only
at the actual selected point; no scan, replacement curve or isometry is
constructed and no domain evidence is extrapolated.
-/
theorem segment_horizontal_turning (horizontal vertical : Sparse Rational 2)
    (origin finish fixed : Rational) (edge : PolynomialEdge)
    (original : edge = segment horizontal vertical ⟨origin, fixed⟩ ⟨finish, fixed⟩)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = edge.derivatives)
    (parameter : Rational) (positive : 0 < parameter) (time : Rational)
    (nonzero : value edge parameter time ≠ 0) :
    turning edge partials parameter time = (finish - origin) *
      Differential.eta
        (⟨horizontal.eval (Point.environment (⟨origin + (finish - origin) * time, fixed⟩ : Point Rational)),
          vertical.eval (Point.environment (⟨origin + (finish - origin) * time, fixed⟩ : Point Rational))⟩ :
          Pair Rational parameter)
        ⟨(horizontal.derivative 0).eval (
          Point.environment (⟨origin + (finish - origin) * time, fixed⟩ : Point Rational)),
          (vertical.derivative 0).eval (
          Point.environment (⟨origin + (finish - origin) * time, fixed⟩ : Point Rational))⟩ := by
  let restriction : PolynomialEdge :=
    ⟨Dense.toDense (Sparse.horizontal fixed horizontal),
      Dense.toDense (Sparse.horizontal fixed vertical), 0, 1⟩
  have restrictionValue (amount : Rational) : value restriction parameter amount =
      (⟨horizontal.eval (Point.environment (⟨amount, fixed⟩ : Point Rational)),
        vertical.eval (Point.environment (⟨amount, fixed⟩ : Point Rational))⟩ :
          Pair Rational parameter) := by
    apply Pair.ext <;> exact horizontal_dense_value _ _ _
  have actualValue (amount : Rational) : value edge parameter amount =
      value restriction parameter (origin + (finish - origin) * amount) := by
    have actual := (congrArg (fun path : PolynomialEdge => value path 1 amount) original).trans
      (segment_value horizontal vertical ⟨origin, fixed⟩ ⟨finish, fixed⟩ amount)
    have coordinates : Affine.line (⟨origin, fixed⟩ : Canonical) (⟨finish, fixed⟩ - ⟨origin, fixed⟩) amount =
        (⟨origin + (finish - origin) * amount, fixed⟩ : Canonical) := by
      apply Basic.ext
      · change origin + (amount * (finish - origin) - 0 * (fixed - fixed)) = origin + (finish - origin) * amount
        ring1
      · change fixed + (amount * (fixed - fixed) + 0 * (finish - origin)) = fixed
        ring1
    rewrite [coordinates] at actual
    rewrite [restrictionValue]
    apply Pair.ext
    · exact congrArg (fun pair : Pair Rational 1 => pair.re) actual
    · exact congrArg (fun pair : Pair Rational 1 => pair.im) actual
  have sourceNonzero : value restriction parameter (origin + (finish - origin) * time) ≠ 0 := by
    intro zero
    exact nonzero ((actualValue time).trans zero)
  have cross (amount : Rational) (_lower : 0 < amount) (_upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount) (value edge parameter amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (value restriction parameter (origin + (finish - origin) * amount)) :=
    congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)) (actualValue amount)
  have actual := turning_affine_of_cross_scaled_values restriction edge
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) restriction.derivatives partials rfl partialsOriginal
    parameter positive origin (finish - origin) 0 1 (by decide) cross time sourceNonzero nonzero
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  apply actual.trans
  apply congrArg (fun scalar : Rational => (finish - origin) * scalar)
  dsimp only [turning]
  rewrite [PolynomialEdge.tangent_readback restriction restriction.derivatives rfl, restrictionValue]
  apply congrArg (Differential.eta _)
  apply Pair.ext <;> exact horizontal_dense_partial _ _ _

/-- The original vertical polynomial image segment has its actual signed angular differential.

The supplied original edge and derivative bank remain the same operands.
Genuine sparse restrictions and formal derivatives derive the affine
speed, including negative or zero width. Nonzero evidence is needed only
at the actual selected point; no scan, replacement curve or isometry is
constructed and no domain evidence is extrapolated.
-/
theorem segment_vertical_turning (horizontal vertical : Sparse Rational 2)
    (origin finish fixed : Rational) (edge : PolynomialEdge)
    (original : edge = segment horizontal vertical ⟨fixed, origin⟩ ⟨fixed, finish⟩)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = edge.derivatives)
    (parameter : Rational) (positive : 0 < parameter) (time : Rational)
    (nonzero : value edge parameter time ≠ 0) :
    turning edge partials parameter time = (finish - origin) *
      Differential.eta
        (⟨horizontal.eval (Point.environment (⟨fixed, origin + (finish - origin) * time⟩ : Point Rational)),
          vertical.eval (Point.environment (⟨fixed, origin + (finish - origin) * time⟩ : Point Rational))⟩ :
          Pair Rational parameter)
        ⟨(horizontal.derivative 1).eval (
          Point.environment (⟨fixed, origin + (finish - origin) * time⟩ : Point Rational)),
          (vertical.derivative 1).eval (
          Point.environment (⟨fixed, origin + (finish - origin) * time⟩ : Point Rational))⟩ := by
  let restriction : PolynomialEdge :=
    ⟨Dense.toDense (Sparse.vertical fixed horizontal),
      Dense.toDense (Sparse.vertical fixed vertical), 0, 1⟩
  have restrictionValue (amount : Rational) : value restriction parameter amount =
      (⟨horizontal.eval (Point.environment (⟨fixed, amount⟩ : Point Rational)),
        vertical.eval (Point.environment (⟨fixed, amount⟩ : Point Rational))⟩ :
          Pair Rational parameter) := by
    apply Pair.ext <;> exact vertical_dense_value _ _ _
  have actualValue (amount : Rational) : value edge parameter amount =
      value restriction parameter (origin + (finish - origin) * amount) := by
    have actual := (congrArg (fun path : PolynomialEdge => value path 1 amount) original).trans
      (segment_value horizontal vertical ⟨fixed, origin⟩ ⟨fixed, finish⟩ amount)
    have coordinates : Affine.line (⟨fixed, origin⟩ : Canonical) (⟨fixed, finish⟩ - ⟨fixed, origin⟩) amount =
        (⟨fixed, origin + (finish - origin) * amount⟩ : Canonical) := by
      apply Basic.ext
      · change fixed + (amount * (fixed - fixed) - 0 * (finish - origin)) = fixed
        ring1
      · change origin + (amount * (finish - origin) + 0 * (fixed - fixed)) = origin + (finish - origin) * amount
        ring1
    rewrite [coordinates] at actual
    rewrite [restrictionValue]
    apply Pair.ext
    · exact congrArg (fun pair : Pair Rational 1 => pair.re) actual
    · exact congrArg (fun pair : Pair Rational 1 => pair.im) actual
  have sourceNonzero : value restriction parameter (origin + (finish - origin) * time) ≠ 0 := by
    intro zero
    exact nonzero ((actualValue time).trans zero)
  have cross (amount : Rational) (_lower : 0 < amount) (_upper : amount < 1) :
      Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount) (value edge parameter amount) =
        Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)
          (value restriction parameter (origin + (finish - origin) * amount)) :=
    congrArg (Pair.scale ((DensePolynomial.constant (1 : Rational)).eval amount)) (actualValue amount)
  have actual := turning_affine_of_cross_scaled_values restriction edge
    (DensePolynomial.constant 1) (DensePolynomial.constant 1) restriction.derivatives partials rfl partialsOriginal
    parameter positive origin (finish - origin) 0 1 (by decide) cross time sourceNonzero nonzero
    (by rewrite [DensePolynomial.eval_constant]; decide) (by rewrite [DensePolynomial.eval_constant]; decide)
  apply actual.trans
  apply congrArg (fun scalar : Rational => (finish - origin) * scalar)
  dsimp only [turning]
  rewrite [PolynomialEdge.tangent_readback restriction restriction.derivatives rfl, restrictionValue]
  apply congrArg (Differential.eta _)
  apply Pair.ext <;> exact vertical_dense_partial _ _ _

open Purelib.Polynomial.Dense.Rational

/-- The original affine coefficient pair has its supplied signed formal speed. -/
private theorem segment_coordinate_derivative (origin slope time : Rational) :
    (Dense.Derivative.derivative (Substitution.Affine.linear origin slope)).eval time = slope := by
  rewrite [Purelib.Polynomial.Dense.Derivative.eval_derivative]
  change ((0 : Rational) * time + 0) * time + (0 * time + slope) = slope
  ring1

/-- The same original dense restriction reads both genuine sparse directional partials. -/
private theorem segment_polynomial_derivative (table : Sparse Rational 2) (first last : Canonical) (time : Rational) :
    (Dense.Derivative.derivative (table.toDense
      ((.cons (Substitution.Affine.linear first.re (last.re - first.re))
        (.cons (Substitution.Affine.linear first.im (last.im - first.im)) .nil)) :
          VectorData (DensePolynomial Rational) 2))).eval time =
      (table.derivative 0).eval (Point.environment
        (⟨(Affine.line first (last - first) time).re, (Affine.line first (last - first) time).im⟩ : Point Rational)) *
          (last.re - first.re) +
        (table.derivative 1).eval (Point.environment
          (⟨(Affine.line first (last - first) time).re, (Affine.line first (last - first) time).im⟩ : Point Rational)) *
            (last.im - first.im) := by
  rewrite [Sparse.toDense_derivative]
  change _ * (Dense.Derivative.derivative
    (Substitution.Affine.linear first.re (last.re - first.re))).eval time +
      _ * (Dense.Derivative.derivative
        (Substitution.Affine.linear first.im (last.im - first.im))).eval time = _
  rewrite [segment_coordinate_derivative, segment_coordinate_derivative]
  apply congrArg₂ (fun horizontalReading verticalReading : Rational =>
    horizontalReading * (last.re - first.re) + verticalReading * (last.im - first.im))
  · exact Sparse.eval_congr _ _ _ (fun index => segment_coordinates first last time index)
  · exact Sparse.eval_congr _ _ _ (fun index => segment_coordinates first last time index)

/-- A retained original polynomial image segment has the actual signed affine directional tangent.

The original edge and supplied derivative bank remain the operands. The
formal dense substitution chain rule reads both coordinate partials on
the same affine point, with neither a preparation nor a domain extrapolation.
-/
theorem segment_tangent (horizontal vertical : Sparse Rational 2) (first last : Canonical)
    (edge : PolynomialEdge) (original : edge = segment horizontal vertical first last)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = edge.derivatives)
    (parameter time : Rational) :
    let point := Affine.line first (last - first) time
    PolynomialEdge.tangent partials parameter time =
      (⟨(horizontal.derivative 0).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) *
          (last.re - first.re) +
        (horizontal.derivative 1).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) *
          (last.im - first.im),
        (vertical.derivative 0).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) *
          (last.re - first.re) +
        (vertical.derivative 1).eval (Point.environment (⟨point.re, point.im⟩ : Point Rational)) *
          (last.im - first.im)⟩ : Pair Rational parameter) := by
  rewrite [PolynomialEdge.tangent_readback edge partials partialsOriginal, original]
  apply Pair.ext
  · exact segment_polynomial_derivative horizontal first last time
  · exact segment_polynomial_derivative vertical first last time

open Purelib.Data.Rat
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- The same square-cleared polynomial segment has the genuine quotient directional turning coefficient.

The original quotient tables, square clearing and supplied dense partials
retain their actual owners. Their formal product and affine chain jets
cancel only the radial clearing variation on the original defined domains.
-/
theorem segment_square_turning {coordinates : Fin 2 → RationalFunction 2}
    (source : Source coordinates) (columns : VectorData (Sparse Rational 2) 2)
    (columnsOriginal : columns = source.squareCoordinates) (first last : Canonical)
    (edge : PolynomialEdge) (edgeOriginal : edge = segment (columns.get 0) (columns.get 1) first last)
    (partials : VectorData (DensePolynomial Rational) 2) (partialsOriginal : partials = edge.derivatives)
    (time : Rational) (point : Point Rational)
    (pointOriginal : point =
      ⟨(Affine.line first (last - first) time).re, (Affine.line first (last - first) time).im⟩)
    (defined : source.Defined (Point.environment point))
    (nonzero : (⟨(coordinates 0).eval (Point.environment point),
      (coordinates 1).eval (Point.environment point)⟩ : Pair Rational 1) ≠ 0) :
    turning edge partials 1 time =
      Differential.eta
        (⟨(coordinates 0).eval (Point.environment point),
          (coordinates 1).eval (Point.environment point)⟩ : Pair Rational 1)
        ⟨((coordinates 0).derivative 0).eval (Point.environment point) * (last.re - first.re) +
          ((coordinates 0).derivative 1).eval (Point.environment point) * (last.im - first.im),
          ((coordinates 1).derivative 0).eval (Point.environment point) * (last.re - first.re) +
          ((coordinates 1).derivative 1).eval (Point.environment point) * (last.im - first.im)⟩ := by
  cases pointOriginal
  let environment := Point.environment
    (⟨(Affine.line first (last - first) time).re, (Affine.line first (last - first) time).im⟩ : Point Rational)
  let position : Pair Rational 1 := ⟨(coordinates 0).eval environment, (coordinates 1).eval environment⟩
  let tangent : Pair Rational 1 :=
    ⟨((coordinates 0).derivative 0).eval environment * (last.re - first.re) +
      ((coordinates 0).derivative 1).eval environment * (last.im - first.im),
      ((coordinates 1).derivative 0).eval environment * (last.re - first.re) +
      ((coordinates 1).derivative 1).eval environment * (last.im - first.im)⟩
  let clearing := source.denominator.eval environment
  let variation := 2 * clearing *
    ((source.denominator.derivative 0).eval environment * (last.re - first.re) +
      (source.denominator.derivative 1).eval environment * (last.im - first.im))
  have value : value edge 1 time = Pair.scale (clearing ^ 2) position := by
    have actual := (congrArg (fun retained : PolynomialEdge => value retained 1 time) edgeOriginal).trans
      (segment_value (columns.get 0) (columns.get 1) first last time)
    rewrite [columnsOriginal] at actual
    apply actual.trans
    apply Pair.ext
    · exact source.squareCoordinates_zero environment defined
    · exact source.squareCoordinates_one environment defined
  have derivative : PolynomialEdge.tangent partials 1 time =
      Pair.scale (clearing ^ 2) tangent + Pair.scale variation position := by
    have actual := segment_tangent (columns.get 0) (columns.get 1) first last edge edgeOriginal
      partials partialsOriginal 1 time
    rewrite [columnsOriginal] at actual
    apply actual.trans
    apply Pair.ext
    · change _ = clearing ^ 2 * tangent.re + variation * position.re
      rewrite [source.squareCoordinates_partial environment defined 0 0,
        source.squareCoordinates_partial environment defined 0 1]
      dsimp only [clearing, tangent, variation, position]
      ring1
    · change _ = clearing ^ 2 * tangent.im + variation * position.im
      rewrite [source.squareCoordinates_partial environment defined 1 0,
        source.squareCoordinates_partial environment defined 1 1]
      dsimp only [clearing, tangent, variation, position]
      ring1
  have clearingNonzero : clearing ≠ 0 := (source.defined_iff environment).mp defined
  have squareNonzero : clearing ^ 2 ≠ 0 := by
    rewrite [show clearing ^ 2 = clearing * clearing by ring1]
    exact Fraction.Field.mul_ne_zero_direct clearingNonzero clearingNonzero
  dsimp only [turning]
  rewrite [value, derivative]
  exact Differential.scale_radial (by decide : (0 : Rational) < 1)
    position tangent nonzero (clearing ^ 2) variation squareNonzero

end Purelib.Geometry.Rational.Plane.Turn.Path.Filling.Grid
