module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.BoundaryResidualCompletion
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Partition
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.List.Map
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability
import Purelib.Tactic.Ring

/-! # Paid signed comparison of independently tagged graph partitions -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_sub sumFin_succ sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_nonnegative le_maximum)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_map_eq_sumFin)
open Purelib.Data.List.Map (length_map map_id)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_mul_direct abs_sq_direct)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles.BoxRefinement
open RectangleCover (TriangleScan)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Boundary.Subedge

variable {equation : Sparse Rational 3} {firstBox lastBox : Box} {firstAxis lastAxis : Fin 3}
  {first : Patch equation firstBox firstAxis} {last : Patch equation lastBox lastAxis}
  {ranges : DerivativeRanges equation firstBox} {targetRanges : DerivativeRanges equation lastBox}
  {residual : Rational}

/-- Convert the original spatial coefficient and an ambient radius to a normalized rational allowance. -/
@[expose] public def spatialAllowance {jet : PolynomialJet targetRanges}
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (radius : Rational) : Rational :=
  max 1 variation.spatial * radius / grid.fullTurnDenominator

/-- The explicit rational allowance pays the original squared spatial budget. -/
public theorem spatialAllowance_paid {jet : PolynomialJet targetRanges}
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (radius : Rational) (nonnegative : 0 ≤ radius) :
    0 ≤ spatialAllowance variation grid radius ∧
      variation.spatial * radius ^ 2 ≤ (grid.fullTurnDenominator * spatialAllowance variation grid radius) ^ 2 := by
  let a := max 1 variation.spatial
  have positive : 0 < grid.fullTurnDenominator :=
    (by decide +kernel : (0 : Rational) < 4).trans_le grid.four_le_fullTurnDenominator
  have aNonnegative : 0 ≤ a := (by decide +kernel : (0 : Rational) ≤ 1).trans (Basic.le_max_left _ _)
  have clear : grid.fullTurnDenominator * spatialAllowance variation grid radius = a * radius := by
    unfold spatialAllowance
    rw [mul_comm, Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
  have rate : variation.spatial ≤ a ^ 2 := calc
    _ ≤ a := Basic.le_max_right _ _
    _ = a * 1 := (mul_one _).symm
    _ ≤ a * a := Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.le_max_left _ _) aNonnegative
    _ = _ := by ring1
  constructor
  · exact Field.div_nonneg_direct (Arithmetic.mul_nonneg_direct aNonnegative nonnegative) positive.le
  · rw [clear, Fraction.Field.mul_pow_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct rate (Arithmetic.sq_nonneg_direct radius)

/-- The actual ambient discrepancy computes the retag allowance for its two exact retained points. -/
@[expose] public def retagAllowance {jet : PolynomialJet targetRanges}
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (firstPoint lastPoint : Fin 3 → Rational) : Rational :=
  spatialAllowance variation grid (maximum (fun axis => Fraction.abs (firstPoint axis - lastPoint axis)))

/-- The original normalized target coefficient is Lipschitz with the same computed rational allowance. -/
public theorem orientedFullTurnAt_abs_sub_le_retagAllowance (chart : Patch equation lastBox lastAxis)
    {jet : PolynomialJet targetRanges} (variation : PolynomialJet.PeriodVariation jet lastAxis)
    (grid : QuarterPeriod.Quadrature) {firstPoint lastPoint : Fin 3 → Rational}
    (firstInside : lastBox.Contains firstPoint) (lastInside : lastBox.Contains lastPoint) :
    Fraction.abs (chart.orientedFullTurnAt jet grid firstPoint - chart.orientedFullTurnAt jet grid lastPoint) ≤
      retagAllowance variation grid firstPoint lastPoint := by
  let radius := maximum (fun axis => Fraction.abs (firstPoint axis - lastPoint axis))
  have paid := spatialAllowance_paid variation grid radius (maximum_nonnegative _)
  apply chart.orientedFullTurnAt_abs_sub_le jet variation grid firstInside lastInside
    (Arithmetic.sq_nonneg_direct radius) paid.1 _ paid.2
  intro axis
  rw [← abs_sq_direct]
  exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _) (le_maximum _ axis) 2

/-- A constant tag weights the exact ordered signed areas of the same original triangles. -/
private theorem coordinateSum_area_mul {Item : Type} (face : Item → CoordinateTriangle) (value : Rational) :
    ∀ items : List Item, coordinateSum (items.map fun item => triangleArea (face item) * value) =
      CoordinateFan.areaSum (items.map face) * value
  | [] => by
    change (0 : Rational) = 0 * value
    exact (zero_mul _).symm
  | head :: tail => by
    change triangleArea (face head) * value +
      coordinateSum (tail.map fun item => triangleArea (face item) * value) = _
    rw [coordinateSum_area_mul face value tail]
    change _ = (triangleArea (face head) + CoordinateFan.areaSum (tail.map face)) * value
    ring1

/-- Read the same weighted occurrences through the geometry map used for the retained residue. -/
private theorem coordinateSum_mappedArea {Item : Type} (face : Item → CoordinateTriangle)
    (value : Item → Rational) (items : List Item) :
    coordinateSum (items.map fun item => triangleArea (face item) * value item) =
      sumFin (fun index : Fin (items.map face).length =>
        triangleArea ((items.map face).get index) * value (items.get (Fin.cast (length_map face items) index))) := by
  induction items with
  | nil => rfl
  | cons head tail ih =>
    rw [sumFin_succ]
    change triangleArea (face head) * value head + coordinateSum (tail.map _) =
      triangleArea (face head) * value head + sumFin (fun index : Fin (tail.map face).length =>
        triangleArea ((tail.map face).get index) * value (tail.get (Fin.cast (length_map face tail) index)))
    rw [ih]

/-- The actual refinement used by the target scanner preserves its original parent's signed area. -/
private theorem scan_area {count : Nat} {owners : Fin count → CoordinateTriangle} {triangle : CoordinateTriangle}
    (scan : TriangleScan owners triangle) :
    CoordinateFan.areaSum scan.work.leaves = triangleArea triangle := by
  have initial : Refinement triangle ([] ++ [triangle] ++ []) := .original
  have refined : Refinement triangle scan.work.leaves := by
    simpa only [List.nil_append, List.append_nil] using scan.work.refine [] [] initial
  exact refined.area

namespace Boundary.Subedge

variable {sourceCount stripCount faceCount : Nat}
  {triangles : Fin stripCount → Triangle} {sides : Fin stripCount → Fin 3}
  {edges : ∀ i, Subedge first (triangles i) (sides i)}
  {bounds : ∀ i, Bound (edges i) ranges residual} {projected : Fin sourceCount → CoordinateTriangle}
  {faces : Fin faceCount → CoordinateTriangle}
  {scans : ∀ i, TriangleScan (placementFaces projected bounds last) (faces i)}
  {jet : PolynomialJet targetRanges}

/-- Each original target tag retains its entire signed area under the actual checked atom regrouping. -/
public theorem assigned_readings_eq_target
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete) (values : Fin faceCount → Rational) :
    let read := fun atom : ((i : Fin faceCount) × Fin (scans i).work.leaves.length) =>
      triangleArea ((scans atom.1).work.leaves.get atom.2) * values atom.1
    sumFin (fun source => coordinateSum ((sourceOccurrences scans complete source).map read)) +
      sumFin (fun strip => coordinateSum ((residueOccurrences scans complete strip).map read)) =
        sumFin (fun i => triangleArea (faces i) * values i) := by
  dsimp only
  rw [sum_assigned_readings scans complete]
  apply sumFin_congr
  intro i
  let leaves := (scans i).work.leaves
  have equal := coordinateSum_area_mul id (values i) leaves
  rw [map_id, scan_area (scans i), coordinateSum_map_eq_sumFin] at equal
  exact equal

/-- Pay target tag movement only on the actual retained weights assigned to this source face. -/
public def sourceRetagCost
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceTags : Fin sourceCount → Fin 3 → Rational) (targetTags : Fin faceCount → Fin 3 → Rational)
    (source : Fin sourceCount) : Rational :=
  coordinateSum ((sourceOccurrences scans complete source).map fun atom =>
    Fraction.abs (triangleArea ((scans atom.1).work.leaves.get atom.2)) *
      retagAllowance variation grid (targetTags atom.1) (sourceTags source))

/-- Retag the actual assigned target weights and pay the retained strip residues.

The projected source weights are exactly the signed areas of the
actual assigned target atoms. This permits comparison of just the
assigned source mass when there is an independently retained source
complement. Original target tags are carried through their actual
cut children and only the assigned weights are retagged.
-/
public theorem abs_assignedReading_sub_le
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (sourceWeights : Fin sourceCount → Rational)
    (sourceMatched : ∀ source, sourceWeights source = CoordinateFan.areaSum
      ((sourceOccurrences scans complete source).map fun atom => (scans atom.1).work.leaves.get atom.2))
    (trials : ∀ strip, Bound.Completion (bounds strip) last (residueFaces scans complete strip))
    (matched : ∀ strip, (trials strip).boundary.residual = [])
    (oriented : ∀ strip atom, (trials strip).OrientedAt atom)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceTags : Fin sourceCount → Fin 3 → Rational) (targetTags : Fin faceCount → Fin 3 → Rational)
    (sourceInside : ∀ source, lastBox.Contains (sourceTags source))
    (targetInside : ∀ i, lastBox.Contains (targetTags i)) :
    let targetValue := fun i => last.orientedFullTurnAt jet grid (targetTags i)
    let sourceValue := fun i => last.orientedFullTurnAt jet grid (sourceTags i)
    let cost := sourceRetagCost complete variation grid sourceTags targetTags
    Fraction.abs (sumFin (fun i => triangleArea (faces i) * targetValue i) -
      sumFin (fun i => sourceWeights i * sourceValue i)) ≤
      sumFin cost + sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange jet grid).val.magnitude := by
  intro targetValue sourceValue cost
  let atomFace := fun atom : ((i : Fin faceCount) × Fin (scans i).work.leaves.length) =>
    (scans atom.1).work.leaves.get atom.2
  let read := fun atom => triangleArea (atomFace atom) * targetValue atom.1
  let common := fun source => coordinateSum ((sourceOccurrences scans complete source).map read)
  let remainder := fun strip => coordinateSum ((residueOccurrences scans complete strip).map read)
  let projectedTerm := fun i => sourceWeights i * sourceValue i
  let ceiling := (last.curvatureRange jet grid).val.magnitude
  have whole : sumFin common + sumFin remainder = sumFin (fun i => triangleArea (faces i) * targetValue i) :=
    assigned_readings_eq_target complete targetValue
  have paired (source : Fin sourceCount) : Fraction.abs (common source - projectedTerm source) ≤ cost source := by
    let pieces := sourceOccurrences scans complete source
    have baseline := coordinateSum_area_mul atomFace (sourceValue source) pieces
    rw [← sourceMatched source] at baseline
    change Fraction.abs (coordinateSum (pieces.map read) - sourceWeights source * sourceValue source) ≤ _
    rw [← baseline, coordinateSum_map_eq_sumFin, coordinateSum_map_eq_sumFin, ← sumFin_sub]
    change _ ≤ coordinateSum (pieces.map _)
    rw [coordinateSum_map_eq_sumFin]
    apply (abs_sumFin_le _).trans
    apply sumFin_le
    intro index
    let atom := pieces[index.val]'index.isLt
    let weight := triangleArea (atomFace atom)
    change Fraction.abs (weight * targetValue atom.1 - weight * sourceValue source) ≤ _
    rw [show weight * targetValue atom.1 - weight * sourceValue source =
      weight * (targetValue atom.1 - sourceValue source) by ring1, abs_mul_direct]
    exact Arithmetic.mul_le_mul_of_nonneg_left_direct
      (last.orientedFullTurnAt_abs_sub_le_retagAllowance variation grid
        (targetInside atom.1) (sourceInside source)) (Arithmetic.abs_nonneg_direct weight)
  have boundary (strip : Fin stripCount) : Fraction.abs (remainder strip) ≤ (bounds strip).area last * ceiling := by
    let pieces := residueOccurrences scans complete strip
    let debt := residueFaces scans complete strip
    have count : debt.length = pieces.length := length_map atomFace pieces
    let tags (i : Fin debt.length) := targetTags (pieces.get (Fin.cast count i)).1
    have paid := (trials strip).debt_reading_le (matched strip) (oriented strip) jet grid tags
      (fun i => targetInside (pieces.get (Fin.cast count i)).1)
    apply (le_of_eq ?_).trans paid
    apply congrArg Fraction.abs
    exact coordinateSum_mappedArea atomFace (fun atom => targetValue atom.1) pieces
  have gap := (abs_sumFin_le _).trans (sumFin_le paired)
  have omitted := (abs_sumFin_le _).trans (sumFin_le boundary)
  rw [sumFin_mul_right] at omitted
  change Fraction.abs (sumFin (fun i => triangleArea (faces i) * targetValue i) - sumFin projectedTerm) ≤ _
  rw [← whole, show sumFin common + sumFin remainder - sumFin projectedTerm =
    (sumFin common - sumFin projectedTerm) + sumFin remainder by ring1]
  refine (abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct ?_ omitted)
  rw [← sumFin_sub]
  exact gap

/-- Retag all assigned child areas when each complete original projected source face matches. -/
public theorem abs_independentReading_sub_le
    (complete : ∀ i atom, ((scans i).placements.get atom).Complete)
    (sourceMatched : ∀ source, (inspectProjectedSource scans complete source).residual = [])
    (trials : ∀ strip, Bound.Completion (bounds strip) last (residueFaces scans complete strip))
    (matched : ∀ strip, (trials strip).boundary.residual = [])
    (oriented : ∀ strip atom, (trials strip).OrientedAt atom)
    (variation : PolynomialJet.PeriodVariation jet lastAxis) (grid : QuarterPeriod.Quadrature)
    (sourceTags : Fin sourceCount → Fin 3 → Rational) (targetTags : Fin faceCount → Fin 3 → Rational)
    (sourceInside : ∀ source, lastBox.Contains (sourceTags source))
    (targetInside : ∀ i, lastBox.Contains (targetTags i)) :
    let targetValue := fun i => last.orientedFullTurnAt jet grid (targetTags i)
    let sourceValue := fun i => last.orientedFullTurnAt jet grid (sourceTags i)
    let cost := sourceRetagCost complete variation grid sourceTags targetTags
    Fraction.abs (sumFin (fun i => triangleArea (faces i) * targetValue i) -
      sumFin (fun i => triangleArea (projected i) * sourceValue i)) ≤
      sumFin cost + sumFin (fun strip => (bounds strip).area last) * (last.curvatureRange jet grid).val.magnitude := by
  apply abs_assignedReading_sub_le complete (fun source => triangleArea (projected source)) ?_
    trials matched oriented variation grid sourceTags targetTags sourceInside targetInside
  intro source
  have signed := (inspectProjectedSource scans complete source).area_eq (sourceMatched source)
  change triangleArea (projected source) + 0 = _ at signed
  rw [add_zero] at signed
  exact signed

end Boundary.Subedge

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
