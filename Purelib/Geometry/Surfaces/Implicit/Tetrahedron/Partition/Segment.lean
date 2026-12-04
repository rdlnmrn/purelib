module

public import Purelib.Geometry.Space.Box.Partition.Segment
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.SharedFace
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.List.Minimum
import Purelib.Geometry.Space.Tetrahedron.Fiber.Edge
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Stability
import Purelib.Tactic.Ring

/-!
# Projection from the original tetrahedra along a clipped segment

The containing cell of each piece comes from the exact finite segment
split. A near-zero point selects the original admitted fiber in that
cell. All choices at a common clock read the same projected position.
-/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Bounds.Abs (abs_of_nonnegative abs_of_nonpositive abs_pos_direct)
open Fraction (Rational)
open Fraction.Order
open List.Maximum (nonnegativeMaximum nonnegativeMaximum_nonneg le_nonnegativeMaximum_of_mem)
open List.Minimum (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (SegmentPiece)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open TetrahedronInspection (VertexReadings MixedAttempt Inspection)

variable {box : Box} {partition : box.Partition} {equation : Sparse Rational 3}
  {first last : Fin 3 → Rational} {cell : ClockCell}

/-- Locate a near-zero segment point in the exact original tetrahedron of a retained piece.

The result identifies both original indices. The actual segment
coordinates and the original sampled terms determine the admitted
fiber, including the two closed endpoints of the piece.
-/
public def locateOnPiece (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (piece : SegmentPiece partition first last cell) (time : Rational)
    (lower : cell.lower ≤ time) (upper : time ≤ cell.upper)
    (small : Fraction.abs (equation.eval (Box.segmentPoint first last time)) < clearance.margin) :
    { located : FiberLocation volume (Box.segmentPoint first last time) //
      located.leaf = divNat piece.cell ∧ located.tetrahedron.index = modNat piece.cell } := by
  let original := piece.locate proper time lower upper
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let child := partition.leaves.get leaf
  let point : child.TetrahedronLocation (Box.segmentPoint first last time) :=
    ⟨index, original.val.barycentric,
      (congrArg (fun vertexOrder => original.val.barycentric.position (child.tetrahedronVertices vertexOrder))
        original.property).symm.trans original.val.readback⟩
  let inspected := (volume.get leaf).get index
  have smallCell : Fraction.abs (spatialEval equation
      (point.barycentric.position (child.tetrahedronVertices index))) <
      inspected.clearance := by
    rw [point.readback, spatialEval_coordinates]
    exact small.trans_le (clearance.le_cell leaf index)
  exact ⟨⟨leaf, point, inspected.locateCrossing (ready leaf index) point.barycentric smallCell⟩, rfl, rfl⟩

namespace FiberLocation

variable {volume : SectionVolume equation partition} {point : Fin 3 → Rational}

/-- The projected point in the coordinate system of the original owning tetrahedron. -/
public abbrev projectedPosition (located : FiberLocation volume point) : Vector3 Rational :=
  located.linearPoint.val.position ((partition.leaves.get located.leaf).tetrahedronVertices located.tetrahedron.index)

/-- Read a projected position at the requested original coordinate. -/
public abbrev projectedCoordinate (located : FiberLocation volume point) (axis : Fin 3) : Rational :=
  located.linearPoint.val.affine
    ((partition.leaves.get located.leaf).tetrahedronCoordinate located.tetrahedron.index axis)

/-- The original three scalar projection coordinates reconstruct the same spatial point. -/
public theorem projectedPosition_eq (located : FiberLocation volume point) :
    located.projectedPosition =
      ⟨located.projectedCoordinate 0, located.projectedCoordinate 1, located.projectedCoordinate 2⟩ :=
  (partition.leaves.get located.leaf).tetrahedron_position_eq located.tetrahedron.index _

/-- The checked shared point gives the same projected reading of each original coordinate. -/
public theorem sharedProjectedCoordinate (faces : Box.Partition.Tetrahedra.CheckedFaces partition) (proper : box.Proper)
    (left right : FiberLocation volume point) (axis : Fin 3) :
    left.projectedCoordinate axis = right.projectedCoordinate axis := by
  have same := sharedLinearPosition faces proper left right
  change left.projectedPosition = right.projectedPosition at same
  rw [left.projectedPosition_eq, right.projectedPosition_eq] at same
  have all : ∀ coordinate : Fin 3, coordinate = 0 ∨ coordinate = 1 ∨ coordinate = 2 := by decide
  rcases all axis with read | read | read <;> cases read
  · exact congrArg Vector3.t same
  · exact congrArg Vector3.r same
  · exact congrArg Vector3.s same

end FiberLocation

/-- The four absolute values of the original cached polynomial evaluations. -/
private def vertexMagnitudes {child : Box} {index : Fin 6} (readings : VertexReadings equation child index) :
    List Rational :=
  List.ofFn (fun slot => Fraction.abs (readings.value slot))

/-- The uniform face mass bound from the original mixed inspection and the permitted residual. -/
private def massFloor {child : Box} {index : Fin 6} {readings : VertexReadings equation child index}
    (attempt : MixedAttempt readings) (residual : Rational) : Rational :=
  (min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower - residual) / attempt.slope.upper

/-- The coordinate variation per unit of original clock in a mixed cell. -/
private def mixedProjectionRate {child : Box} {index : Fin 6} {readings : VertexReadings equation child index}
    (attempt : MixedAttempt readings) (velocity width residual : Rational) : Rational :=
  let magnitudes := vertexMagnitudes readings
  let levelCap := nonnegativeMaximum magnitudes
  let slopeFloor := 2 * positiveMinimum magnitudes
  let endpointRate := 2 * velocity / massFloor attempt residual
  endpointRate * width + (endpointRate * levelCap / slopeFloor) * width

/-- Compute a projection rate from the original selected cell and the permitted residual.

The two face ranges and original secant upper bound determine the mass
floor. The original vertex magnitudes bound the affine slope and value
scale. The selected leaf's coordinate width bounds both the translated
vertex values and the observed fiber span. An excluded cell has no
projection of an input within the strict partition clearance.
-/
public def pieceProjectionRate (volume : SectionVolume equation partition)
    (piece : SegmentPiece partition first last cell) (residual : Rational) (axis : Fin 3) : Rational :=
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let child := partition.leaves.get leaf
  match (volume.get leaf).get index with
  | .mixed _ attempt => mixedProjectionRate attempt piece.weightSlopeSum (child.axis axis).width residual
  | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0

/-- A coordinate-gap rate for one original tetrahedron, computed at half of the common clearance. -/
private def cellProjectionGapRate (volume : SectionVolume equation partition) (clearance : volume.Clearance)
    (packed : Box.Partition.Tetrahedra.Index partition) (axis : Fin 3) : Rational :=
  let leaf := divNat packed
  let index := modNat packed
  let child := partition.leaves.get leaf
  match (volume.get leaf).get index with
  | .mixed _ attempt =>
    mixedProjectionRate attempt (child.tetrahedronWeightSlopeRate index) (child.axis axis).width (clearance.margin / 2)
  | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0

/-- A common projection rate per unit coordinate gap, from the original tetrahedron bank.

Each mixed cell uses the original vertex readings and half of the common clearance.
Its weight rate comes from the original coordinate widths in that cell.
-/
public def projectionGapRate (volume : SectionVolume equation partition) (clearance : volume.Clearance)
    (axis : Fin 3) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell => volume.cellProjectionGapRate clearance cell axis)

/-- The common projection rate keeps the nonnegative floor of its finite maximum. -/
public theorem projectionGapRate_nonneg (volume : SectionVolume equation partition) (clearance : volume.Clearance)
    (axis : Fin 3) : 0 ≤ volume.projectionGapRate clearance axis :=
  nonnegativeMaximum_nonneg _

/-- Increasing a nonnegative weight slope and the paid residual only increases the mixed rate. -/
private theorem mixedProjectionRate_mono {child : Box} {index : Fin 6}
    {readings : VertexReadings equation child index} {attempt : MixedAttempt readings}
    (ready : attempt.Admitted) {velocity limit width residual ceiling : Rational}
    (velocityNonneg : 0 ≤ velocity) (velocityPaid : velocity ≤ limit) (widthNonneg : 0 ≤ width)
    (residualPaid : residual ≤ ceiling)
    (ceilingSmall : ceiling < min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower) :
    mixedProjectionRate attempt velocity width residual ≤ mixedProjectionRate attempt limit width ceiling := by
  have floorPositive : 0 < massFloor attempt ceiling :=
    Field.div_pos_direct (Arithmetic.sub_pos_direct ceilingSmall) ready.slopeUpper_pos
  have floorOrder : massFloor attempt ceiling ≤ massFloor attempt residual :=
    Field.divide_mono (Arithmetic.sub_le_sub_left_direct residualPaid _) ready.slopeUpper_pos
  have twoNonneg : 0 ≤ (2 : Rational) := (by decide)
  have endpointOrder : 2 * velocity / massFloor attempt residual ≤ 2 * limit / massFloor attempt ceiling :=
    (Field.div_le_div_of_nonneg_left_direct
      (Arithmetic.mul_nonneg_direct twoNonneg velocityNonneg) floorPositive floorOrder).trans
        (Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_left_direct velocityPaid twoNonneg) floorPositive)
  let magnitudes := vertexMagnitudes readings
  have capNonnegative : 0 ≤ nonnegativeMaximum magnitudes :=
    nonnegativeMaximum_nonneg magnitudes
  have floorVertices : 0 < positiveMinimum magnitudes := positiveMinimum_pos magnitudes (fun value member => by
    obtain ⟨slot, original⟩ := mem_ofFn.mp member
    rw [← original]
    exact abs_pos_direct (attempt.nonzero slot))
  have slopePositive : 0 < 2 * positiveMinimum magnitudes :=
    Arithmetic.mul_pos_direct (by decide) floorVertices
  unfold mixedProjectionRate
  exact Arithmetic.add_le_add_direct
    (Arithmetic.mul_le_mul_of_nonneg_right_direct endpointOrder widthNonneg)
    (Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Field.divide_mono (Arithmetic.mul_le_mul_of_nonneg_right_direct endpointOrder capNonnegative) slopePositive)
      widthNonneg)

/-- The mixed-cell formula scales linearly with the input weight slope. -/
private theorem mixedProjectionRate_mul {child : Box} {index : Fin 6}
    {readings : VertexReadings equation child index} (attempt : MixedAttempt readings)
    (coefficient gap width residual : Rational) :
    mixedProjectionRate attempt (coefficient * gap) width residual =
      mixedProjectionRate attempt coefficient width residual * gap := by
  unfold mixedProjectionRate
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- A common spatial gap pays the actual piece projection rate at a residual bounded by half-clearance. -/
public theorem pieceProjectionRate_le_gapRate_mul (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (piece : SegmentPiece partition first last cell) (residual : Rational) (halfPaid : residual ≤ clearance.margin / 2)
    (gap : Rational) (gapNonnegative : 0 ≤ gap) (close : ∀ axis, Fraction.abs (last axis - first axis) ≤ gap)
    (axis : Fin 3) :
    volume.pieceProjectionRate piece residual axis ≤ volume.projectionGapRate clearance axis * gap := by
  have inBank : volume.cellProjectionGapRate clearance piece.cell axis ≤ volume.projectionGapRate clearance axis :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨piece.cell, rfl⟩)
  apply le_trans _ (Arithmetic.mul_le_mul_of_nonneg_right_direct inBank gapNonnegative)
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let child := partition.leaves.get leaf
  let rate := child.tetrahedronWeightSlopeRate index
  let width := (child.axis axis).width
  let inspected := (volume.get leaf).get index
  unfold pieceProjectionRate cellProjectionGapRate
  change (match inspected with
    | .mixed _ attempt => mixedProjectionRate attempt piece.weightSlopeSum width residual
    | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0) ≤
    (match inspected with
    | .mixed _ attempt => mixedProjectionRate attempt rate width (clearance.margin / 2)
    | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0) * gap
  cases outcome : inspected with
  | gridZero _ _ _ =>
    change (0 : Rational) ≤ 0 * gap
    rw [zero_mul]
  | oneSide _ _ _ _ _ =>
    change (0 : Rational) ≤ 0 * gap
    rw [zero_mul]
  | mixed readings attempt =>
    have ready := resolved leaf index
    change inspected.Resolved at ready
    rw [outcome] at ready
    have separation := clearance.le_cell leaf index
    change clearance.margin ≤ inspected.clearance at separation
    rw [outcome, Inspection.clearance_mixed] at separation
    have halfSmall := (Field.half_lt_self clearance.positive).trans_le separation
    have widthNonneg : 0 ≤ width := Arithmetic.sub_nonneg_direct (child.axis axis).valid
    exact (mixedProjectionRate_mono ready piece.weightSlopeSum_nonnegative
      (piece.weightSlopeSum_le proper gap close) widthNonneg halfPaid halfSmall).trans_eq
        (mixedProjectionRate_mul attempt rate gap width (clearance.margin / 2))

/-- Shifting every vertex observation by the same constant shifts its affine reading by that constant. -/
private theorem affine_shift (point : Barycentric) (values : Fin 4 → Rational) (origin : Rational) :
    point.affine (fun index => values index - origin) = point.affine values - origin := by
  change sumFin (fun index => point.weight index * (values index - origin)) = _
  calc
    _ = sumFin (fun index => point.weight index * values index - point.weight index * origin) :=
      sumFin_congr (fun _ => mul_sub _ _ _)
    _ = _ := by
      rw [sumFin_sub, sumFin_mul_right, point.total, one_mul]
      rfl

/-- The original projected coordinate is Lipschitz on each retained piece below the partition clearance.

The two observations come from the same indexed cell and read the same
cached polynomial values. The result uses their actual clock gap and an
executable rate computed from that cell, the requested coordinate, and
the common permitted residual.
-/
public theorem locateOnPiece_projectedCoordinate_distance (volume : SectionVolume equation partition)
    (ready : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (piece : SegmentPiece partition first last cell) (residual : Rational) (small : residual < clearance.margin)
    (firstTime lastTime : Rational)
    (firstLower : cell.lower ≤ firstTime) (firstUpper : firstTime ≤ cell.upper)
    (lastLower : cell.lower ≤ lastTime) (lastUpper : lastTime ≤ cell.upper)
    (firstResidual : Fraction.abs (equation.eval (Box.segmentPoint first last firstTime)) ≤ residual)
    (lastResidual : Fraction.abs (equation.eval (Box.segmentPoint first last lastTime)) ≤ residual)
    (axis : Fin 3) :
    let left := (volume.locateOnPiece ready proper clearance piece firstTime firstLower firstUpper
      (firstResidual.trans_lt small)).val
    let right := (volume.locateOnPiece ready proper clearance piece lastTime lastLower lastUpper
      (lastResidual.trans_lt small)).val
    Fraction.abs (left.projectedCoordinate axis - right.projectedCoordinate axis) ≤
      Fraction.abs (firstTime - lastTime) * volume.pieceProjectionRate piece residual axis := by
  let left := (volume.locateOnPiece ready proper clearance piece firstTime firstLower firstUpper
    (firstResidual.trans_lt small)).val
  let right := (volume.locateOnPiece ready proper clearance piece lastTime lastLower lastUpper
    (lastResidual.trans_lt small)).val
  let leaf := divNat piece.cell
  let index := modNat piece.cell
  let child := partition.leaves.get leaf
  let inspected := (volume.get leaf).get index
  let readings := inspected.readings
  let attempt : MixedAttempt readings := left.attempt
  let signs := left.admitted.faceSigns
  let firstPoint := left.tetrahedron.barycentric
  let lastPoint := right.tetrahedron.barycentric
  let firstFiber := firstPoint.fiber readings.label left.mixed
  let lastFiber := lastPoint.fiber readings.label right.mixed
  let magnitudes := vertexMagnitudes readings
  let vertexFloor := positiveMinimum magnitudes
  let levelCap := nonnegativeMaximum magnitudes
  let slopeFloor := 2 * vertexFloor
  let floor := massFloor attempt residual
  let bound := child.axis axis
  let width := bound.width
  let coordinates := child.tetrahedronCoordinate index axis
  let shifted := fun slot => coordinates slot - bound.lower
  have original : inspected = .mixed readings attempt := left.crossing.original
  have localClearance : clearance.margin ≤ min (-attempt.firstRange.range.upper) attempt.lastRange.range.lower := by
    have within := clearance.le_cell leaf index
    change clearance.margin ≤ inspected.clearance at within
    exact within.trans_eq ((congrArg Inspection.clearance original).trans
      (Inspection.clearance_mixed readings attempt))
  have floorPositive : 0 < floor :=
    Field.div_pos_direct (Arithmetic.sub_pos_direct (small.trans_le localClearance))
      left.admitted.slopeUpper_pos
  have masses := left.admitted.mass_floor firstPoint left.mixed residual (by
    rw [left.tetrahedron.readback, spatialEval_coordinates]
    exact firstResidual)
  have member (slot : Fin 4) : Fraction.abs (readings.value slot) ∈ magnitudes := mem_ofFn.mpr ⟨slot, rfl⟩
  have vertexPositive : 0 < vertexFloor := positiveMinimum_pos magnitudes (fun value inside => by
    have selected := mem_ofFn.mp inside
    obtain ⟨slot, originalValue⟩ := selected
    rw [← originalValue]
    exact abs_pos_direct (attempt.nonzero slot))
  have slopePositive : 0 < slopeFloor :=
    Arithmetic.mul_pos_direct (by decide : (0 : Rational) < 2) vertexPositive
  have firstBound (slot : Fin 4) (onFace : readings.label slot = false) : readings.value slot ≤ -vertexFloor := by
    have minimum := positiveMinimum_le_of_mem (member slot)
    rw [abs_of_nonpositive (readings.negative slot onFace (attempt.nonzero slot)).le] at minimum
    have upper := Arithmetic.neg_le_neg_direct minimum
    rw [neg_neg] at upper
    exact upper
  have lastBound (slot : Fin 4) (onFace : readings.label slot = true) : vertexFloor ≤ readings.value slot := by
    have minimum := positiveMinimum_le_of_mem (member slot)
    rw [abs_of_nonnegative (readings.positive slot onFace).le] at minimum
    exact minimum
  have slopeBound : slopeFloor ≤ firstFiber.last.affine readings.value - firstFiber.first.affine readings.value :=
    (show slopeFloor = vertexFloor - -vertexFloor by dsimp only [slopeFloor]; ring1).trans_le
      (firstFiber.affine_slope_floor readings.value (-vertexFloor) vertexFloor firstBound lastBound)
  have observationBound (slot : Fin 4) : Fraction.abs (shifted slot) ≤ width := by
    have inside := child.tetrahedron_contains index (Barycentric.vertex slot) axis
    change bound.Contains ((Barycentric.vertex slot).affine coordinates) at inside
    rw [Barycentric.vertex_affine] at inside
    rw [abs_of_nonnegative (Arithmetic.sub_nonneg_direct inside.1)]
    exact Arithmetic.sub_le_sub_right_direct inside.2 bound.lower
  have spanBound : Fraction.abs (lastFiber.last.affine shifted - lastFiber.first.affine shifted) ≤ width := by
    rw [affine_shift lastFiber.last coordinates bound.lower, affine_shift lastFiber.first coordinates bound.lower]
    have cancel : (lastFiber.last.affine coordinates - bound.lower) -
        (lastFiber.first.affine coordinates - bound.lower) =
          lastFiber.last.affine coordinates - lastFiber.first.affine coordinates := by ring1
    rw [cancel]
    have firstInside := child.tetrahedron_contains index lastFiber.first axis
    have lastInside := child.tetrahedron_contains index lastFiber.last axis
    apply Basic.max_le
    · exact Arithmetic.sub_le_sub_direct lastInside.2 firstInside.1
    · rw [show -(lastFiber.last.affine coordinates - lastFiber.first.affine coordinates) =
        lastFiber.first.affine coordinates - lastFiber.last.affine coordinates by ring1]
      exact Arithmetic.sub_le_sub_direct firstInside.2 lastInside.1
  have paid := signs.linearPointFromReadings_affine_distance firstPoint lastPoint left.mixed right.mixed
    readings.value readings.value_eq floorPositive masses.1 masses.2 slopePositive slopeBound
    (fun slot => le_nonnegativeMaximum_of_mem (member slot)) shifted observationBound spanBound
  have leftRead := left.linearPoint_eq
  have rightRead := right.linearPoint_eq
  have shiftedRead : left.linearPoint.val.affine shifted - right.linearPoint.val.affine shifted =
      left.projectedCoordinate axis - right.projectedCoordinate axis := by
    rw [affine_shift left.linearPoint.val coordinates bound.lower, affine_shift right.linearPoint.val coordinates
      bound.lower]
    change _ = left.linearPoint.val.affine coordinates - right.linearPoint.val.affine coordinates
    ring1
  have observed := congrArg Fraction.abs shiftedRead
  rw [leftRead, rightRead] at observed
  have weightGap : firstPoint.weightDistance lastPoint =
      Fraction.abs (firstTime - lastTime) * piece.weightSlopeSum :=
    piece.weightDistance_eq proper firstTime lastTime firstLower firstUpper lastLower lastUpper
  have rate : volume.pieceProjectionRate piece residual axis =
      mixedProjectionRate attempt piece.weightSlopeSum width residual := by
    unfold pieceProjectionRate
    change (match inspected with
      | .mixed _ saved => mixedProjectionRate saved piece.weightSlopeSum width residual
      | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0) = _
    rw [original]
  change Fraction.abs (left.projectedCoordinate axis - right.projectedCoordinate axis) ≤ _
  rw [← observed]
  apply paid.trans
  rw [weightGap, rate]
  dsimp only [mixedProjectionRate]
  change (2 * (Fraction.abs (firstTime - lastTime) * piece.weightSlopeSum) / floor) * width +
      ((2 * (Fraction.abs (firstTime - lastTime) * piece.weightSlopeSum) / floor) * levelCap / slopeFloor) * width ≤
    Fraction.abs (firstTime - lastTime) * ((2 * piece.weightSlopeSum / floor) * width +
      ((2 * piece.weightSlopeSum / floor) * levelCap / slopeFloor) * width)
  apply Eq.le
  simp only [Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The original pair check makes projection agree at a clock shared by two closed pieces.

This uses the two retained tetrahedron occurrences. It does not rely on
where the ambient point search would first locate their common endpoint.
-/
public theorem locateOnPiece_agrees (volume : SectionVolume equation partition)
    (resolved : ∀ leaf, volume.LeafResolved leaf) (proper : box.Proper) (clearance : volume.Clearance)
    (faces : Box.Partition.Tetrahedra.CheckedFaces partition) {other : ClockCell}
    (left : SegmentPiece partition first last cell) (right : SegmentPiece partition first last other)
    (time : Rational) (leftLower : cell.lower ≤ time) (leftUpper : time ≤ cell.upper)
    (rightLower : other.lower ≤ time) (rightUpper : time ≤ other.upper)
    (small : Fraction.abs (equation.eval (Box.segmentPoint first last time)) < clearance.margin) :
    (volume.locateOnPiece resolved proper clearance left time leftLower leftUpper small).val.projectedPosition =
      (volume.locateOnPiece resolved proper clearance right time rightLower rightUpper small).val.projectedPosition :=
  FiberLocation.sharedLinearPosition faces proper _ _

end Purelib.Geometry.Surfaces.Implicit.SectionVolume
