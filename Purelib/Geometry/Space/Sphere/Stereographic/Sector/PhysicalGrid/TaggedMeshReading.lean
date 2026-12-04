module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.GridOverlap
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PartitionComparison
public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.PieceSum
import Purelib.Tactic.Ring

/-!
# Original mesh overlaps and tagged physical readings

The ordered overlap occurrences retain both the original mesh sample and the
independently tagged physical square. This is an exact algebraic identity;
quantitative mesh comparison and physical-region integration are separate.
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh.GridOverlap
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_congr_size)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum)

/-- A target interval occurrence retains its original bounded grid coordinate. -/
@[expose] def meshGridCoordinate {n : Nat} (grid : Grid.BoundaryGrid n)
    (index : Fin (Grid.coordinatePartition n).intervals.length) : Fin n :=
  ⟨index.val, by
    exact Nat.lt_of_lt_of_le index.isLt
      (Nat.le_of_eq (Grid.coordinatePartition_length grid.positive))⟩

/-- The retained target interval coordinates select the same physical square. -/
@[expose] def meshGridIndex {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation tagged.reading.grid.productPartition) : Grid.Index (2 ^ depth) :=
  (meshGridCoordinate tagged.reading.grid index.2.1, meshGridCoordinate tagged.reading.grid index.2.2)

/-- The independently retained physical tag selected by the original target indices. -/
@[expose] def meshGridPoint {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation tagged.reading.grid.productPartition) : Canonical :=
  let point := tagged.tag (meshGridIndex tagged observation index)
  ⟨point.x, point.y⟩

/-- The original target-point reading weighted by the actual clamped overlap. -/
@[expose] def meshGridWeighted {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation tagged.reading.grid.productPartition) : Rational :=
  signedReading quarter (meshGridPoint tagged observation index) * content index

/-- The area of a target occurrence is the original physical square area. -/
private theorem meshGridBox_area {n : Nat} (grid : Grid.BoundaryGrid n)
    (x y : Fin (Grid.coordinatePartition n).intervals.length) :
    Box.Content.boxContent (boxAt grid.productPartition x y) = Grid.area n := by
  have readX := Purelib.Data.List.getElem?_eq_getElem (Grid.coordinatePartition n).intervals x.val x.isLt
  have readY := Purelib.Data.List.getElem?_eq_getElem (Grid.coordinatePartition n).intervals y.val y.isLt
  have xeq := Option.some.inj (readX.symm.trans (Grid.coordinatePartition_read grid.positive
    (meshGridCoordinate grid x)))
  have yeq := Option.some.inj (readY.symm.trans (Grid.coordinatePartition_read grid.positive
    (meshGridCoordinate grid y)))
  change (Grid.coordinatePartition n).intervals.get x = _ at xeq
  change (Grid.coordinatePartition n).intervals.get y = _ at yeq
  change (((Grid.coordinatePartition n).intervals.get x).finish -
      ((Grid.coordinatePartition n).intervals.get x).start) *
        (((Grid.coordinatePartition n).intervals.get y).finish -
          ((Grid.coordinatePartition n).intervals.get y).start) = Grid.area n
  rw [xeq, yeq]
  exact Grid.area_eq_widths (meshGridCoordinate grid x, meshGridCoordinate grid y)

/-- Distribute a common square area over the ordered physical square word. -/
private theorem coordinateSum_area {α : Type} (indices : List α) (value : α → Rational) (area : Rational) :
    coordinateSum (indices.map (fun i => value i * area)) = coordinateSum (indices.map value) * area := by
  induction indices with
  | nil => change (0 : Rational) = 0 * area; ring1
  | cons head tail ih =>
      change value head * area + coordinateSum (tail.map (fun i => value i * area)) =
        (value head + coordinateSum (tail.map value)) * area
      rw [ih]
      ring1

/-- The target-indexed overlap fold recovers the ordered square word. -/
theorem meshGridTarget_sum {n : Nat} (grid : Grid.BoundaryGrid n)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (value : Grid.Index n → Rational) :
    ((indices observation grid.productPartition).map (fun index =>
      value (meshGridCoordinate grid index.2.1, meshGridCoordinate grid index.2.2) * content index)).sum =
      coordinateSum ((Grid.squares n).map value) * Grid.area n := by
  apply Eq.trans (indices_weighted_target observation grid.productPartition (fun x y =>
    value (meshGridCoordinate grid x, meshGridCoordinate grid y)))
  have area : sumFin (fun x => sumFin (fun y =>
      value (meshGridCoordinate grid x, meshGridCoordinate grid y) *
        Box.Content.boxContent (boxAt grid.productPartition x y))) =
      sumFin (fun x => sumFin (fun y =>
        value (meshGridCoordinate grid x, meshGridCoordinate grid y) * Grid.area n)) := by
    apply sumFin_congr
    intro x
    apply sumFin_congr
    intro y
    exact congrArg (value (meshGridCoordinate grid x, meshGridCoordinate grid y) * ·)
      (meshGridBox_area grid x y)
  change sumFin (fun x : Fin (Grid.coordinatePartition n).intervals.length =>
    sumFin (fun y : Fin (Grid.coordinatePartition n).intervals.length =>
      value (meshGridCoordinate grid x, meshGridCoordinate grid y) *
        Box.Content.boxContent (boxAt grid.productPartition x y))) = _
  rw [area]
  have size := Grid.coordinatePartition_length grid.positive
  have reindex : sumFin (fun x => sumFin (fun y =>
      value (meshGridCoordinate grid x, meshGridCoordinate grid y) * Grid.area n)) =
      sumFin (fun x : Fin n => sumFin (fun y : Fin n => value (x, y) * Grid.area n)) := by
    apply sumFin_congr_size size
    intro x x' xeq
    apply sumFin_congr_size size
    intro y y' yeq
    have ix : meshGridCoordinate grid x = x' := Fin.ext xeq
    have iy : meshGridCoordinate grid y = y' := Fin.ext yeq
    rw [ix, iy]
  rw [reindex]
  have fold := Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_flatten_ofFn
    (fun x : Fin n => List.ofFn (fun y : Fin n => (x, y)))
    (fun index => value index * Grid.area n)
  have inner := fun x : Fin n =>
    Purelib.Algebra.FiniteSum.Rational.Squares.coordinateSum_map_ofFn
      (fun y : Fin n => (x, y)) (fun index => value index * Grid.area n)
  have sums := fold.trans (sumFin_congr inner)
  change coordinateSum ((Grid.squares n).map (fun index => value index * Grid.area n)) = _ at sums
  rw [← sums, coordinateSum_area]

/-- The cap reading at the original target cell's retained tag, weighted by the overlap. -/
@[expose] def meshGridCapWeighted {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Index observation reading.grid.productPartition) : Rational :=
  capReading quarter (reading.pieceTag (Cell.build quarter
    (meshGridCoordinate reading.grid index.2.1, meshGridCoordinate reading.grid index.2.2))) * content index

/-- The actual overlap occurrences recover the supplied reading's original cap-tag total.

The source observation is independent: each occurrence retains its original
mesh index, target indices and clamped content, while the target value uses the
supplied reading's original cell and piece tag.
-/
theorem meshGridCapWeighted_sum {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source) :
    ((indices observation reading.grid.productPartition).map (meshGridCapWeighted reading observation)).sum =
      reading.capTagTotal := by
  have fold (indices : List (Grid.Index (2 ^ depth))) :
      (indices.map (Cell.build quarter)).foldr
          (fun cell total => capReading quarter (reading.pieceTag cell) + total) 0 =
        coordinateSum (indices.map (fun index =>
          capReading quarter (reading.pieceTag (Cell.build quarter index)))) := by
    induction indices with
    | nil => rfl
    | cons index tail ih =>
        change _ + _ = _ + _
        exact congrArg (capReading quarter (reading.pieceTag (Cell.build quarter index)) + ·) ih
  unfold Reading.capTagTotal
  rw [reading.cells_eq, reading.grid.cells_eq, fold]
  exact meshGridTarget_sum reading.grid observation (fun index =>
    capReading quarter (reading.pieceTag (Cell.build quarter index)))

/-- The actual ordered overlap word recovers the independently tagged physical reading.

Every summand uses the original mesh occurrence, its target interval indices,
the tag of that physical square, and the actual clamped overlap content. No
mesh tag is required to lie in the overlap, including collapsed contacts.
-/
theorem meshGridWeighted_sum {quarter : Quadrant} {depth : Nat} (tagged : Tagged quarter depth)
    {mesh : Mesh Box.unit} (observation : Mesh.Observation mesh (signedReading quarter)) :
    ((indices observation tagged.reading.grid.productPartition).map (meshGridWeighted tagged observation)).sum =
      tagged.value := by
  have original : ((indices observation tagged.reading.grid.productPartition).map
      (meshGridWeighted tagged observation)).sum =
      ((indices observation tagged.reading.grid.productPartition).map (fun index =>
        tagged.contribution (meshGridIndex tagged observation index) * content index)).sum := by
    apply congrArg List.sum
    apply Purelib.Data.List.Map.map_congr_left
    intro index _
    exact congrArg (· * content index) (signedReading_gridTag tagged (meshGridIndex tagged observation index))
  rw [original]
  have target := meshGridTarget_sum tagged.reading.grid observation tagged.contribution
  unfold Tagged.value
  rw [tagged.reading.grid.cells_eq]
  exact target

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

end
