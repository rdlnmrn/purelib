module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
public import Purelib.Geometry.Triangles.InteriorPoint

-- Read the original local source endpoint selected by each common face corner.
-- Reduce the original slab face enumeration to its retained lower and upper triangle.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Triangulation
import Purelib.Integration.Partition.Length
import Purelib.Data.Fin.Cases
import Purelib.Data.List.Nodup
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Tactic.Ring

/-! # Oriented source triangles of the original sewn strip cells -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Fin (addCases_left addCases_right addCases_split)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Vector (displacement)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Triangles (InteriorPoint)
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational}

/-- The original interval of a source cell selected in the corner's own bank. -/
private def cellInterval (layout : Sewing strips cuts points) (face : Fin layout.occurrences.length)
    (cell : (layout.banks (layout.source face).1).Cell) : Interval :=
  (layout.banks (layout.source face).1).intervals[cell.val]'cell.isLt

/-- The second vertex is at height zero for the lower half and height one for the upper half. -/
private def secondHeight : Bool → Rational
  | false => 0
  | true => 1

/-- The third vertex is on the right for the lower half and on the left for the upper half. -/
private def thirdAbscissa (interval : Interval) : Bool → Rational
  | false => interval.finish
  | true => interval.start

/-- A source triangle retains the appropriate original rectangle and diagonal side. -/
private structure SourceShape (layout : Sewing strips cuts points) (face : Fin layout.occurrences.length)
    (cell : (layout.banks (layout.source face).1).Cell) (upper : Bool) : Prop where
  /-- The original face index is in the matching half of the original slab bank. -/
  occurrence : (layout.source face).2 =
    match upper with
    | true => cell.natAdd (layout.banks (layout.source face).1).intervals.length
    | false => cell.castAdd (layout.banks (layout.source face).1).intervals.length
  /-- The original first source vertex is the lower left corner. -/
  first : layout.sourcePoint ⟨face, 0⟩ = ⟨(cellInterval layout face cell).start, 0⟩
  /-- The original second source vertex is the lower right or the upper right corner. -/
  second : layout.sourcePoint ⟨face, 1⟩ =
    ⟨(cellInterval layout face cell).finish, secondHeight upper⟩
  /-- The original third source vertex is the upper right or the upper left corner. -/
  third : layout.sourcePoint ⟨face, 2⟩ =
    ⟨thirdAbscissa (cellInterval layout face cell) upper, 1⟩

/-- A lower source endpoint reads its retained abscissa and zero height. -/
private theorem parameter_lower {strip : GraphStrip} {request : List Rational}
    (slabs : Slabs strip request) (index : Fin (slabs.intervals.length + 1)) :
    parameterVertex slabs (slabs.lowerVertex index) =
      ⟨Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index, 0⟩ := by
  dsimp only [parameterVertex, Slabs.lowerVertex]
  exact addCases_left _ _ index

/-- An upper source endpoint reads its retained abscissa and unit height. -/
private theorem parameter_upper {strip : GraphStrip} {request : List Rational}
    (slabs : Slabs strip request) (index : Fin (slabs.intervals.length + 1)) :
    parameterVertex slabs (slabs.upperVertex index) =
      ⟨Interval.Chain.endpoint slabs.intervals strip.horizontal.upper index, 1⟩ := by
  dsimp only [parameterVertex, Slabs.upperVertex]
  exact addCases_right _ _ index

/-- The original indexed face reads one of its two exact source triangles. -/
private theorem sourceShape (layout : Sewing strips cuts points) (face : Fin layout.occurrences.length) :
    ∃ cell : (layout.banks (layout.source face).1).Cell, ∃ upper : Bool, SourceShape layout face cell upper := by
  let original := layout.source face
  let slabs := layout.banks original.1
  have read (position : Fin 3) : layout.sourcePoint ⟨face, position⟩ =
      parameterVertex slabs (SewnPrimitiveFaces.corner (slabs.faces original.2) position) := rfl
  rcases addCases_split original.2 with ⟨cell, occurrence⟩ | ⟨cell, occurrence⟩
  · have shape : slabs.faces original.2 = (slabs.quadrilateral cell).firstTriangle := by
      rw [occurrence, Slabs.faces, addCases_left]
    have left := Interval.Chain.endpoint_start slabs.intervals (strips original.1).horizontal.upper cell
    have right := slabs.chain.endpoint_finish cell
    refine ⟨cell, false, ⟨occurrence, ?_, ?_, ?_⟩⟩
    · rw [read, shape]
      change parameterVertex slabs (slabs.lowerVertex cell.castSucc) = ⟨(cellInterval layout face cell).start, 0⟩
      rw [parameter_lower, left]
      rfl
    · rw [read, shape]
      change parameterVertex slabs (slabs.lowerVertex cell.succ) = ⟨(cellInterval layout face cell).finish, 0⟩
      rw [parameter_lower, right]
      rfl
    · rw [read, shape]
      change parameterVertex slabs (slabs.upperVertex cell.succ) = ⟨(cellInterval layout face cell).finish, 1⟩
      rw [parameter_upper, right]
      rfl
  · have shape : slabs.faces original.2 = (slabs.quadrilateral cell).secondTriangle := by
      rw [occurrence, Slabs.faces, addCases_right]
    have left := Interval.Chain.endpoint_start slabs.intervals (strips original.1).horizontal.upper cell
    have right := slabs.chain.endpoint_finish cell
    refine ⟨cell, true, ⟨occurrence, ?_, ?_, ?_⟩⟩
    · rw [read, shape]
      change parameterVertex slabs (slabs.lowerVertex cell.castSucc) = ⟨(cellInterval layout face cell).start, 0⟩
      rw [parameter_lower, left]
      rfl
    · rw [read, shape]
      change parameterVertex slabs (slabs.upperVertex cell.succ) = ⟨(cellInterval layout face cell).finish, 1⟩
      rw [parameter_upper, right]
      rfl
    · rw [read, shape]
      change parameterVertex slabs (slabs.upperVertex cell.castSucc) = ⟨(cellInterval layout face cell).start, 1⟩
      rw [parameter_upper, left]
      rfl

/-- A cyclic rotation preserves the oriented source determinant of the same triangle. -/
private theorem cyclic_area (first middle last : Point Rational) :
    positionDeterminant (displacement middle last) (displacement middle first) =
      positionDeterminant (displacement first middle) (displacement first last) := by
  dsimp only [positionDeterminant, displacement]
  ring1

/-- The original source rays at every corner have strictly positive determinant.

The original split rectangle contributes its positive horizontal width.
Cyclic rotations retain that same determinant at the other corners.
-/
public theorem sourceCorner_orientation (layout : Sewing strips cuts points)
    (corner : Corner layout.triangulation) :
    0 < positionDeterminant
      (displacement (layout.sourcePoint corner) (layout.sourcePoint corner.next))
      (displacement (layout.sourcePoint corner) (layout.sourcePoint corner.previous)) := by
  let a := layout.sourcePoint ⟨corner.face, 0⟩
  let b := layout.sourcePoint ⟨corner.face, 1⟩
  let c := layout.sourcePoint ⟨corner.face, 2⟩
  have orientation : 0 < positionDeterminant (displacement a b) (displacement a c) := by
    obtain ⟨cell, upper, shape⟩ := sourceShape layout corner.face
    let interval := cellInterval layout corner.face cell
    have proper : interval.start < interval.finish :=
      (layout.banks (layout.source corner.face).1).interval_proper _ (List.getElem_mem cell.isLt)
    have width := Arithmetic.sub_pos_direct proper
    change 0 < positionDeterminant
      (displacement (layout.sourcePoint ⟨corner.face, 0⟩) (layout.sourcePoint ⟨corner.face, 1⟩))
      (displacement (layout.sourcePoint ⟨corner.face, 0⟩) (layout.sourcePoint ⟨corner.face, 2⟩))
    rw [shape.first, shape.second, shape.third]
    apply width.trans_eq
    cases upper <;> dsimp only [secondHeight, thirdAbscissa, positionDeterminant, displacement, interval] <;> ring1
  rcases corner with ⟨face, position⟩
  rcases Purelib.Data.Fin.Cases.three position with h | h | h
  · subst position
    exact orientation
  · subst position
    exact orientation.trans_eq (cyclic_area a b c).symm
  · subst position
    exact orientation.trans_eq ((cyclic_area b c a).trans (cyclic_area a b c)).symm

/-- Rotate a strict point to the canonical order of its same original face. -/
private theorem interior_at_start (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (inside : InteriorPoint (layout.sourcePoint corner) (layout.sourcePoint corner.next)
      (layout.sourcePoint corner.previous)) :
    ∃ original : InteriorPoint (layout.sourcePoint ⟨corner.face, 0⟩) (layout.sourcePoint ⟨corner.face, 1⟩)
      (layout.sourcePoint ⟨corner.face, 2⟩), original.point = inside.point := by
  rcases corner with ⟨face, position⟩
  rcases Purelib.Data.Fin.Cases.three position with h | h | h
  · subst position
    exact ⟨inside, rfl⟩
  · subst position
    exact ⟨inside.rotate.rotate, rfl⟩
  · subst position
    exact ⟨inside.rotate, rfl⟩

/-- Strict interior lies inside the original source rectangle and on its selected side of the diagonal. -/
private theorem sourceTriangle_strict (layout : Sewing strips cuts points) (face : Fin layout.occurrences.length)
    (cell : (layout.banks (layout.source face).1).Cell) (upper : Bool)
    (shape : SourceShape layout face cell upper)
    (inside : InteriorPoint (layout.sourcePoint ⟨face, 0⟩) (layout.sourcePoint ⟨face, 1⟩)
      (layout.sourcePoint ⟨face, 2⟩)) :
    let I := cellInterval layout face cell
    let p := inside.point
    I.start < p.x ∧ p.x < I.finish ∧ 0 < p.y ∧ p.y < 1 ∧
      (match upper with
      | true => p.x - I.start < (I.finish - I.start) * p.y
      | false => (I.finish - I.start) * p.y < p.x - I.start) := by
  let interval := cellInterval layout face cell
  let x := inside.point.x
  let y := inside.point.y
  let width := interval.finish - interval.start
  have widthPositive : 0 < width := Arithmetic.sub_pos_direct
    ((layout.banks (layout.source face).1).interval_proper _ (List.getElem_mem cell.isLt))
  have gates := inside.oriented (layout.sourceCorner_orientation ⟨face, 0⟩)
  let point : Point Rational := ⟨x, y⟩
  have fixed : point = inside.point := by apply Point.ext <;> rfl
  rw [← fixed] at gates
  rw [shape.first, shape.second, shape.third] at gates
  dsimp only
  cases upper
  · have yAbove := gates.1.trans_eq (show _ = width * y by
      dsimp only [secondHeight, thirdAbscissa, displacement, positionDeterminant, point, width, interval]
      ring1)
    have xBelow := gates.2.1.trans_eq (show _ = interval.finish - x by
      dsimp only [secondHeight, thirdAbscissa, displacement, positionDeterminant, point, interval]
      ring1)
    have diagonal := gates.2.2.trans_eq (show _ = (x - interval.start) - width * y by
      dsimp only [secondHeight, thirdAbscissa, displacement, positionDeterminant, point, width, interval]
      ring1)
    have yPositive : 0 < y := Arithmetic.pos_of_mul_pos_right_direct yAbove widthPositive.le
    have xPositive : 0 < x - interval.start := yAbove.trans (Arithmetic.lt_of_sub_pos_direct diagonal)
    have yBelow : y * width < 1 * width := by
      calc
        y * width = width * y := by ring1
        _ < x - interval.start := Arithmetic.lt_of_sub_pos_direct diagonal
        _ < interval.finish - interval.start :=
          (Arithmetic.sub_lt_sub_right_direct (Arithmetic.lt_of_sub_pos_direct xBelow) _)
        _ = 1 * width := by dsimp only [width]; ring1
    exact ⟨Arithmetic.lt_of_sub_pos_direct xPositive, Arithmetic.lt_of_sub_pos_direct xBelow, yPositive,
      Arithmetic.lt_of_mul_lt_mul_right_direct yBelow widthPositive, Arithmetic.lt_of_sub_pos_direct diagonal⟩
  · have diagonal := gates.1.trans_eq (show _ = width * y - (x - interval.start) by
      dsimp only [secondHeight, thirdAbscissa, displacement, positionDeterminant, point, width, interval]
      ring1)
    have yBelow := gates.2.1.trans_eq (show _ = width * (1 - y) by
      dsimp only [secondHeight, thirdAbscissa, displacement, positionDeterminant, point, width, interval]
      ring1)
    have xAbove := gates.2.2.trans_eq (show _ = x - interval.start by
      dsimp only [secondHeight, thirdAbscissa, displacement, positionDeterminant, point, interval]
      ring1)
    have yPositive : 0 < y := Arithmetic.pos_of_mul_pos_right_direct
      (xAbove.trans (Arithmetic.lt_of_sub_pos_direct diagonal)) widthPositive.le
    have yUpper : y < 1 :=
      Arithmetic.lt_of_sub_pos_direct (Arithmetic.pos_of_mul_pos_right_direct yBelow widthPositive.le)
    have xUpper : x - interval.start < interval.finish - interval.start := by
      calc
        x - interval.start < width * y := Arithmetic.lt_of_sub_pos_direct diagonal
        _ < width * 1 := Arithmetic.mul_lt_mul_of_pos_left_direct widthPositive yUpper
        _ = interval.finish - interval.start := by dsimp only [width]; ring1
    have unshifted := Arithmetic.add_lt_add_right_direct xUpper interval.start
    have xFinish : x < interval.finish :=
      (show x - interval.start + interval.start = x by ring1).symm.trans_lt
        (unshifted.trans_eq (by ring1))
    exact ⟨Arithmetic.lt_of_sub_pos_direct xAbove, xFinish, yPositive, yUpper,
      Arithmetic.lt_of_sub_pos_direct diagonal⟩

/-- A strict source point has both coordinates strictly inside its original slab rectangle. -/
public theorem sourceInterior_bounds_in_cell (layout : Sewing strips cuts points)
    (corner : Corner layout.triangulation)
    (inside : InteriorPoint (layout.sourcePoint corner) (layout.sourcePoint corner.next)
      (layout.sourcePoint corner.previous)) :
    ∃ cell : (layout.banks (layout.source corner.face).1).Cell,
      let rectangle := (layout.banks (layout.source corner.face).1).stripAt cell
      rectangle.horizontal.lower < inside.point.x ∧ inside.point.x < rectangle.horizontal.upper ∧
        0 < inside.point.y ∧ inside.point.y < 1 := by
  obtain ⟨original, fixed⟩ := interior_at_start layout corner inside
  obtain ⟨cell, upper, shape⟩ := sourceShape layout corner.face
  have strict := sourceTriangle_strict layout corner.face cell upper shape original
  dsimp only at strict
  rw [fixed] at strict
  exact ⟨cell, strict.1, strict.2.1, strict.2.2.1, strict.2.2.2.1⟩

/-- A strict source triangle point lies strictly inside the horizontal domain and vertical unit interval of its bank. -/
public theorem sourceInterior_bounds (layout : Sewing strips cuts points) (corner : Corner layout.triangulation)
    (inside : InteriorPoint (layout.sourcePoint corner) (layout.sourcePoint corner.next)
      (layout.sourcePoint corner.previous)) :
    let strip := strips (layout.source corner.face).1
    strip.horizontal.lower < inside.point.x ∧ inside.point.x < strip.horizontal.upper ∧
      0 < inside.point.y ∧ inside.point.y < 1 := by
  obtain ⟨cell, strict⟩ := sourceInterior_bounds_in_cell layout corner inside
  let slabs := layout.banks (layout.source corner.face).1
  let interval := slabs.intervals[cell.val]'cell.isLt
  have cover := slabs.interval_inside interval (List.getElem_mem cell.isLt)
  exact ⟨cover.1.1.trans_lt strict.1, strict.2.1.trans_le cover.2.2, strict.2.2⟩

/-- Read the original interval of a cell together with its bank index. -/
private def indexedInterval (layout : Sewing strips cuts points)
    (cell : Σ bank : Fin bankCount, (layout.banks bank).Cell) : Interval :=
  (layout.banks cell.1).intervals[cell.2.val]'cell.2.isLt

/-- Within one original bank, overlapping strict interval interiors identify the cell occurrence. -/
private theorem cell_eq_of_open_overlap (layout : Sewing strips cuts points) {left right : Fin bankCount}
    (first : (layout.banks left).Cell) (last : (layout.banks right).Cell) (sameBank : left = right)
    (x : Rational)
    (firstStart : (indexedInterval layout ⟨left, first⟩).start < x)
    (firstFinish : x < (indexedInterval layout ⟨left, first⟩).finish)
    (lastStart : (indexedInterval layout ⟨right, last⟩).start < x)
    (lastFinish : x < (indexedInterval layout ⟨right, last⟩).finish) :
    (⟨left, first⟩ : Σ bank : Fin bankCount, (layout.banks bank).Cell) = ⟨right, last⟩ := by
  subst right
  let bank := layout.banks left
  let firstInterval := indexedInterval layout ⟨left, first⟩
  let lastInterval := indexedInterval layout ⟨left, last⟩
  if equal : firstInterval = lastInterval then
    have unique := bank.chain.nodup_of_strict bank.interval_proper
    have indices : first = last :=
      Fin.ext (Purelib.Data.List.Nodup.getElem_index_injective unique first.isLt last.isLt equal)
    subst last
    rfl
  else
    have ordered (interval : Interval) (member : interval ∈ bank.intervals) : interval.start ≤ interval.finish :=
      (bank.interval_proper interval member).le
    rcases bank.chain.disjoint_of_ne ordered firstInterval (List.getElem_mem first.isLt)
        lastInterval (List.getElem_mem last.isLt) equal with before | after
    · exact (lt_irrefl x ((firstFinish.trans_le before).trans lastStart)).elim
    · exact (lt_irrefl x ((lastFinish.trans_le after).trans firstStart)).elim

/-- The original source face selected from a cell occurrence and its diagonal side. -/
private def cellSource (layout : Sewing strips cuts points)
    (cell : Σ bank : Fin bankCount, (layout.banks bank).Cell) (upper : Bool) : FaceOccurrence layout.banks :=
  ⟨cell.1, match upper with
    | true => cell.2.natAdd (layout.banks cell.1).intervals.length
    | false => cell.2.castAdd (layout.banks cell.1).intervals.length⟩

/-- The original source shape retains its full dependent face occurrence. -/
private theorem SourceShape.source_eq {layout : Sewing strips cuts points} {face : Fin layout.occurrences.length}
    {cell : (layout.banks (layout.source face).1).Cell} {upper : Bool}
    (shape : SourceShape layout face cell upper) :
    layout.source face = cellSource layout ⟨(layout.source face).1, cell⟩ upper :=
  Sigma.ext rfl (heq_of_eq shape.occurrence)

/-- Distinct faces in one bank have disjoint strict original source interiors.

Positive slab widths and the ordered chain separate distinct cells. For one
cell, opposite strict sides of its retained diagonal separate its two faces.
-/
public theorem sourceInterior_disjoint (layout : Sewing strips cuts points)
    {first last : Corner layout.triangulation} (different : first.face ≠ last.face)
    (sameBank : (layout.source first.face).1 = (layout.source last.face).1)
    (firstInside : InteriorPoint (layout.sourcePoint first) (layout.sourcePoint first.next)
      (layout.sourcePoint first.previous))
    (lastInside : InteriorPoint (layout.sourcePoint last) (layout.sourcePoint last.next)
      (layout.sourcePoint last.previous)) : firstInside.point ≠ lastInside.point := by
  intro samePoint
  obtain ⟨firstOriginal, firstRead⟩ := interior_at_start layout first firstInside
  obtain ⟨lastOriginal, lastRead⟩ := interior_at_start layout last lastInside
  obtain ⟨firstCell, firstUpper, firstShape⟩ := sourceShape layout first.face
  obtain ⟨lastCell, lastUpper, lastShape⟩ := sourceShape layout last.face
  have firstStrict := sourceTriangle_strict layout first.face firstCell firstUpper firstShape firstOriginal
  have lastStrict := sourceTriangle_strict layout last.face lastCell lastUpper lastShape lastOriginal
  dsimp only at firstStrict lastStrict
  rw [firstRead, samePoint] at firstStrict
  rw [lastRead] at lastStrict
  have sameCell := cell_eq_of_open_overlap layout firstCell lastCell sameBank lastInside.point.x
    firstStrict.1 firstStrict.2.1 lastStrict.1 lastStrict.2.1
  if sameSide : firstUpper = lastUpper then
    have sameSource := firstShape.source_eq.trans
      (((congrArg (fun cell => cellSource layout cell firstUpper) sameCell).trans
        (congrArg (cellSource layout ⟨(layout.source last.face).1, lastCell⟩) sameSide)).trans
        lastShape.source_eq.symm)
    have sameFace := congrArg layout.faceIndex sameSource
    rw [layout.faceIndex_source, layout.faceIndex_source] at sameFace
    exact different sameFace
  else
    have sameInterval : cellInterval layout first.face firstCell = cellInterval layout last.face lastCell :=
      congrArg (indexedInterval layout) sameCell
    rw [← sameInterval] at lastStrict
    cases firstUpper <;> cases lastUpper
    · exact sameSide rfl
    · exact (lt_irrefl _ (firstStrict.2.2.2.2.trans lastStrict.2.2.2.2))
    · exact (lt_irrefl _ (firstStrict.2.2.2.2.trans lastStrict.2.2.2.2))
    · exact sameSide rfl

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
