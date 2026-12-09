module

public import Purelib.Polynomial.Geometry.Grid.DyadicVertices
import Purelib.Polynomial.Geometry.Grid.Axis.Dyadic
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions.Vertices
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.List.Nodup

/-!
# The Cartesian cardinality of the full original fine clear grid

Both refined axes retain the same original interval supports. Their
Cartesian product contains precisely the deduplicated corners of all
actual uniformly refined original grid cells.
-/

public section

namespace Purelib.Polynomial.Geometry.Grid.ClearGrid

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (mem_cornerPoints_iff)

variable {polynomial : ClearPath.GaussianPolynomial} {ambient : Box}

/-- An original axis with an adjacent interval has at least one retained line. -/
private theorem axis_nonempty {Line : Type} {key : Line → Purelib.Data.Rat.Fraction.Rational}
    (entries : List Line) (ordered : entries.Pairwise (fun a b => key a < key b))
    (positive : 0 < (Interval.adjacent entries ordered).length) : entries ≠ [] := by
  intro empty
  cases empty
  exact Nat.not_lt_zero 0 positive

/-- The full actual dyadic vertex count is the product of the original two refined axis counts.

A positive interval count on each axis rules out isolated lines. Each
original interval contributes exactly the given dyadic number of intervals.
-/
theorem dyadicVertices_length (grid : ClearGrid polynomial ambient) (depth : Nat)
    (xPositive : 0 < grid.xIntervals.length) (yPositive : 0 < grid.yIntervals.length) :
    (grid.dyadicVertices depth).length =
      (grid.xIntervals.length * 2 ^ depth + 1) * (grid.yIntervals.length * 2 ^ depth + 1) := by
  let xs := Interval.dyadicCoordinates depth VerticalLine.coordinate grid.vertical
  let ys := Interval.dyadicCoordinates depth HorizontalLine.coordinate grid.horizontal
  let points := xs.flatMap fun x => ys.map fun y => (⟨x, y⟩ : Canonical)
  have xRead (point : Canonical) := Interval.mem_dyadicCoordinates_iff depth VerticalLine.coordinate
    grid.vertical grid.vertical_ordered xPositive point.re
  have yRead (point : Canonical) := Interval.mem_dyadicCoordinates_iff depth HorizontalLine.coordinate
    grid.horizontal grid.horizontal_ordered yPositive point.im
  have same (point : Canonical) : point ∈ grid.dyadicVertices depth ↔ point ∈ points := by
    constructor
    · intro member
      obtain ⟨cell, retained, corner⟩ := (grid.mem_dyadicVertices_iff depth point).mp member
      obtain ⟨x, xMember, row⟩ := Flatten.mem_flatMap.mp retained
      obtain ⟨y, yMember, formed⟩ := Map.mem_map.mp row
      cases formed
      have coordinates := (mem_cornerPoints_iff depth _ point).mp corner
      exact Flatten.mem_flatMap.mpr ⟨point.re, (xRead point).mpr ⟨x, xMember, coordinates.1⟩,
        Map.mem_map.mpr ⟨point.im, (yRead point).mpr ⟨y, yMember, coordinates.2⟩, Canonical.ext rfl rfl⟩⟩
    · intro member
      obtain ⟨x, retained, row⟩ := Flatten.mem_flatMap.mp member
      obtain ⟨y, yRetained, read⟩ := Map.mem_map.mp row
      have horizontal : point.re ∈ xs := (congrArg Canonical.re read) ▸ retained
      have vertical : point.im ∈ ys := (congrArg Canonical.im read) ▸ yRetained
      obtain ⟨xInterval, xMember, xCorner⟩ := (xRead point).mp horizontal
      obtain ⟨yInterval, yMember, yCorner⟩ := (yRead point).mp vertical
      let cell : Cell polynomial ambient := ⟨xInterval, yInterval⟩
      have retained : cell ∈ grid.cells :=
        Flatten.mem_flatMap.mpr ⟨xInterval, xMember, Map.mem_map.mpr ⟨yInterval, yMember, rfl⟩⟩
      exact (grid.mem_dyadicVertices_iff depth point).mpr
        ⟨cell, retained, (mem_cornerPoints_iff depth cell.box point).mpr ⟨xCorner, yCorner⟩⟩
  have unique : points.Nodup := by
    apply Nodup.flatMap (fun x => ys.map fun y => (⟨x, y⟩ : Canonical))
      (Interval.dyadicCoordinates_nodup depth _ grid.vertical grid.vertical_ordered)
    · intro _ _
      exact Nodup.nodup_map_of_injective (fun _ _ equal => congrArg Canonical.im equal)
        (Interval.dyadicCoordinates_nodup depth _ grid.horizontal grid.horizontal_ordered)
    · intro first _ last _ different point firstColumn lastColumn
      obtain ⟨_, _, firstRead⟩ := Map.mem_map.mp firstColumn
      obtain ⟨_, _, lastRead⟩ := Map.mem_map.mp lastColumn
      exact different (congrArg Canonical.re (firstRead.trans lastRead.symm))
  have xLength : xs.length = grid.xIntervals.length * 2 ^ depth + 1 :=
    Interval.dyadicCoordinates_length depth _ grid.vertical grid.vertical_ordered (axis_nonempty _ _ xPositive)
  have yLength : ys.length = grid.yIntervals.length * 2 ^ depth + 1 :=
    Interval.dyadicCoordinates_length depth _ grid.horizontal grid.horizontal_ordered (axis_nonempty _ _ yPositive)
  have equalLength := Nat.le_antisymm
    (Nodup.nodup_length_le_of_mem (grid.dyadicVertices_nodup depth) unique (fun point member => (same point).mp member))
    (Nodup.nodup_length_le_of_mem unique (grid.dyadicVertices_nodup depth)
      (fun point member => (same point).mpr member))
  exact equalLength.trans ((Flatten.flatMap_map_length _ _ _).trans (congrArg₂ Nat.mul xLength yLength))

end Purelib.Polynomial.Geometry.Grid.ClearGrid
