module

public import Purelib.Geometry.Space.Box.Partition.Segment
public import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Interval.Bisection

/-! # Exact common clock pieces of two original tetrahedral segment splits -/

namespace Purelib.Geometry.Space.Box.Partition.SegmentSplit

open Purelib.Data.List
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat (Interval)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rectangle (AxisPartition)
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions renaming Interval → ClockCell
open Purelib.Geometry.Space (Box)

variable {box : Box} {initial terminal : box.Partition} {first last : Fin 3 → Rational} {domain : Interval}

/-- A restricted interval keeps the original containing piece and its actual closed clock bounds. -/
public abbrev Restriction (split : SegmentSplit initial first last domain) (interval : ClockCell) :=
  { parent : Fin split.clocks.intervals.length //
    (split.clocks.intervals.get parent).lower ≤ interval.lower ∧
      interval.upper ≤ (split.clocks.intervals.get parent).upper }

namespace Restriction

/-- Read a restricted segment piece in the very same original tetrahedron. -/
@[expose] public def piece {split : SegmentSplit initial first last domain} {interval : ClockCell}
    (saved : Restriction split interval) : SegmentPiece initial first last interval :=
  let parent := split.pieces.get saved.val
  ⟨parent.cell, fun time lower upper =>
    parent.contains time (saved.property.1.trans lower) (upper.trans saved.property.2)⟩

end Restriction

/-- At a new shared clock interval, its midpoint selects a single original piece on the full closed interval. -/
private def restrictAt (split : SegmentSplit initial first last domain) {cuts : List Rational}
    (shared : AxisPartition domain.lower domain.upper cuts)
    (includes : ∀ coordinate ∈ split.clocks.coordinates, coordinate ∈ cuts)
    (interval : ClockCell) (member : interval ∈ shared.intervals) : Restriction split interval := by
  let bounds : Interval.Bounds := ⟨interval.lower, interval.upper, interval.ordered.le⟩
  let middle := Interval.Bisection.midpoint bounds
  have lower := Interval.Bisection.lower_lt_midpoint bounds interval.ordered
  have upper := Interval.Bisection.midpoint_lt_upper bounds interval.ordered
  have inside : domain.Contains middle :=
    ⟨(shared.interval_bounds member).1.trans lower.le, upper.le.trans (shared.interval_bounds member).2⟩
  let original := split.clocks.locate middle inside
  let location := split.clocks.indexOf original.interval original.member
  let parent := Fin.cast split.clocks.count_eq location.val
  have read : split.clocks.intervals.get parent = original.interval := location.property
  have retained := split.clocks.endpoints_mem original.member
  have begins : original.interval.lower ≤ interval.lower :=
    (shared.cut_outside member (includes _ retained.1)).resolve_right
      (fun after => (upper.trans_le after).2 original.inside.1)
  have ends : interval.upper ≤ original.interval.upper :=
    (shared.cut_outside member (includes _ retained.2)).resolve_left
      (fun before => (before.trans_lt lower).2 original.inside.2)
  exact ⟨parent, read ▸ ⟨begins, ends⟩⟩

set_option genInjectivity false in
/-- The common clock subdivision retains both original containing pieces of each shared interval.

The two input walks may cross different box and tetrahedron boundaries.
The shared walk retains every original cut and refers back to both original
closed pieces on both sides of each cut.
-/
public structure Common (start : SegmentSplit initial first last domain)
    (finish : SegmentSplit terminal first last domain) where
  /-- Both original cut banks contribute their exact retained clock coordinates. -/
  clocks : AxisPartition domain.lower domain.upper (start.clocks.coordinates ++ finish.clocks.coordinates)
  /-- Each common clock interval keeps the corresponding original initial piece. -/
  initialPieces : DependentVector fun occurrence : Fin clocks.intervals.length =>
    Restriction start (clocks.intervals.get occurrence)
  /-- Each common clock interval keeps the corresponding original terminal piece. -/
  terminalPieces : DependentVector fun occurrence : Fin clocks.intervals.length =>
    Restriction finish (clocks.intervals.get occurrence)

namespace Common

/-- Merge both original ordered clock banks and locate each shared interval on both original walks. -/
public def build (start : SegmentSplit initial first last domain)
    (finish : SegmentSplit terminal first last domain) : Common start finish :=
  let clocks := AxisPartition.build domain.lower domain.upper start.clocks.proper
    (start.clocks.coordinates ++ finish.clocks.coordinates)
  ⟨clocks,
    DependentVector.ofFn fun occurrence => restrictAt start clocks
      (fun _ member => Membership.mem_append.mpr (Or.inl member))
      (clocks.intervals.get occurrence) (List.getElem_mem occurrence.isLt),
    DependentVector.ofFn fun occurrence => restrictAt finish clocks
      (fun _ member => Membership.mem_append.mpr (Or.inr member))
      (clocks.intervals.get occurrence) (List.getElem_mem occurrence.isLt)⟩

end Common

end Purelib.Geometry.Space.Box.Partition.SegmentSplit
