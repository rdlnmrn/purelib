module

public import Purelib.Curves.Superelliptic.Charts.Linear.Domain.FanSegment.Junction
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Geometry.Grid.AxisWalks
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-!
# The two original directed children of a transverse reciprocal edge

The original increasing cut walk supplies the two actual intervals and
their common affine time. The actual native programs on those intervals
supply the same paid radial contact, with both original signs and clocks.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions (Interval)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid.AxisWalks (IncreasingWalk)
open ReciprocalSector (ClockPath)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree} {first last : Canonical}
  {prepared : Prepared saved first last}

set_option genInjectivity false in
/-- The same two original intervals in increasing order, including their external and shared endpoints. -/
structure TwoCells (prepared : Prepared saved first last) (lower upper : Rational) where
  /-- The actual first retained interval. -/ left : Cell prepared
  /-- The actual second retained interval. -/ right : Cell prepared
  /-- The same original starting endpoint. -/ start : left.val.lower = lower
  /-- The two successive intervals meet at the same original cut. -/ shared : left.val.upper = right.val.lower
  /-- The same original finishing endpoint. -/ finish : right.val.upper = upper
  /-- The original interval bank is the two displayed cells in this exact order. -/
  ordered : prepared.val.intervals = [left.val, right.val]

/-- A retained walk with an empty edge word keeps the same endpoint. -/
private theorem empty_walk_endpoints {intervals : List Interval} {lower upper : Rational}
    (walk : IncreasingWalk (key := id) intervals lower upper) (word : walk.edges = []) : lower = upper := by
  cases walk with
  | nil => rfl
  | cons => cases word

/-- The sole original edge of an increasing walk keeps both actual external endpoints. -/
private theorem one_walk_endpoints {intervals : List Interval} {lower upper : Rational}
    (walk : IncreasingWalk (key := id) intervals lower upper) {edge : Interval} (word : walk.edges = [edge]) :
    edge.lower = lower ∧ edge.upper = upper := by
  cases walk with
  | nil => cases word
  | cons entry _ tail =>
    have ordered : entry :: tail.edges = [edge] := word
    obtain ⟨same, empty⟩ := List.cons.inj ordered
    exact ⟨(congrArg (fun cell : Interval => cell.lower) same).symm,
      (congrArg (fun cell : Interval => cell.upper) same).symm.trans (empty_walk_endpoints tail empty)⟩

/-- The two original edges of an increasing walk retain its directed endpoint readings. -/
private theorem two_walk_endpoints {intervals : List Interval} {lower upper : Rational}
    (walk : IncreasingWalk (key := id) intervals lower upper) {left right : Interval}
    (word : walk.edges = [left, right]) :
    left.lower = lower ∧ left.upper = right.lower ∧ right.upper = upper := by
  cases walk with
  | nil => cases word
  | cons edge _ tail =>
    have ordered : edge :: tail.edges = [left, right] := word
    obtain ⟨same, remainder⟩ := List.cons.inj ordered
    have next := one_walk_endpoints tail remainder
    exact ⟨(congrArg (fun cell : Interval => cell.lower) same).symm,
      (congrArg (fun cell : Interval => cell.upper) same).symm.trans next.1.symm, next.2⟩

/-- The stored original walk certifies the two actual cells without preparing a new cut. -/
def twoCells (prepared : Prepared saved first last) (length : prepared.val.intervals.length = 2) :
    TwoCells prepared 0 1 := by
  cases bank : prepared.val.intervals with
  | nil =>
    have impossible : (0 : Nat) = 2 := (congrArg List.length bank).symm.trans length
    nomatch impossible
  | cons left tail =>
    cases tail with
    | nil =>
      have impossible : (1 : Nat) = 2 := (congrArg List.length bank).symm.trans length
      nomatch impossible
    | cons right tail =>
      cases tail with
      | nil =>
        have limits := two_walk_endpoints prepared.val.walk (prepared.val.walk_edges.trans bank)
        have leftMember : left ∈ prepared.val.intervals := bank.symm ▸ List.Mem.head [right]
        have rightMember : right ∈ prepared.val.intervals := bank.symm ▸ List.Mem.tail left (List.Mem.head [])
        exact ⟨⟨left, leftMember⟩, ⟨right, rightMember⟩, limits.1, limits.2.1, limits.2.2, bank⟩
      | cons extra rest =>
        have impossible : rest.length + 3 = 2 := (congrArg List.length bank).symm.trans length
        omega0

namespace TwoCells

/-- The actual shared cut is strictly between the original segment endpoints. -/
theorem cut_interior (cells : TwoCells prepared 0 1) : 0 < cells.left.val.upper ∧ cells.left.val.upper < 1 :=
  ⟨cells.start.symm.trans_lt cells.left.val.ordered,
    cells.shared.trans_lt (cells.right.val.ordered.trans_eq cells.finish)⟩

/-- The two original child times coincide at the actual shared global time. -/
theorem common_time (cells : TwoCells prepared 0 1) :
    cells.left.sourceTime ⟨1, by decide, by decide⟩ = cells.right.sourceTime ⟨0, by decide, by decide⟩ := by
  apply Subtype.ext
  rw [Cell.sourceTime_value, Cell.sourceTime_value, ← cells.shared]
  ring1

/-- The first child reads the old affine parameter from zero up to the actual cut. -/
theorem left_time (cells : TwoCells prepared 0 1) (time : UnitParameter) :
    (cells.left.sourceTime time).val = time.val * cells.left.val.upper := by
  rw [Cell.sourceTime_value, cells.start]
  ring1

/-- The second child reads the old affine parameter from the actual cut to one. -/
theorem right_time (cells : TwoCells prepared 0 1) (time : UnitParameter) :
    (cells.right.sourceTime time).val = cells.left.val.upper + time.val * (1 - cells.left.val.upper) := by
  rw [Cell.sourceTime_value, cells.finish, ← cells.shared]

/-- The first actual retained piece begins at the original first point. -/
theorem firstPoint (cells : TwoCells prepared 0 1) : cells.left.firstPoint = first := by
  unfold Cell.firstPoint
  rw [cells.start]
  exact Affine.line_zero first _

/-- The last actual retained piece finishes at the original last point. -/
theorem lastPoint (cells : TwoCells prepared 0 1) : cells.right.lastPoint = last := by
  unfold Cell.lastPoint
  rw [cells.finish]
  exact Affine.line_one first last

end TwoCells

set_option genInjectivity false in
/-- The actual two child programs and their computed nonzero transverse junction. -/
structure Subdivision (saved : LinearCharts curve degree) (prepared : Prepared saved first last) where
  /-- The same original ordered cells. -/ cells : TwoCells prepared 0 1
  /-- The original native program on the first child. -/
  left : ClockPath saved (side first last cells.left.val) cells.left.firstPoint cells.left.lastPoint
  /-- The original native program on the second child. -/
  right : ClockPath saved (side first last cells.right.val) cells.right.firstPoint cells.right.lastPoint
  /-- The original signed join of these actual retained programs. -/
  contact : Cell.Junction saved cells.left cells.right cells.shared left right

/-- Prepare exactly the two retained original programs and their actual signed junction. -/
def subdivide (saved : LinearCharts curve degree) (prepared : Prepared saved first last)
    (cells : TwoCells prepared 0 1) (nonzero : cells.left.lastPoint ≠ 0)
    (distinct : side first last cells.left.val ≠ side first last cells.right.val) :
    Subdivision saved prepared := by
  let left := Cell.clockPath saved prepared cells.left
  let right := Cell.clockPath saved prepared cells.right
  let incoming := cells.left.finishLocation saved left
  let outgoing := Cell.nextLocation saved cells.left cells.right cells.shared right
  have different : incoming.1 ≠ outgoing.1 := fun eq =>
    distinct ((cells.left.endpoint_sides saved left).2.symm.trans
      (eq.trans (Cell.nextLocation_read saved cells.left cells.right cells.shared right).1))
  exact ⟨cells, left, right, FanLocation.contact saved incoming outgoing nonzero different⟩

/-- Preparing the two native programs keeps the exact supplied ordered cells. -/
theorem subdivide_cells (saved : LinearCharts curve degree) (prepared : Prepared saved first last)
    (cells : TwoCells prepared 0 1) (nonzero : cells.left.lastPoint ≠ 0)
    (distinct : side first last cells.left.val ≠ side first last cells.right.val) :
    (subdivide saved prepared cells nonzero distinct).cells = cells := by
  unfold subdivide
  rfl

namespace Subdivision

/-- Both native end clocks are the exact opposite readbacks of the same actual signed contact. -/
theorem contact_clocks (subdivision : Subdivision saved prepared) :
    pairClocks subdivision.contact.1.1 subdivision.contact.2.val subdivision.contact.1.2 =
        subdivision.left.1 ⟨1, by decide, by decide⟩ ∧
      pairClocks subdivision.contact.1.1 (!subdivision.contact.2.val) subdivision.contact.1.2 =
        subdivision.right.1 ⟨0, by decide, by decide⟩ :=
  ⟨subdivision.contact.2.property.2.2.1.trans (subdivision.cells.left.endpoint_clocks saved subdivision.left).2,
    subdivision.contact.2.property.2.2.2.trans
      (Cell.nextLocation_read saved subdivision.cells.left subdivision.cells.right
        subdivision.cells.shared subdivision.right).2⟩

end Subdivision

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FanSegment.Prepared
