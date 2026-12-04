module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Area
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.CornerBounds
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Integration.Partition.Interval.Dyadic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The retained smooth and corner observations at an isolated rationally bracketed switch -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {extent : Bounds} {first second : RationalFunction 2}
variable {crossing : UpperCrossing extent first second}

namespace Cut

/-- Observe the actual signed candidate corner on the one original retained angle clock. -/
public def cornerReading (cut : Cut crossing) (grid : Quadrature) : Rational :=
  Clock.taggedReading grid.cells (cornerCoefficient first second cut.marker)

/-- The retained corner reading is the exact signed tag fold on the supplied original clock. -/
public theorem cornerReading_tags (cut : Cut crossing) (grid : Quadrature) :
    cut.cornerReading grid = Clock.taggedReading grid.cells (cornerCoefficient first second cut.marker) := by
  unfold cornerReading
  rfl

/-- Two candidates within the same original bracket differ by at most its retained width. -/
private theorem marker_distance (interval : Bounds) {x y : Rational}
    (firstInside : interval.Contains x) (lastInside : interval.Contains y) :
    Fraction.abs (x - y) ≤ interval.width := by
  change max (x - y) (-(x - y)) ≤ interval.upper - interval.lower
  apply Basic.max_le (Arithmetic.sub_le_sub_direct firstInside.2 lastInside.1)
  rw [show -(x - y) = y - x by ring1]
  exact Arithmetic.sub_le_sub_direct lastInside.2 firstInside.1

/-- Compare original signed corners on a common clock using the actual proven marker distance.

The two preparations retain independent sign brackets for the same two
graphs on the same extent. A bound for their actual markers controls
the original slope readings throughout the common angle clock.
-/
public theorem cornerReading_sub_le_of_distance {before after : UpperCrossing extent first second}
    (earlier : Cut before) (later : Cut after) (grid : Quadrature) (modulus : SlopeModulus extent first second)
    {radius : Rational} (near : Fraction.abs (earlier.marker - later.marker) ≤ radius) :
    Fraction.abs (earlier.cornerReading grid - later.cornerReading grid) ≤
      (2 + 4 * modulus.ceiling ^ 2) * (modulus.rate * radius) := by
  have factor : 0 ≤ 2 + 4 * modulus.ceiling ^ 2 :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct (by decide +kernel)
      (Arithmetic.mul_nonneg_direct (by decide +kernel) (Arithmetic.sq_nonneg_direct _)))
  let error := (2 + 4 * modulus.ceiling ^ 2) * (modulus.rate * radius)
  have paid := grid.chain.weightedReading_sub_le grid.ordered
    (fun cell => cornerCoefficient first second earlier.marker cell.start)
    (fun cell => cornerCoefficient first second later.marker cell.start) (error := error)
    (fun cell member => by
      have clock := (grid.contained member).1
      exact (modulus.coefficient_variation earlier.marker_inside later.marker_inside clock.1 clock.2).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.mul_le_mul_of_nonneg_left_direct near modulus.rate_nonnegative) factor))
  rw [show (1 : Rational) - 0 = 1 by decide +kernel, Fraction.Field.one_mul] at paid
  exact paid

/-- Compare candidate corners in one original nested bisection sequence. -/
public theorem cornerReading_sub_le (earlier later : Cut crossing) (ordered : earlier.depth ≤ later.depth)
    (grid : Quadrature) (modulus : SlopeModulus extent first second) :
    Fraction.abs (earlier.cornerReading grid - later.cornerReading grid) ≤
      (2 + 4 * modulus.ceiling ^ 2) * (modulus.rate * (crossing.bracket earlier.depth).interval.width) := by
  have refines := crossing.bracket_refines ordered
  have near := marker_distance (crossing.bracket earlier.depth).interval earlier.inside
    ⟨refines.1.trans later.inside.1, later.inside.2.trans refines.2⟩
  exact earlier.cornerReading_sub_le_of_distance later grid modulus near

end Cut

set_option genInjectivity false in
/-- One actual finite reading of a supplied original smooth coefficient inside an uncertainty enclosure.

The rational clock interval and all its original tags are retained.
Its length is bounded by the original enclosing bracket.
-/
public structure OmittedArc (bracket : Bounds) (source : Rational → Rational) where
  /-- The original part of the directed arc's horizontal parameter clock that is omitted. -/
  span : Bounds
  /-- The entire omitted arc parameter span belongs to the original root bracket. -/
  inside : span.Refines bracket
  /-- The selected finite depth of the original arc clock. -/
  depth : Nat
  /-- The actual retained tagged partition of the omitted arc time. -/
  cells : List Clock
  /-- The saved clock retains the exact original finite dyadic split. -/
  cells_eq : cells = Clock.dyadic span depth
  /-- The signed reading of the supplied original coefficient on its retained cells. -/
  total : Rational
  /-- The retained reading equals its exact original tagged fold. -/
  total_eq : total = Clock.taggedReading cells source

namespace OmittedArc

/-- Read the supplied original arc coefficient at the actual original omitted span's finite tags. -/
@[expose] public def read {bracket : Bounds} (source : Rational → Rational) (span : Bounds)
    (inside : span.Refines bracket) (depth : Nat) : OmittedArc bracket source :=
  let cells := Clock.dyadic span depth
  ⟨span, inside, depth, cells, rfl, Clock.taggedReading cells source, rfl⟩

/-- The original omitted reading retains the actual supplied horizontal span. -/
public theorem read_span {bracket : Bounds} (source : Rational → Rational) (span : Bounds)
    (inside : span.Refines bracket) (depth : Nat) : (read source span inside depth).span = span :=
  (rfl)

/-- Retain the first original arc portion from the lower bracket endpoint to the candidate. -/
public def beforeMarker (cut : Cut crossing) (source : Rational → Rational) (depth : Nat) :
    OmittedArc (crossing.bracket cut.depth).interval source :=
  let bracket := (crossing.bracket cut.depth).interval
  read source ⟨bracket.lower, cut.marker, cut.inside.1⟩ ⟨Basic.le_refl _, cut.inside.2⟩ depth

/-- Retain the second original arc portion from the candidate to the upper bracket endpoint. -/
public def afterMarker (cut : Cut crossing) (source : Rational → Rational) (depth : Nat) :
    OmittedArc (crossing.bracket cut.depth).interval source :=
  let bracket := (crossing.bracket cut.depth).interval
  read source ⟨cut.marker, bracket.upper, cut.inside.2⟩ ⟨cut.inside.1, Basic.le_refl _⟩ depth

/-- Any retained original omitted smooth reading is paid by its original bracket width and coefficient bound. -/
public theorem total_le {bracket : Bounds} {source : Rational → Rational} (saved : OmittedArc bracket source)
    {ceiling : Rational} (positive : 0 ≤ ceiling)
    (bounded : ∀ time, bracket.Contains time → -ceiling ≤ source time ∧ source time ≤ ceiling) :
    Fraction.abs saved.total ≤ ceiling * bracket.width := by
  let cells := Clock.dyadic saved.span saved.depth
  have law := (Clock.dyadic_chain saved.span saved.depth).taggedReading_bounds
    (Clock.dyadic_ordered saved.span saved.depth) source (fun cell member => by
      have inside := (Clock.dyadic_contained saved.span saved.depth member).1
      exact bounded cell.start ⟨saved.inside.1.trans inside.1, inside.2.trans saved.inside.2⟩)
  have cached : saved.total = Clock.taggedReading cells source := by
    rw [saved.total_eq, saved.cells_eq]
  have narrower : saved.span.width ≤ bracket.width :=
    Arithmetic.sub_le_sub_direct saved.inside.2 saved.inside.1
  have budget := Arithmetic.mul_le_mul_of_nonneg_left_direct narrower positive
  have left : -(ceiling * saved.span.width) ≤ saved.total := by
    rw [cached]
    exact (show -(ceiling * saved.span.width) = (saved.span.upper - saved.span.lower) * -ceiling by
      dsimp only [Bounds.width]
      ring1).trans_le law.1
  have right : saved.total ≤ ceiling * saved.span.width := by
    rw [cached]
    exact law.2.trans_eq (by dsimp only [Bounds.width]; ring1)
  apply LE.le.trans (b := ceiling * saved.span.width) _ budget
  apply Basic.max_le right
  exact (Arithmetic.neg_le_neg_direct left).trans_eq (by ring1)

/-- The two original omitted smooth contributions are jointly paid by the same enclosing bracket. -/
public theorem pair_total_le {bracket : Bounds} {firstSource secondSource : Rational → Rational}
    (firstSaved : OmittedArc bracket firstSource) (secondSaved : OmittedArc bracket secondSource)
    {firstCeiling secondCeiling : Rational}
    (firstPositive : 0 ≤ firstCeiling) (secondPositive : 0 ≤ secondCeiling)
    (firstBound : ∀ time, bracket.Contains time →
      -firstCeiling ≤ firstSource time ∧ firstSource time ≤ firstCeiling)
    (secondBound : ∀ time, bracket.Contains time →
      -secondCeiling ≤ secondSource time ∧ secondSource time ≤ secondCeiling) :
    Fraction.abs firstSaved.total + Fraction.abs secondSaved.total ≤
      (firstCeiling + secondCeiling) * bracket.width :=
  (Arithmetic.add_le_add_direct (firstSaved.total_le firstPositive firstBound)
    (secondSaved.total_le secondPositive secondBound)).trans_eq (by ring1)

end OmittedArc

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing
