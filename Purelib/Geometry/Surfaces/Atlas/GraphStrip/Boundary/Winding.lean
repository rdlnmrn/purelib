module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
public import Purelib.Geometry.Rational.Plane.Turn.Path.Winding.Comparison
import Purelib.Geometry.Rational.Plane.Turn.Path.Cover
import Purelib.Data.Rat.Sign.Typed.Compatibility
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Int.Arithmetic
import Purelib.Data.List.Map
import Purelib.Topology.Chain.PathBoundary
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring

/-! # Winding of the original directed graph-strip tangent boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

open Purelib.Algebra.Quadratic (Pair)
open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Polynomial.Dense.Rational.Pair.Path.Basic (PolynomialEdge)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.Data (Sign)
open Purelib.Data.Sign.Pair
open Purelib.Data.Rat.Sign.Typed.Compatibility (ofCoordinate_mul_pos_left)

variable {strip : GraphStrip} {parameter : Rational}

/-- Read the original cleared abscissa from the same quotient value and positive denominator scale. -/
private theorem cleared_real {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    prepared.edge.realPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).re :=
  congrArg (fun value : Pair Rational 1 => value.re) (prepared.value_eq 1 time defined)

/-- Positive denominator clearing preserves the lower-half-plane indicator of that same quotient point. -/
private theorem cleared_indicator {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (time : Rational) (defined : curve.denominatorAt time ≠ 0) :
    Cut.lowerIndicator (Sign.ofCoordinate (prepared.edge.imagPart.eval time)) =
      Cut.lowerIndicator (Sign.ofCoordinate (curve.point time).im) := by
  have real := congrArg (fun value : Pair Rational 1 => value.im) (prepared.value_eq 1 time defined)
  change prepared.edge.imagPart.eval time = (curve.denominatorAt time).normSq * (curve.point time).im at real
  rw [real, ofCoordinate_mul_pos_left _ _ (prepared.scale_positive time defined)]

/-- The actual unit curve scan retains its original endpoints zero and one. -/
public theorem comparison_unit {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (compared : Comparison prepared.edge parameter) :
    compared.interval.lower = 0 ∧ compared.interval.upper = 1 :=
  ⟨compared.start_eq.trans prepared.edge_start, compared.stop_eq.trans prepared.edge_stop⟩

/-- The complete original scan of a path in the closed right half-plane reads its two endpoint indicators. -/
private theorem right_crossings {edge : PolynomialEdge} (compared : Comparison edge parameter)
    (nonnegative : ∀ time, compared.interval.Contains time → 0 ≤ edge.realPart.eval time) :
    compared.traversal.crossings =
      Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval edge.start)) -
        Cut.lowerIndicator (Sign.ofCoordinate (edge.imagPart.eval edge.stop)) := by
  let cover := compared.traversal.cover
  have actual := cover.prefix_difference_of_real_nonnegative compared.interval.lower compared.interval.upper
    ⟨le_refl _, compared.interval.valid⟩ ⟨compared.interval.valid, le_refl _⟩ compared.interval.valid
    (fun time lower upper => nonnegative time ⟨lower, upper⟩)
  rw [cover.prefix_lower, cover.prefix_upper, compared.start_eq, compared.stop_eq] at actual
  have subZero (count : Int) : count - 0 = count := by cases count <;> rfl
  rw [subZero] at actual
  exact compared.traversal.crossings_eq.trans actual

/-- The complete original scan of a path in the closed left half-plane makes no turns through the positive cut. -/
private theorem left_crossings {edge : PolynomialEdge} (compared : Comparison edge parameter)
    (nonpositive : ∀ time, compared.interval.Contains time → edge.realPart.eval time ≤ 0) :
    compared.traversal.crossings = 0 := by
  let cover := compared.traversal.cover
  have actual := cover.prefix_difference_of_real_nonpositive compared.interval.lower compared.interval.upper
    ⟨le_refl _, compared.interval.valid⟩ ⟨compared.interval.valid, le_refl _⟩ compared.interval.valid
    (fun time lower upper => nonpositive time ⟨lower, upper⟩)
  rw [cover.prefix_lower, cover.prefix_upper] at actual
  have subZero (count : Int) : count - 0 = count := by cases count <;> rfl
  rw [subZero] at actual
  exact compared.traversal.crossings_eq.trans actual

/-- A nonnegative clearing factor preserves a nonpositive coordinate. -/
private theorem mul_nonpos {scale value : Rational} (nonnegative : 0 ≤ scale) (nonpositive : value ≤ 0) :
    scale * value ≤ 0 :=
  (Arithmetic.mul_le_mul_of_nonneg_left_direct nonpositive nonnegative).trans_eq (Fraction.Field.mul_zero_direct _)

/-- The native lower side is rightward, the two end sides vertical, and the upper side leftward. -/
private theorem side_real {side : Index} (saved : Side strip side) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (prepared : Prepared saved.differential.tangentCurve 0 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    if side = 0 then 0 ≤ prepared.edge.realPart.eval time else prepared.edge.realPart.eval time ≤ 0 := by
  let scale := (saved.differential.tangentCurve.denominatorAt time).normSq
  have defined := (saved.direction_valid regular proper expressions time lower upper).1
  have nonnegative : 0 ≤ scale := (prepared.scale_positive time defined).le
  have real := cleared_real prepared time defined
  rw [saved.differential.tangentCurve_point] at real
  have tangent := saved.tangent_components regular expressions time lower upper
  have indices : ∀ index : Index, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  rcases indices side with rfl | rfl | rfl | rfl
  · change 0 ≤ prepared.edge.realPart.eval time
    rw [real, tangent]
    exact Arithmetic.mul_nonneg_direct nonnegative (Arithmetic.sub_pos_direct proper).le
  · change prepared.edge.realPart.eval time ≤ 0
    rw [real, tangent.1, Fraction.Field.mul_zero_direct]
  · change prepared.edge.realPart.eval time ≤ 0
    rw [real, tangent]
    exact mul_nonpos nonnegative (Arithmetic.sub_neg_direct proper).le
  · change prepared.edge.realPart.eval time ≤ 0
    rw [real, tangent.1, Fraction.Field.mul_zero_direct]

/-- A real coordinate of an actual affine tangent connector is the convex combination of its endpoint coordinates. -/
private theorem corner_point_real (bank : Bank strip) (side : Index) (time : Rational) :
    ((cornerCurve bank side).point time).re =
      (1 - time) * ((bank.get side).differential.tangent 1).re +
        time * ((bank.get (next side)).differential.tangent 0).re := by
  rw [corner_point]
  change ((bank.get side).differential.tangent 1).re +
    time * (((bank.get (next side)).differential.tangent 0).re -
      ((bank.get side).differential.tangent 1).re) = _
  ring1

/-- Each original corner lies in the closed real half-plane of its neighboring nonvertical side. -/
private theorem corner_real (bank : Bank strip) (side : Index) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (prepared : Prepared (cornerCurve bank side) 0 1) (time : Rational)
    (lower : 0 ≤ time) (upper : time ≤ 1) :
    if side = 0 ∨ side = 3 then 0 ≤ prepared.edge.realPart.eval time else prepared.edge.realPart.eval time ≤ 0 := by
  let scale := ((cornerCurve bank side).denominatorAt time).normSq
  have defined := (corner_valid bank regular proper expressions side time).1
  have nonnegative : 0 ≤ scale := (prepared.scale_positive time defined).le
  have remaining : 0 ≤ 1 - time := Arithmetic.sub_nonneg_direct upper
  have endpoint : (0 : Rational) ≤ 1 := by decide
  have first := (bank.get side).tangent_components regular expressions 1 endpoint (le_refl _)
  have last := (bank.get (next side)).tangent_components regular expressions 0 (le_refl _) endpoint
  have real := (cleared_real prepared time defined).trans
    (congrArg (fun value : Rational => scale * value) (corner_point_real bank side time))
  have indices : ∀ index : Index, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide +kernel
  rcases indices side with rfl | rfl | rfl | rfl
  · change 0 ≤ prepared.edge.realPart.eval time
    rw [next_zero] at last real
    rewrite [real, first, last.1, Fraction.Field.mul_zero_direct, add_zero]
    exact Arithmetic.mul_nonneg_direct nonnegative
      (Arithmetic.mul_nonneg_direct remaining (Arithmetic.sub_pos_direct proper).le)
  · change prepared.edge.realPart.eval time ≤ 0
    rw [next_one] at last real
    rewrite [real, first.1, last, Fraction.Field.mul_zero_direct, zero_add]
    exact mul_nonpos nonnegative
      (mul_nonpos lower (Arithmetic.sub_neg_direct proper).le)
  · change prepared.edge.realPart.eval time ≤ 0
    rw [next_two] at last real
    rewrite [real, first, last.1, Fraction.Field.mul_zero_direct, add_zero]
    exact mul_nonpos nonnegative
      (mul_nonpos remaining (Arithmetic.sub_neg_direct proper).le)
  · change 0 ≤ prepared.edge.realPart.eval time
    rw [next_three] at last real
    rewrite [real, first.1, last, Fraction.Field.mul_zero_direct, zero_add]
    exact Arithmetic.mul_nonneg_direct nonnegative
      (Arithmetic.mul_nonneg_direct lower (Arithmetic.sub_pos_direct proper).le)

/-- Read the original quotient point against the included positive-real cut. -/
private def indicator (point : Canonical) : Int :=
  Cut.lowerIndicator (Sign.ofCoordinate point.im)

/-- The stored scan reads its parameter on the original unit clock. -/
private theorem in_unit {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (compared : Comparison prepared.edge parameter) {time : Rational}
    (inside : compared.interval.Contains time) : 0 ≤ time ∧ time ≤ 1 := by
  have ends := comparison_unit prepared compared
  exact ⟨ends.1 ▸ inside.1, ends.2 ▸ inside.2⟩

/-- For a right-half-plane curve, the original quotient endpoint indicators read the exact stored crossings. -/
private theorem right_curve {curve : RationalCurve} (prepared : Prepared curve 0 1)
    (compared : Comparison prepared.edge parameter)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 → curve.denominatorAt time ≠ 0)
    (side : ∀ time, compared.interval.Contains time → 0 ≤ prepared.edge.realPart.eval time) :
    compared.traversal.crossings = indicator (curve.point 0) - indicator (curve.point 1) := by
  have read := right_crossings compared side
  have ordered : (0 : Rational) ≤ 1 := by decide
  rw [prepared.edge_start, prepared.edge_stop, cleared_indicator prepared 0 (defined 0 (le_refl _) ordered),
    cleared_indicator prepared 1 (defined 1 ordered (le_refl _))] at read
  exact read

/-- All original side and corner scans of a regular strip cross the included cut once in total.

The incoming downward corner, lower side and outgoing upward corner stay in
the right half-plane. Their actual endpoint indicators telescope. The
other original occurrences remain in the left half-plane, including both
vertical sides on its boundary.
-/
public theorem crossings_eq_one (bank : Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (sides : ∀ side : Index, Prepared (bank.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve bank side) 0 1)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter) :
    (sideScans 0).traversal.crossings + (cornerScans 0).traversal.crossings +
      (sideScans 1).traversal.crossings + (cornerScans 1).traversal.crossings +
      (sideScans 2).traversal.crossings + (cornerScans 2).traversal.crossings +
      (sideScans 3).traversal.crossings + (cornerScans 3).traversal.crossings = 1 := by
  have sideRight := right_curve (sides 0) (sideScans 0)
    (fun time lower upper => ((bank.get 0).direction_valid regular proper expressions time lower upper).1)
    (fun time inside =>
      let held := in_unit (sides 0) (sideScans 0) inside
      side_real (bank.get 0) regular proper expressions (sides 0) time held.1 held.2)
  have sideLeft (side : Index) (other : side ≠ 0) : (sideScans side).traversal.crossings = 0 :=
    left_crossings (sideScans side) (fun time inside => by
      have held := in_unit (sides side) (sideScans side) inside
      have sign := side_real (bank.get side) regular proper expressions (sides side) time held.1 held.2
      rw [ite_eq_right other] at sign
      exact sign)
  have cornerRight (side : Index) (right : side = 0 ∨ side = 3) :
      (cornerScans side).traversal.crossings =
        indicator ((cornerCurve bank side).point 0) - indicator ((cornerCurve bank side).point 1) :=
    right_curve (corners side) (cornerScans side)
      (fun time _ _ => (corner_valid bank regular proper expressions side time).1)
      (fun time inside => by
        have held := in_unit (corners side) (cornerScans side) inside
        have sign := corner_real bank side regular proper expressions (corners side) time held.1 held.2
        rw [ite_eq_left right] at sign
        exact sign)
  have cornerLeft (side : Index) (other : ¬ (side = 0 ∨ side = 3)) :
      (cornerScans side).traversal.crossings = 0 :=
    left_crossings (cornerScans side) (fun time inside => by
      have held := in_unit (corners side) (cornerScans side) inside
      have sign := corner_real bank side regular proper expressions (corners side) time held.1 held.2
      rw [ite_eq_right other] at sign
      exact sign)
  have upEnds := corner_endpoints bank 0
  have downEnds := corner_endpoints bank 3
  have positiveUnit : (0 : Rational) ≤ 1 := by decide
  have up := (bank.get 1).tangent_components regular expressions 0 (le_refl _) positiveUnit
  have down := (bank.get 3).tangent_components regular expressions 1 positiveUnit (le_refl _)
  have upPositive : 0 < ((bank.get 1).differential.tangent 0).im :=
    (Side.height_pos regular 1 0 (le_refl _) positiveUnit).trans_eq up.2.symm
  have downNegative : ((bank.get 3).differential.tangent 1).im < 0 := by
    rw [down.2]
    have read := Arithmetic.neg_lt_neg_direct (Side.height_pos regular 3 1 positiveUnit (le_refl _))
    rw [show -(0 : Rational) = 0 by decide +kernel] at read
    exact read
  have upIndicator : indicator ((bank.get 1).differential.tangent 0) = 0 := by
    unfold indicator
    rw [Sign.ofCoordinate_of_pos upPositive]
    rfl
  have downIndicator : indicator ((bank.get 3).differential.tangent 1) = 1 := by
    unfold indicator
    rw [Sign.ofCoordinate_of_neg downNegative]
    rfl
  rw [sideRight, cornerRight 0 (.inl rfl), sideLeft 1 (by decide), cornerLeft 1 (by decide),
    sideLeft 2 (by decide), cornerLeft 2 (by decide), sideLeft 3 (by decide), cornerRight 3 (.inr rfl),
    upEnds.1, upEnds.2, downEnds.1, downEnds.2, next_zero, next_three, upIndicator, downIndicator,
    (bank.get 0).differential.tangentCurve_point, (bank.get 0).differential.tangentCurve_point]
  omega0

/-- The positively oriented strip word alternates each original side with its outgoing corner. -/
@[expose] public def word : List (Sum Index Index) :=
  [.inl 0, .inr 0, .inl 1, .inr 1, .inl 2, .inr 2, .inl 3, .inr 3]

/-- Read the original polynomial path associated with a directed side or corner occurrence. -/
@[expose] public def edgeAt (bank : Bank strip)
    (sides : ∀ side : Index, Prepared (bank.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve bank side) 0 1) :
    Sum Index Index → PolynomialEdge
  | .inl side => (sides side).edge
  | .inr side => (corners side).edge

/-- Read the original retained scan associated with a directed side or corner occurrence. -/
@[expose] public def scanAt (bank : Bank strip)
    (sides : ∀ side : Index, Prepared (bank.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve bank side) 0 1)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter) :
    (item : Sum Index Index) → Comparison (edgeAt bank sides corners item) parameter
  | .inl side => sideScans side
  | .inr side => cornerScans side

/-- The signed crossing fold of the original alternating side and corner word is one. -/
public theorem word_crossings_eq_one (bank : Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (sides : ∀ side : Index, Prepared (bank.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve bank side) 0 1)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter) :
    (word.map (fun item => (scanAt bank sides corners sideScans cornerScans item).traversal.crossings)).foldl
      Int.add 0 = 1 := by
  have count := crossings_eq_one bank regular proper expressions sides corners sideScans cornerScans
  change 0 + (sideScans 0).traversal.crossings + (cornerScans 0).traversal.crossings +
    (sideScans 1).traversal.crossings + (cornerScans 1).traversal.crossings +
    (sideScans 2).traversal.crossings + (cornerScans 2).traversal.crossings +
    (sideScans 3).traversal.crossings + (cornerScans 3).traversal.crossings = 1
  omega0

/-- Actual quotient incidence joins the original terminal and initial normalized scan samples. -/
public theorem join_scans {first second : RationalCurve} (left : Prepared first 0 1)
    (right : Prepared second 0 1) (leftScan : Comparison left.edge parameter)
    (rightScan : Comparison right.edge parameter) (leftDefined : first.denominatorAt 1 ≠ 0)
    (rightDefined : second.denominatorAt 0 ≠ 0) (incidence : first.point 1 = second.point 0) :
    leftScan.traversal.terminal.direction = rightScan.traversal.initial.direction := by
  have leftEnd := (comparison_unit left leftScan).2
  have rightStart := (comparison_unit right rightScan).1
  exact left.sample_direction_eq_of_point_eq right parameter _ _ leftScan.traversal.terminal
    rightScan.traversal.initial (leftEnd.symm ▸ leftDefined) (rightStart.symm ▸ rightDefined)
    (leftEnd.symm ▸ rightStart.symm ▸ incidence)

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

/-- Side-to-corner and corner-to-next-side joins give the closed original boundary word. -/
public theorem closed_word {Vertex : Type} (initial terminal : Sum Index Index → Vertex)
    (sideCorner : ∀ side, terminal (.inl side) = initial (.inr side))
    (cornerSide : ∀ side, terminal (.inr side) = initial (.inl (next side))) :
    PathEndpoints initial terminal word (initial (.inl 0)) (initial (.inl 0)) := by
  have prepend {item following : Sum Index Index} {remaining : List (Sum Index Index)}
      {finish : Vertex} (join : terminal item = initial following)
      (tail : PathEndpoints initial terminal remaining (initial following) finish) :
      PathEndpoints initial terminal (item :: remaining) (initial item) finish :=
    .cons (tail.castStart join.symm)
  have zero := cornerSide 0
  have one := cornerSide 1
  have two := cornerSide 2
  have three := cornerSide 3
  rw [next_zero] at zero
  rw [next_one] at one
  rw [next_two] at two
  rw [next_three] at three
  exact prepend (sideCorner 0) (prepend zero (prepend (sideCorner 1) (prepend one
    (prepend (sideCorner 2) (prepend two (prepend (sideCorner 3) (prepend three (.nil _))))))))

/-- The original strip boundary lifts to exactly one full positive turn.

Both direction and integer winding are determined by the actual cyclic
endpoints and the signed cut crossings of the eight retained scans.
-/
public theorem turns_eq_one (bank : Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (sides : ∀ side : Index, Prepared (bank.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve bank side) 0 1)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter) (positive : 0 < parameter) :
    Lifted.sum positive (fun item => (scanAt bank sides corners sideScans cornerScans item).traversal.turn) word =
      Lifted.integerTurns positive 1 := by
  let scans := scanAt bank sides corners sideScans cornerScans
  let initial (item : Sum Index Index) := (scans item).traversal.initial.direction
  let terminal (item : Sum Index Index) := (scans item).traversal.terminal.direction
  have ordered : (0 : Rational) ≤ 1 := by decide
  have sideCorner (side : Index) : terminal (.inl side) = initial (.inr side) :=
    join_scans (sides side) (corners side) (sideScans side) (cornerScans side)
      ((bank.get side).direction_valid regular proper expressions 1 ordered (le_refl _)).1
      (corner_valid bank regular proper expressions side 0).1 (corner_joins bank side).1
  have cornerSide (side : Index) : terminal (.inr side) = initial (.inl (next side)) :=
    join_scans (corners side) (sides (next side)) (cornerScans side) (sideScans (next side))
      (corner_valid bank regular proper expressions side 1).1
      ((bank.get (next side)).direction_valid regular proper expressions 0 (le_refl _) ordered).1
      (corner_joins bank side).2
  have closed := closed_word initial terminal sideCorner cornerSide
  have read := word_crossings_eq_one bank regular proper expressions sides corners sideScans cornerScans
  have composed := Comparison.sum_initial_compose_turn scans positive word closed
  rw [read] at composed
  exact Lifted.compose_left_cancel (Lifted.positiveTurn positive (initial (.inl 0))) _ _ composed

/-- A second joined scan bank with the same crossing on each original occurrence has the same full strip turn.

The second bank may have different polynomial paths and independent
normalization samples. Genuine cyclic endpoint joins cancel its own anchors,
and the occurrence-wise crossing identities transport the exact native count.
-/
public theorem framed_turns_eq_one (bank : Bank strip) (regular : strip.Regular)
    (proper : strip.horizontal.lower < strip.horizontal.upper) (expressions : RationalMap.Expressions strip.forward)
    (sides : ∀ side : Index, Prepared (bank.get side).differential.tangentCurve 0 1)
    (corners : ∀ side : Index, Prepared (cornerCurve bank side) 0 1)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter) (positive : 0 < parameter)
    {edges : Sum Index Index → PolynomialEdge} (scans : ∀ item, Comparison (edges item) parameter)
    (sideCorner : ∀ side, (scans (.inl side)).traversal.terminal.direction =
      (scans (.inr side)).traversal.initial.direction)
    (cornerSide : ∀ side, (scans (.inr side)).traversal.terminal.direction =
      (scans (.inl (next side))).traversal.initial.direction)
    (crossings : ∀ item, (scans item).traversal.crossings =
      (scanAt bank sides corners sideScans cornerScans item).traversal.crossings) :
    Lifted.sum positive (fun item => (scans item).traversal.turn) word = Lifted.integerTurns positive 1 := by
  let initial (item : Sum Index Index) := (scans item).traversal.initial.direction
  let terminal (item : Sum Index Index) := (scans item).traversal.terminal.direction
  let original := scanAt bank sides corners sideScans cornerScans
  have read := word_crossings_eq_one bank regular proper expressions sides corners sideScans cornerScans
  have same : (word.map (fun item => (scans item).traversal.crossings)) =
      word.map (fun item => (original item).traversal.crossings) :=
    Purelib.Data.List.Map.map_congr_left (fun item _ => crossings item)
  have composed := Comparison.sum_initial_compose_turn scans positive word
    (closed_word initial terminal sideCorner cornerSide)
  rw [same, read] at composed
  exact Lifted.compose_left_cancel (Lifted.positiveTurn positive (initial (.inl 0))) _ _ composed

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
