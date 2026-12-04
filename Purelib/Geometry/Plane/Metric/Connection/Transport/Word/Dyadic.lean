module

public import Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bounds
import Purelib.Geometry.Plane.Metric.Connection.Transport.Step.Refinement
public import Purelib.Approximation.Gaussian.Geometric.Refinement
public import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Geometric.DyadicCount
public import Purelib.Integration.Partition.Uniform.Grid
import Purelib.Algebra.Semiring.Normalization
import Purelib.Algebra.Quadratic.Pair.Norm.Positive
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Tactic.Ring
import Purelib.Data.List.OfFn.Basic

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Finite dyadic refinement of retained connection-step words

Each advance consumes the supplied bank and constructs only its actual
successive children. Original interval chains, first-child values and
midpoint values retain their ownership through every finite stage. Genuine
quotient bounds pay the actual dyadic count, then adjacent comparisons give
all-later coherence and a finite positive-request payment.
-/

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Data.List
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Algebra
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}

namespace Bank

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}
  {product : Multiplication}

/-- Advance the actual supplied bank through the requested finite number of original bisections.

The recursive call retains the supplied bank. Each new stage consumes that
actual preceding bank; its first children reuse their original parent values
and each second child computes its midpoint values exactly once.
-/
@[expose] def advance (bank :
    Bank scale path source coefficient rotationFactory product normalizerFamily) :
    Nat → Bank scale path source coefficient rotationFactory product normalizerFamily
  | 0 => bank
  | count + 1 => (advance bank count).refine

/-- Advancing zero times returns the exact supplied bank and all its original caches. -/
theorem advance_zero (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) :
  bank.advance 0 = bank := rfl

/-- The next finite stage is the actual refinement of the preceding retained stage. -/
theorem advance_succ (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) (count
  : Nat) :
    bank.advance (count + 1) = (bank.advance count).refine := rfl

/-- Continuing from a retained stage produces the same finite tail as the original ordered advancement. -/
theorem advance_add (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) (first
  : Nat) : ∀ later,
    (bank.advance first).advance later = bank.advance (first + later)
  | 0 => rfl
  | later + 1 => by
      dsimp only [advance]
      rewrite [advance_add bank first later]
      rfl

/-- Original bisection halves the width of every actual ordered parent occurrence. -/
theorem refineEntries_width {width : Rational} : ∀ entries : List (Entry scale path source coefficient
  rotationFactory normalizerFamily),
    (∀ entry ∈ entries, entry.interval.finish - entry.interval.start = width) →
      ∀ child ∈ refineEntries entries, child.interval.finish - child.interval.start = width / 2
  | [], _, _, member => by nomatch member
  | entry :: tail, widths, child, member => by
      dsimp only [refineEntries] at member
      rcases Membership.mem_cons.mp member with first | rest
      · cases first
        change Interval.midpoint entry.interval - entry.interval.start = width / 2
        exact (Interval.midpoint_widths entry.interval).1.trans
          (congrArg (· / 2) (widths entry (List.mem_cons_self ..)))
      · rcases Membership.mem_cons.mp rest with second | rest
        · cases second
          change entry.interval.finish - Interval.midpoint entry.interval = width / 2
          exact (Interval.midpoint_widths entry.interval).2.trans
            (congrArg (· / 2) (widths entry (List.mem_cons_self ..)))
        · exact refineEntries_width tail
            (fun other member => widths other (List.mem_cons_of_mem entry member)) child rest

/-- The actual finite inventory doubles at every retained refinement, including repeated original occurrences. -/
theorem advance_length (bank : Bank scale path source coefficient rotationFactory product normalizerFamily) : ∀ depth,
    (bank.advance depth).entries.length = 2 ^ depth * bank.entries.length
  | 0 => by change bank.entries.length = 1 * bank.entries.length; exact (Nat.one_mul _).symm
  | depth + 1 => by
      rewrite [advance_succ, refine_entries, refineEntries_length, advance_length, Nat.pow_succ]
      calc
        _ = (2 * 2 ^ depth) * bank.entries.length := (Nat.mul_assoc _ _ _).symm
        _ = _ := congrArg (· * bank.entries.length) (Nat.mul_comm _ _)

/-- Every original dyadic child keeps the actual initial bank's enclosing domain witnesses. -/
theorem advance_within (bank : Bank scale path source coefficient rotationFactory product normalizerFamily)
  (lower upper : Rational)
    (within : ∀ entry ∈ bank.entries, entry.interval.Within lower upper) : ∀ depth,
    ∀ entry ∈ (bank.advance depth).entries, entry.interval.Within lower upper
  | 0 => within
  | depth + 1 => refineEntries_within _ (advance_within bank lower upper within depth)

/-- A retained bank whose actual occurrence intervals lie in the producer's domain. -/
abbrev Bounded (lower upper : Rational) :=
  {bank : Bank scale path source coefficient rotationFactory product normalizerFamily //
    ∀ entry ∈ bank.entries, entry.interval.Within lower upper}

/-- Advance the actual bounded bank using the same per-start producer at every midpoint.

Each successor consumes the preceding bank and its proved domain invariant;
the original bank and its existing caches are not reconstructed.
-/
@[expose] def advanceWith {lower upper : Rational}
    (bank : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper) :
    Nat → Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper
  | 0 => bank
  | count + 1 =>
    let previous := advanceWith bank factory count
    previous.val.refineWith factory previous.property

/-- Continuing a producer-aware bank uses its retained preceding stage. -/
theorem advanceWith_add {lower upper : Rational}
    (bank : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (first : Nat) : ∀ later,
    advanceWith (advanceWith bank factory first) factory later = advanceWith bank factory (first + later)
  | 0 => rfl
  | later + 1 => by
    exact congrArg (fun previous => previous.val.refineWith factory previous.property)
      (advanceWith_add bank factory first later)

/-- Each actual producer-supplied child has half its parent's common width. -/
theorem refineEntriesWith_width {lower upper width : Rational}
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper) :
    ∀ (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
      (within : ∀ entry ∈ entries, entry.interval.Within lower upper),
    (∀ entry ∈ entries, entry.interval.finish - entry.interval.start = width) →
      ∀ child ∈ (refineEntriesWith factory entries within).val,
        child.interval.finish - child.interval.start = width / 2
  | [], _, _, _, member => by nomatch member
  | entry :: tail, within, widths, child, member => by
      rw [refineEntriesWith_cons] at member
      rcases Membership.mem_cons.mp member with first | rest
      · cases first
        change Interval.midpoint entry.interval - entry.interval.start = width / 2
        exact (Interval.midpoint_widths entry.interval).1.trans
          (congrArg (· / 2) (widths entry (List.mem_cons_self ..)))
      · rcases Membership.mem_cons.mp rest with second | rest
        · cases second
          change entry.interval.finish - Interval.midpoint entry.interval = width / 2
          exact (Interval.midpoint_widths entry.interval).2.trans
            (congrArg (· / 2) (widths entry (List.mem_cons_self ..)))
        · exact refineEntriesWith_width factory tail _
            (fun other member => widths other (List.mem_cons_of_mem entry member)) child rest

/-- Producer-aware refinement preserves the ordered interval chain of its actual entries. -/
theorem refineEntriesWith_chain {lower upper : Rational}
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (start finish : Rational)
    (entries : List (Entry scale path source coefficient rotationFactory normalizerFamily))
    (within : ∀ entry ∈ entries, entry.interval.Within lower upper)
    (chain : Interval.Chain start finish (entries.map Entry.interval)) :
    Interval.Chain start finish ((refineEntriesWith factory entries within).val.map Entry.interval) := by
  induction entries generalizing start with
  | nil => exact chain
  | cons entry tail induction =>
      rw [refineEntriesWith_cons]
      rcases entry with ⟨⟨first, last⟩, values⟩
      change Interval.Chain start finish (⟨first, last⟩ :: tail.map Entry.interval) at chain
      cases chain with
      | cons rest => exact .cons (.cons (induction last _ rest))

/-- All actual producer-aware stages retain the original ordered interval chain. -/
theorem advanceWith_chain {lower upper : Rational}
    (bank : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (start finish : Rational) (chain : Interval.Chain start finish (bank.val.entries.map Entry.interval)) :
    ∀ depth, Interval.Chain start finish ((advanceWith bank factory depth).val.entries.map Entry.interval)
  | 0 => chain
  | depth + 1 => refineEntriesWith_chain factory start finish _ _
      (advanceWith_chain bank factory start finish chain depth)

/-- Each occurrence in an actual producer-aware stage has the corresponding dyadic width. -/
theorem advanceWith_width {lower upper : Rational}
    (bank : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (widths : ∀ entry ∈ bank.val.entries, entry.interval.finish - entry.interval.start = 1) :
    ∀ depth, ∀ entry ∈ (advanceWith bank factory depth).val.entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth
  | 0, entry, member => widths entry member
  | depth + 1, entry, member => by
      have width := refineEntriesWith_width factory _ _ (advanceWith_width bank factory widths depth) entry member
      exact width.trans (by rewrite [pow_succ, Fraction.Field.div_eq_mul_inv_direct]; rfl)

/-- Every finite original dyadic inventory preserves the exact retained start-to-finish chain. -/
theorem advance_chain (bank : Bank scale path source coefficient rotationFactory product normalizerFamily)
  (start finish : Rational)
    (chain : Interval.Chain start finish (bank.entries.map Entry.interval)) : ∀ depth,
    Interval.Chain start finish ((bank.advance depth).entries.map Entry.interval)
  | 0 => chain
  | depth + 1 => refineEntries_chain _ _ _ (advance_chain bank start finish chain depth)

/-- Actual parent bisections give the displayed dyadic width on every retained occurrence. -/
theorem advance_width (bank : Bank scale path source coefficient rotationFactory product normalizerFamily)
    (widths : ∀ entry ∈ bank.entries, entry.interval.finish - entry.interval.start = 1) : ∀ depth,
    ∀ entry ∈ (bank.advance depth).entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth
  | 0, entry, member => widths entry member
  | depth + 1, entry, member => by
      have width := refineEntries_width _ (advance_width bank widths depth) entry member
      exact width.trans (by rewrite [pow_succ, Fraction.Field.div_eq_mul_inv_direct]; rfl)

end Bank

/-- The retained dyadic width is nonnegative and at most the original unit width. -/
theorem dyadic_width_bounds (depth : Nat) :
    0 ≤ (1 / 2 : Rational) ^ depth ∧ (1 / 2 : Rational) ^ depth ≤ 1 := by
  constructor
  · exact Arithmetic.pow_nonneg_direct (by decide) depth
  · have bound := Arithmetic.pow_le_pow_direct (show (0 : Rational) ≤ 1 / 2 by decide)
      (show (1 / 2 : Rational) ≤ 1 by decide) depth
    exact bound.trans_eq (one_pow depth)

/-- The squared actual dyadic width is the original quarter-radius schedule with unit scale. -/
theorem dyadic_width_square (depth : Nat) :
    ((1 / 2 : Rational) ^ depth) ^ 2 = quarterRadius 1 depth := by
  rewrite [quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
  exact Dyadic.half_pow_sq depth

/-- A genuine local refinement error on a unit-bounded width is paid by its fourth power. -/
theorem refinementBound_le_fourth {width floor secantBound valueBound : Rational}
    (widthNonnegative : 0 ≤ width) (widthLe : width ≤ 1) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    refinementBound width floor secantBound valueBound ≤
      (8 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3)) * width ^ 4 := by
  have halfLe := Field.divide_le_self widthNonnegative (show (1 : Rational) ≤ 2 by decide)
  have quarterLe := Field.divide_le_self widthNonnegative (show (1 : Rational) ≤ 4 by decide)
  have halfNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 2 by decide)
  have quarterNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 4 by decide)
  have h2 := Arithmetic.pow_le_pow_direct halfNonnegative halfLe 2
  have q2 := Arithmetic.pow_le_pow_direct quarterNonnegative quarterLe 2
  have q4 := Arithmetic.pow_le_pow_direct quarterNonnegative quarterLe 4
  have w2 := (Arithmetic.pow_le_pow_direct widthNonnegative widthLe 2).trans_eq (one_pow 2)
  have first := Arithmetic.mul_le_mul_direct q2 h2 (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.sq_nonneg_direct _)
  have second := Arithmetic.mul_le_mul_direct h2 q4 (Arithmetic.pow_nonneg_direct quarterNonnegative 4)
    (Arithmetic.sq_nonneg_direct _)
  have sixth := Arithmetic.mul_le_mul_of_nonneg_right_direct w2
    (Arithmetic.pow_nonneg_direct widthNonnegative 4)
  have firstScale := Field.div_nonneg_direct secantNonnegative
    (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)
  have secondScale := Arithmetic.pow_nonneg_direct
    (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct first firstScale)
      (Arithmetic.mul_le_mul_of_nonneg_right_direct (second.trans sixth) secondScale))
    (show (0 : Rational) ≤ 8 by decide)
  exact paid.trans_eq (by ring1)

/-- The original coefficient bounds determine the actual uniform word movement scale. -/
@[expose] def refinementScale (floor secantBound valueBound : Rational) : Rational :=
  8 * (secantBound / (floor * floor) + (valueBound / floor) ^ 3)

/-- Genuine positive denominator and nonnegative numerator bounds make the word scale nonnegative. -/
theorem refinementScale_nonnegative {floor secantBound valueBound : Rational} (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    0 ≤ refinementScale floor secantBound valueBound :=
  Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.add_le_add_direct
    (Field.div_nonneg_direct secantNonnegative
      (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le))
    (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3))

/-- The actual squared dyadic count cancels two of the four genuine local width factors. -/
theorem dyadic_count_fourth (movement : Rational) (depth : Nat) :
    ((2 ^ depth : Nat) : Rational) * (((2 ^ depth : Nat) : Rational) *
      (movement * ((1 / 2 : Rational) ^ depth) ^ 4)) = quarterRadius movement depth := by
  have localRadius : quarterRadius (movement * ((1 / 2 : Rational) ^ depth) ^ 2) depth =
      movement * ((1 / 2 : Rational) ^ depth) ^ 4 := by
    rewrite [quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq]
    ring1
  calc
    _ = ((2 ^ depth : Nat) : Rational) * (((2 ^ depth : Nat) : Rational) *
        quarterRadius (movement * ((1 / 2 : Rational) ^ depth) ^ 2) depth) := by
      rewrite [localRadius]
      rfl
    _ = movement * ((1 / 2 : Rational) ^ depth) ^ 2 := DyadicCount.dyadic_count_cancel _ _
    _ = _ := by rewrite [quarterRadius_eq_mul_pow, Dyadic.half_pow_sq]; rfl

/-- Whole-unit-interval certificates retain the actual quotient expression and its genuine domain and bounds. -/
@[expose] def UnitBounds (scale : RationalFunction 2) (map : RationalMap) (expression : RationalPolynomial)
    (floor secantBound valueBound : Rational) : Prop :=
  0 < floor ∧ 0 ≤ secantBound ∧ 0 ≤ valueBound ∧
    (∀ time, 0 ≤ time → time ≤ 1 → Step.Domain scale map time) ∧
    (∀ first second, 0 ≤ first → first ≤ 1 → 0 ≤ second → second ≤ 1 →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound) ∧
    (∀ time, 0 ≤ time → time ≤ 1 →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound)

namespace Entry

/-- Whole-unit quotient witnesses pay an actual original parent occurrence's complete two-child refinement. -/
theorem refinement_unit_le (entry : Entry scale path source) (within : entry.interval.Within 0 1)
    (width : Rational) (widthBound : entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (entry.rotation - entry.refine.1.rotation * entry.refine.2.rotation).normSq ≤
      refinementBound width floor secantBound valueBound := by
  have middle := within.midpoint
  have localBound := entry.refinement_le
    (bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2))
    (bounds.2.2.2.1 _ middle.1 middle.2)
    (bounds.2.2.2.1 _ (within.1.trans within.2.1) within.2.2)
    expression original floor secantBound valueBound
    (bounds.2.2.2.2.1 _ _ middle.1 middle.2 within.1 (within.2.1.trans within.2.2))
    (bounds.2.2.2.2.2 _ within.1 (within.2.1.trans within.2.2))
    (bounds.2.2.2.2.2 _ middle.1 middle.2)
  exact localBound.trans (refinementBound_mono (Arithmetic.sub_nonneg_direct within.2.1)
    widthBound bounds.1 bounds.2.1 bounds.2.2.1)

/-- The actual retained right-child reading at any admitted interior time has the same genuine refinement allowance.

The parent and midpoint quotient observations come from the original
whole-unit secant/value certificates. Actual right-half membership bounds
the truncated circle angles; it does not replace the original finish time
in an endpoint-only estimate.
-/
theorem refinement_right_unit_le (entry : Entry scale path source) (within : entry.interval.Within 0 1)
    (time width : Rational) (lower : Interval.midpoint entry.interval ≤ time)
    (upper : time ≤ entry.interval.finish) (widthBound : entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (entry.values.rotation.point time - entry.refine.1.rotation * entry.refine.2.values.rotation.point time).normSq ≤
      refinementBound width floor secantBound valueBound := by
  have middle := within.midpoint
  have startDomain := bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2)
  have middleDomain := bounds.2.2.2.1 _ middle.1 middle.2
  have midpoint : Interval.midpoint entry.interval =
      entry.interval.start + (entry.interval.finish - entry.interval.start) / 2 := by
    calc
      _ = entry.interval.start + (Interval.midpoint entry.interval - entry.interval.start) := by ring1
      _ = _ := congrArg (entry.interval.start + ·) (Interval.midpoint_widths entry.interval).1
  have variation := Step.angular_variation_bound scale path source (Interval.midpoint entry.interval)
    entry.interval.start middleDomain startDomain expression original floor secantBound
    (bounds.2.2.2.2.1 _ _ middle.1 middle.2 within.1 (within.2.1.trans within.2.2))
  rewrite [(Interval.midpoint_widths entry.interval).1] at variation
  have paid := Step.rotation_right_le
    (Conformal.Square.curveAngular scale source entry.interval.start)
    (Conformal.Square.curveAngular scale source (Interval.midpoint entry.interval))
    entry.interval.start (Interval.midpoint entry.interval) time
    (entry.interval.finish - entry.interval.start) (secantBound / (floor * floor)) (valueBound / floor)
    (Arithmetic.sub_nonneg_direct within.2.1) midpoint lower
    (upper.trans_eq (show entry.interval.finish =
      entry.interval.start + (entry.interval.finish - entry.interval.start) by ring1)) variation
    (Field.div_nonneg_direct bounds.2.1 (Arithmetic.mul_nonneg_direct bounds.1.le bounds.1.le))
    (Field.div_nonneg_direct bounds.2.2.1 bounds.1.le)
    (Step.angular_value_bound scale path source entry.interval.start startDomain expression original floor valueBound
      (bounds.2.2.2.2.2 _ within.1 (within.2.1.trans within.2.2)))
    (Step.angular_value_bound scale path source (Interval.midpoint entry.interval) middleDomain
      expression original floor valueBound (bounds.2.2.2.2.2 _ middle.1 middle.2))
  have actual : (entry.values.rotation.point time -
      entry.refine.1.rotation * entry.refine.2.values.rotation.point time).normSq ≤
      refinementBound (entry.interval.finish - entry.interval.start) floor secantBound valueBound := by
    dsimp only [Entry.rotation]
    rewrite [entry.values.rotation_eq, entry.refine.1.values.rotation_eq, entry.refine.2.values.rotation_eq]
    exact paid
  exact actual.trans (refinementBound_mono (Arithmetic.sub_nonneg_direct within.2.1)
    widthBound bounds.1 bounds.2.1 bounds.2.2.1)

end Entry

namespace Bank

variable {coefficient : Rational → Rational} {rotationFactory : Rational → Rational → RationalCurve}
  {normalizerFamily : Rational → RationalMap}
  {product : Multiplication}

/-- Adopt the same original starting step values in the original uniform grid's one unit interval. -/
@[expose] def ofUnit (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (product : Multiplication := (· * ·)) :
    Bank scale path source coefficient rotationFactory product normalizerFamily :=
  ofEntries scale path source [Entry.ofNormalizerValues scale path source
      normalizerFamily Grid.unitInterval values] product

/-- The retained unit seed has one original occurrence. -/
theorem ofUnit_length (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (product : Multiplication := (· * ·)) :
    (ofUnit values product).entries.length = 1 := rfl

/-- The actual original unit seed lies inside the original unit domain. -/
theorem ofUnit_within (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (product : Multiplication := (· * ·)) :
    ∀ entry ∈ (ofUnit values product).entries, entry.interval.Within 0 1 := by
  intro entry member
  rcases Membership.mem_cons.mp member with same | impossible
  · cases same
    change Grid.unitInterval.Within 0 1
    rewrite [Interval.Within, Grid.unitInterval_endpoints.1, Grid.unitInterval_endpoints.2]
    exact ⟨Fraction.Order.Basic.le_refl _, (by decide), Fraction.Order.Basic.le_refl _⟩
  · nomatch impossible

/-- Refining actual occurrences preserves their respective closed unit halves. -/
theorem refineEntries_midpoint : ∀ entries : List (Entry scale path source coefficient
    rotationFactory normalizerFamily),
    (∀ entry ∈ entries, entry.interval.Within 0 (1 / 2) ∨ entry.interval.Within (1 / 2) 1) →
    ∀ entry ∈ refineEntries entries,
      entry.interval.Within 0 (1 / 2) ∨ entry.interval.Within (1 / 2) 1
  | [], _, _, member => by nomatch member
  | entry :: tail, halves, child, member => by
      dsimp only [refineEntries] at member
      rcases Membership.mem_cons.mp member with first | rest
      · cases first
        rcases halves entry (List.mem_cons_self ..) with left | right
        · exact Or.inl (entry.refine_within left).1
        · exact Or.inr (entry.refine_within right).1
      · rcases Membership.mem_cons.mp rest with second | rest
        · cases second
          rcases halves entry (List.mem_cons_self ..) with left | right
          · exact Or.inl (entry.refine_within left).2
          · exact Or.inr (entry.refine_within right).2
        · exact refineEntries_midpoint tail
            (fun other member => halves other (List.mem_cons_of_mem entry member)) child rest

/-- Every actual positive-depth row of the original unit bank lies in one closed half.

The first refinement shares the midpoint between its children. Later stages
retain each child's half by the original refinement containment laws.
-/
theorem ofUnit_advance_midpoint
    (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (product : Multiplication) (depth : Nat) (positive : 1 ≤ depth) :
    ∀ entry ∈ ((ofUnit values product).advance depth).entries,
      entry.interval.Within 0 (1 / 2) ∨ entry.interval.Within (1 / 2) 1 := by
  have first : ∀ entry ∈ ((ofUnit values product).advance 1).entries,
      entry.interval.Within 0 (1 / 2) ∨ entry.interval.Within (1 / 2) 1 := by
    intro entry member
    change entry ∈ [_, _] at member
    rcases Membership.mem_cons.mp member with left | rest
    · cases left
      left
      change (Interval.splitAt Grid.unitInterval (Interval.midpoint Grid.unitInterval)).1.Within 0 (1 / 2)
      rw [Interval.Within, Interval.splitAt, Interval.midpoint_eq,
        Grid.unitInterval_endpoints.1, Grid.unitInterval_endpoints.2]
      decide
    · rcases Membership.mem_cons.mp rest with right | impossible
      · cases right
        right
        change (Interval.splitAt Grid.unitInterval (Interval.midpoint Grid.unitInterval)).2.Within (1 / 2) 1
        rw [Interval.Within, Interval.splitAt, Interval.midpoint_eq,
          Grid.unitInterval_endpoints.1, Grid.unitInterval_endpoints.2]
        decide
      · nomatch impossible
  cases depth with
  | zero => nomatch positive
  | succ depth =>
      induction depth with
      | zero => exact first
      | succ depth ih =>
          exact refineEntries_midpoint _ (ih (Nat.succ_le_succ (Nat.zero_le depth)))

/-- The actual original seed width is one. -/
theorem ofUnit_width (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (product : Multiplication := (· * ·)) :
    ∀ entry ∈ (ofUnit values product).entries, entry.interval.finish - entry.interval.start = 1 := by
  intro entry member
  rcases Membership.mem_cons.mp member with same | impossible
  · cases same
    change Grid.unitInterval.finish - Grid.unitInterval.start = 1
    rewrite [Grid.unitInterval_endpoints.1, Grid.unitInterval_endpoints.2]
    decide
  · nomatch impossible

/-- The original unit seed is the genuine single-interval chain between zero and one. -/
theorem ofUnit_chain (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (product : Multiplication := (· * ·)) :
    Interval.Chain 0 1 ((ofUnit values product).entries.map Entry.interval) := by
  change Interval.Chain 0 1 [Grid.unitInterval]
  have reading : Grid.unitInterval = ⟨0, 1⟩ := by
    cases original : Grid.unitInterval with
    | mk first last =>
        have first_eq := original ▸ Grid.unitInterval_endpoints.1
        have last_eq := original ▸ Grid.unitInterval_endpoints.2
        change first = 0 at first_eq
        change last = 1 at last_eq
        cases first_eq
        cases last_eq
        rfl
  rewrite [reading]
  exact .cons (.nil 1)

/-- Actual retained coarse and fine banks receive the original quarter-radius bound from genuine dyadic geometry. -/
theorem adjacent_le (seed : Bank scale path source)
    (count : seed.entries.length = 1)
    (within : ∀ entry ∈ seed.entries, entry.interval.Within 0 1)
    (widths : ∀ entry ∈ seed.entries, entry.interval.finish - entry.interval.start = 1)
    (coarse fine : Bank scale path source) (depth : Nat)
    (coarseOriginal : coarse.entries = (seed.advance depth).entries)
    (fineOriginal : fine.entries = refineEntries coarse.entries)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (coarse.cached.rotationProduct - fine.cached.rotationProduct).normSq ≤
      quarterRadius (refinementScale floor secantBound valueBound) depth := by
  have actualWithin : ∀ entry ∈ coarse.entries, entry.interval.Within 0 1 :=
    coarseOriginal.symm ▸ seed.advance_within 0 1 within depth
  have actualWidths : ∀ entry ∈ coarse.entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth :=
    coarseOriginal.symm ▸ seed.advance_width widths depth
  have actualCount : coarse.entries.length = 2 ^ depth := by
    rewrite [coarseOriginal, advance_length, count, Nat.mul_one]
    rfl
  have localBound := coarse.refinement_rotation_le fine fineOriginal 0 1 ((1 / 2 : Rational) ^ depth)
    actualWithin (fun entry member => (actualWidths entry member).le) bounds.2.2.2.1
    expression original floor secantBound valueBound bounds.1 bounds.2.1 bounds.2.2.1
    bounds.2.2.2.2.1 bounds.2.2.2.2.2
  have widthBound := dyadic_width_bounds depth
  have fourth := refinementBound_le_fourth widthBound.1 widthBound.2 bounds.1 bounds.2.1 bounds.2.2.1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length)))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le coarse.entries.length))
  apply localBound.trans (paid.trans_eq ?_)
  rewrite [actualCount]
  exact dyadic_count_fourth _ _

/-- The supplied original bank function retains exactly the actual unit seed's ordered dyadic occurrence inventories. -/
@[expose] def UnitStages (values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily)

    (banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily) : Prop :=
  ∀ depth, (banks depth).entries = ((ofUnit values product).advance depth).entries

/-- Original unit-seed stage inventories at an actual retained starting index.

This exact proposition view differs from `UnitStages` by retaining the
original finite origin. It permits a supplied family to start at a saved
paid bank instead of rebuilding the earlier seed stages.
-/
@[expose] def UnitStagesFrom (values :
    At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily) (origin : Nat)

    (banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily) : Prop :=
  ∀ depth, (banks depth).entries = ((ofUnit values product).advance (origin + depth)).entries

/-- The original zero-based unit-stage witness adopts the same supplied family at origin zero. -/
theorem UnitStages.fromZero {values : At scale path source Grid.unitInterval coefficient rotationFactory
      normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    (stages : UnitStages values banks) : UnitStagesFrom values 0 banks := by
  intro depth
  exact (stages depth).trans
    (congrArg (fun index => ((ofUnit values product).advance index).entries) (Nat.zero_add depth).symm)

namespace UnitStagesFrom

/-- Adopt the supplied actual continuation banks from the same saved original bank and its original seed equation. -/
theorem ofAdvance {values :
    At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {saved : Bank scale path source coefficient rotationFactory product normalizerFamily} {origin : Nat}
    (originalSaved : saved = (ofUnit values product).advance origin)
    (banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily)
    (original : ∀ depth, banks depth = saved.advance depth) : UnitStagesFrom values origin banks := by
  intro depth
  apply (congrArg Bank.entries (original depth)).trans
  rewrite [originalSaved, advance_add]
  rfl

/-- The supplied offset stages retain their actual original consecutive parent-to-child inventory. -/
theorem refine_entries {values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    {origin : Nat} (stages : UnitStagesFrom values origin banks) (depth : Nat) :
    (banks (depth + 1)).entries = refineEntries (banks depth).entries := by
  calc
    _ = ((ofUnit values product).advance (origin + (depth + 1))).entries := stages _
    _ = refineEntries ((ofUnit values product).advance (origin + depth)).entries := rfl
    _ = _ := congrArg refineEntries (stages depth).symm

/-- Each supplied offset-stage bank keeps the original unit endpoint chain. -/
theorem chain {values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    {origin : Nat} (stages : UnitStagesFrom values origin banks) (depth : Nat) :
    Interval.Chain 0 1 ((banks depth).entries.map Entry.interval) := by
  rewrite [stages depth]
  exact (ofUnit values product).advance_chain 0 1 (ofUnit_chain values product) (origin + depth)

/-- Every supplied offset-stage occurrence keeps its actual original whole-unit physical bounds. -/
theorem within {values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    {origin : Nat} (stages : UnitStagesFrom values origin banks) (depth : Nat) :
    ∀ entry ∈ (banks depth).entries, entry.interval.Within 0 1 := by
  rewrite [stages depth]
  exact (ofUnit values product).advance_within 0 1 (ofUnit_within values product) (origin + depth)

end UnitStagesFrom

/-- The same supplied original consecutive stages retain their actual parent-to-child occurrence inventory. -/
theorem UnitStages.refine_entries {values : At scale path source Grid.unitInterval coefficient rotationFactory
      normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    (stages : UnitStages values banks) (depth : Nat) :
    (banks (depth + 1)).entries = refineEntries (banks depth).entries := by
  calc
    _ = ((ofUnit values product).advance (depth + 1)).entries := stages _
    _ = refineEntries ((ofUnit values product).advance depth).entries := rfl
    _ = _ := congrArg refineEntries (stages depth).symm

/-- The actual supplied stage banks have adjacent whole-word bounds derived from their original unit seed. -/
theorem UnitStages.adjacent {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} (stages : UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    Gaussian.Norm.Basic.normSq ((banks (depth + 1)).cached.rotationProduct - (banks depth).cached.rotationProduct) ≤
      quarterRadius (refinementScale floor secantBound valueBound) depth := by
  have actualFine := stages.refine_entries depth
  have paid := (ofUnit values).adjacent_le (ofUnit_length values) (ofUnit_within values) (ofUnit_width values)
    (banks depth) (banks (depth + 1)) depth (stages depth) actualFine
    expression original floor secantBound valueBound bounds
  have reverse : Gaussian.Norm.Basic.normSq
      ((banks (depth + 1)).cached.rotationProduct - (banks depth).cached.rotationProduct) =
      ((banks depth).cached.rotationProduct - (banks (depth + 1)).cached.rotationProduct).normSq := by
    dsimp only [Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  exact reverse.trans_le paid

/-- Adopt the actual retained stage banks as the original geometric approximation using derived finite-tail coherence.

The original unit values, path and quotient witnesses justify the same
supplied bank samples. They occur only in proofs. Runtime samples read each
supplied bank's cached rotation product, without refolding factors or
constructing steps, intervals or replacement banks.
-/
def geometric (values : At scale path source Grid.unitInterval) (banks : Nat → Bank scale path source)
    (stages : UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    GeometricApproximation :=
  GeometricApproximation.ofAdjacent
    (fun depth => (banks depth).cached.rotationProduct) (refinementScale floor secantBound valueBound)
    (refinementScale_nonnegative bounds.1 bounds.2.1 bounds.2.2.1)
    (stages.adjacent expression original floor secantBound valueBound bounds) 1 (by decide)
    (fun depth => by
      rewrite [Gaussian.Norm.Basic.normSq_eq_canonical, (banks depth).cached.rotationProduct_normSq]
      exact Fraction.Order.Basic.le_refl _)

/-- The geometric source reads exactly the supplied stage bank's same cached rotation product. -/
theorem geometric_sample (values : At scale path source Grid.unitInterval) (banks : Nat → Bank scale path source)
    (stages : UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    (geometric values banks stages expression original floor secantBound valueBound bounds).sample depth =
      (banks depth).cached.rotationProduct := by
  exact Eq.trans (show _ = (banks depth).cached.rotationProduct from
    GeometricApproximation.ofAdjacent_sample _ _ _ _ _ _ _ _) (Eq.refl _)

/-- The original geometric source's movement scale is the fourfold scale derived from actual coefficient bounds. -/
theorem geometric_errorScale (values : At scale path source Grid.unitInterval) (banks : Nat → Bank scale path source)
    (stages : UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    (geometric values banks stages expression original floor secantBound valueBound bounds).errorScale =
      4 * refinementScale floor secantBound valueBound := by
  exact Eq.trans (show _ = 4 * refinementScale floor secantBound valueBound from
    GeometricApproximation.ofAdjacent_errorScale _ _ _ _ _ _ _) (Eq.refl _)

/-- A paid finite tail retains the actual original bank, selected stage and original quarter-radius payment. -/
@[expose] def Paid (bank :
    Bank scale path source coefficient rotationFactory product
      normalizerFamily) (current : Nat) (movement target : Rational) : Type :=
  Σ next : Nat, { result : Bank scale path source coefficient rotationFactory product normalizerFamily //
    current ≤ next ∧ result = bank.advance (next - current) ∧ quarterRadius movement next < target }

namespace Paid

/-- Read the actual stage returned by the original finite quarter-radius search. -/
@[expose] def index {bank :
    Bank scale path source coefficient rotationFactory product
      normalizerFamily} {current : Nat} {movement target : Rational}
    (paid : Paid bank current movement target) : Nat := paid.1

/-- Read the same paid finite tail's actual retained bank without recomputation. -/
@[expose] def bank {currentBank :
    Bank scale path source coefficient rotationFactory product
      normalizerFamily} {current : Nat} {movement target : Rational}
    (paid : Paid currentBank current movement target) :
    Bank scale path source coefficient rotationFactory product normalizerFamily := paid.2.val

/-- The chosen stage follows the same retained starting stage. -/
theorem ordered {bank :
    Bank scale path source coefficient rotationFactory product
      normalizerFamily} {current : Nat} {movement target : Rational}
    (paid : Paid bank current movement target) : current ≤ paid.index := paid.2.property.1

/-- The paid result is the actual advancement from the supplied original bank, including all cached children. -/
theorem advance_eq {bank :
    Bank scale path source coefficient rotationFactory product
      normalizerFamily} {current : Nat} {movement target : Rational}
    (paid : Paid bank current movement target) : paid.bank = bank.advance (paid.index - current) := paid.2.property.2.1

/-- The same computed stage's original quarter-radius allowance pays the actual positive target. -/
theorem payment {bank :
    Bank scale path source coefficient rotationFactory product
      normalizerFamily} {current : Nat} {movement target : Rational}
    (paid : Paid bank current movement target) : quarterRadius movement paid.index < target :=
  paid.2.property.2.2

end Paid

/-- Pay a positive request by advancing only the saved original bank's new finite tail.

The original finite search computes the next stage once. Advancement starts
at the supplied actual bank, preserving its values and constructing only
new midpoints and products. The seed bank is not an execution argument.
-/
@[expose] def refineFor (bank :
    Bank scale path source coefficient rotationFactory product normalizerFamily) (current : Nat) (movement : Rational)
    (nonnegative : 0 ≤ movement) (target : Rational) (positive : 0 < target) : Paid bank current movement target :=
  let next := Search.firstQuarterBelow movement current target
  let result := bank.advance (next - current)
  ⟨next, result, Search.firstQuarterBelow_ge movement current target, rfl,
    Search.firstQuarterBelow_accurate movement nonnegative current target positive⟩

/-- Paid refinement retains the complete original search, advancement and result tuple for the actual operation.

The saved bank is the execution origin. Both the computed stage and its
finite difference from the original request start are retained literally;
the default factory and multiplication give the complete previous branch.
-/
theorem refineFor_original (bank : Bank scale path source coefficient rotationFactory product normalizerFamily)
    (current : Nat) (movement : Rational) (nonnegative : 0 ≤ movement)
    (target : Rational) (positive : 0 < target) :
    refineFor bank current movement nonnegative target positive =
      let next := Search.firstQuarterBelow movement current target
      let result := bank.advance (next - current)
      (⟨next, result, Search.firstQuarterBelow_ge movement current target, rfl,
        Search.firstQuarterBelow_accurate movement nonnegative current target positive⟩ :
          Paid bank current movement target) := rfl

/-- A paid producer-aware tail retains its actual bounded starting bank and result. -/
@[expose] def PaidWith {lower upper : Rational}
    (bank : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (current : Nat) (movement target : Rational) : Type :=
  Σ next : Nat, {result : Bounded (scale := scale) (path := path) (source := source)
    (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
    (normalizerFamily := normalizerFamily) lower upper //
    current ≤ next ∧ result = advanceWith bank factory (next - current) ∧
      quarterRadius movement next < target}

/-- Pay the same finite search by advancing only the supplied producer-aware bank. -/
@[expose] def refineForWith {lower upper : Rational}
    (bank : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
      (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper)
    (current : Nat) (movement : Rational) (nonnegative : 0 ≤ movement)
    (target : Rational) (positive : 0 < target) : PaidWith bank factory current movement target :=
  let next := Search.firstQuarterBelow movement current target
  let result := advanceWith bank factory (next - current)
  ⟨next, result, Search.firstQuarterBelow_ge movement current target, rfl,
    Search.firstQuarterBelow_accurate movement nonnegative current target positive⟩

namespace PaidWith

variable {lower upper : Rational}
  {bank : Bounded (scale := scale) (path := path) (source := source)
    (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
    (normalizerFamily := normalizerFamily) lower upper}
  {factory : ValuesFactory (scale := scale) (map := map) (coefficient := coefficient)
    (rotationFactory := rotationFactory) (normalizerFamily := normalizerFamily) lower upper}
  {current : Nat} {movement target : Rational}

/-- The paid stage starts no earlier than its retained origin. -/
theorem ordered (paid : PaidWith bank factory current movement target) : current ≤ paid.1 := paid.2.property.1

/-- The paid bank is the actual producer-aware continuation from its retained origin. -/
theorem advance_eq (paid : PaidWith bank factory current movement target) :
    paid.2.val = advanceWith bank factory (paid.1 - current) := paid.2.property.2.1

/-- The selected stage pays the requested positive tolerance. -/
theorem payment (paid : PaidWith bank factory current movement target) :
    quarterRadius movement paid.1 < target := paid.2.property.2.2

/-- Payment from a saved stage gives the corresponding stage of its original seed. -/
theorem seed_eq (paid : PaidWith bank factory current movement target)
    (seed : Bounded (scale := scale) (path := path) (source := source)
      (coefficient := coefficient) (rotationFactory := rotationFactory) (product := product)
      (normalizerFamily := normalizerFamily) lower upper)
    (original : bank = advanceWith seed factory current) :
    paid.2.val = advanceWith seed factory paid.1 := by
  calc
    _ = advanceWith bank factory (paid.1 - current) := paid.advance_eq
    _ = advanceWith (advanceWith seed factory current) factory (paid.1 - current) :=
      congrArg (fun saved => advanceWith saved factory (paid.1 - current)) original
    _ = advanceWith seed factory (current + (paid.1 - current)) := advanceWith_add seed factory current _
    _ = _ := congrArg (advanceWith seed factory) (by have bound := paid.ordered; omega0)

end PaidWith

/-- Every retained stage preserves the actual original unit chain and all its original endpoint occurrences. -/
theorem UnitStages.chain {values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    (stages : UnitStages values banks) (depth : Nat) :
    Interval.Chain 0 1 ((banks depth).entries.map Entry.interval) := by
  rewrite [stages depth]
  exact (ofUnit values product).advance_chain 0 1 (ofUnit_chain values product) depth

/-- Every actual stage occurrence retains the same original whole-unit domain bounds. -/
theorem UnitStages.within {values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {banks : Nat → Bank scale path source coefficient rotationFactory product normalizerFamily}
    (stages : UnitStages values banks) (depth : Nat) :
    ∀ entry ∈ (banks depth).entries, entry.interval.Within 0 1 := by
  rewrite [stages depth]
  exact (ofUnit values product).advance_within 0 1 (ofUnit_within values product) depth

/-- Actual unit stage banks have every finite later comparison paid by their derived original geometric schedule. -/
theorem UnitStages.later_close {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} (stages : UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq ((banks later).cached.rotationProduct - (banks earlier).cached.rotationProduct) ≤
      quarterRadius (4 * refinementScale floor secantBound valueBound) earlier :=
  GeometricApproximation.later_close_of_adjacent
    (fun depth => (banks depth).cached.rotationProduct) _
    (refinementScale_nonnegative bounds.1 bounds.2.1 bounds.2.2.1)
    (stages.adjacent expression original floor secantBound valueBound bounds) ordered

/-- All finite later physical words satisfy the actual endpoint metric bound with the original initial scale units. -/
theorem UnitStages.physical_later_le {values : At scale path source Grid.unitInterval}
    {banks : Nat → Bank scale path source} (stages : UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    let difference := (banks earlier).cached.physicalProduct - (banks later).cached.physicalProduct
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨1, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ ≤
        quarterRadius ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
          (4 * refinementScale floor secantBound valueBound)) earlier := by
  have endpoints (depth : Nat) : ∀ entry ∈ (banks depth).entries,
      Step.Domain scale map entry.interval.start ∧ Step.Domain scale map entry.interval.finish := by
    intro entry member
    have within := stages.within depth entry member
    exact ⟨bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2),
      bounds.2.2.2.1 _ (within.1.trans within.2.1) within.2.2⟩
  have identity := (banks earlier).difference_quadrance (banks later) 0 1
    ((banks earlier).entries.map Entry.interval) ((banks later).entries.map Entry.interval)
    rfl rfl (stages.chain earlier) (stages.chain later)
    (bounds.2.2.2.1 0 (by decide) (by decide)) (bounds.2.2.2.1 1 (by decide) (by decide))
    (endpoints earlier) (endpoints later)
  have reverse : ((banks earlier).cached.rotationProduct - (banks later).cached.rotationProduct).normSq =
      Gaussian.Norm.Basic.normSq ((banks later).cached.rotationProduct - (banks earlier).cached.rotationProduct) := by
    dsimp only [Gaussian.Norm.Basic.normSq, Canonical.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  dsimp only
  rewrite [identity, reverse]
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (stages.later_close expression original floor secantBound valueBound bounds ordered)
    (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩))))
  exact paid.trans_eq (by rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]; ring1)

/-- A paid continuation retains the actual original seed's selected stage and cached product inventory. -/
theorem Paid.seed_eq {values : At scale path source Grid.unitInterval coefficient rotationFactory normalizerFamily}
    {bank : Bank scale path source coefficient rotationFactory product normalizerFamily}
    {current : Nat} {movement target : Rational} (paid : Paid bank current movement target)
    (original : bank = (ofUnit values product).advance current) :
    paid.bank = (ofUnit values product).advance paid.index := by
  calc
    _ = bank.advance (paid.index - current) := paid.advance_eq
    _ = ((ofUnit values product).advance current).advance (paid.index - current) :=
      congrArg (fun retained => retained.advance (paid.index - current)) original
    _ = (ofUnit values product).advance (current + (paid.index - current)) := advance_add _ _ _
    _ = _ := congrArg (ofUnit values product).advance (by have bound := paid.ordered; omega0)

namespace Paid

open Purelib.Data.Rat
open Purelib.Geometry.Plane.Point (RationalMap)

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational}
  {rotationFactory : Rational → Rational → RationalCurve} {product : Multiplication}
  {saved : Bank scale path differential coefficient rotationFactory product normalizerFamily}
  {current : Nat} {movement target : Rational}

/-- Every row in a positive-depth continuation belongs to one original closed half.

The retained bank is the actual paid bank advanced by the supplied tail;
the original unit values, multiplication and paid request remain unchanged.
-/
theorem advance_midpoint (paid : Paid saved current movement target)
    (values : At scale path differential Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (savedOriginal : saved = (ofUnit values product).advance current) (later : Nat)
    (positive : 1 ≤ paid.index + later) :
    ∀ entry ∈ (paid.bank.advance later).entries,
      entry.interval.Within 0 (1 / 2) ∨ entry.interval.Within (1 / 2) 1 := by
  rewrite [paid.seed_eq savedOriginal, advance_add]
  exact ofUnit_advance_midpoint values product _ positive

/-- The original paid dyadic selection pays every retained occurrence's actual fourth-width allowance.

Both the supplied bank and its genuine continuation keep their original
owners. Unit-seed provenance derives the exact occurrence width; the
nonnegative allowance and original movement payment derive the bound at
every later retained stage, without a coefficient or source-error premise.
-/
theorem width_fourth_paid (paid : Paid saved current movement target)
    (values : At scale path differential Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (savedOriginal : saved = (ofUnit values product).advance current) (later : Nat)
    (retained : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (continued : retained = paid.bank.advance later)
    (entry : Entry scale path differential coefficient rotationFactory
      normalizerFamily) (member : entry ∈ retained.entries)
    (allowance : Rational) (nonnegative : 0 ≤ allowance) (dominated : allowance ≤ movement) :
    allowance * (entry.interval.finish - entry.interval.start) ^ 4 < target := by
  have original : retained = (ofUnit values product).advance (paid.index + later) :=
    continued.trans ((congrArg (fun bank => bank.advance later) (paid.seed_eq savedOriginal)).trans
      (advance_add _ _ _))
  have actualMember : entry ∈ ((ofUnit values product).advance (paid.index + later)).entries :=
    Eq.mp (congrArg (fun bank => entry ∈ bank.entries) original) member
  have width := (ofUnit values product).advance_width (ofUnit_width values product)
    (paid.index + later) entry actualMember
  have bounds := dyadic_width_bounds (paid.index + later)
  have square := (Arithmetic.pow_le_pow_direct bounds.1 bounds.2 2).trans_eq
    (show (1 : Rational) ^ 2 = 1 by decide)
  have fourth := Arithmetic.mul_le_mul_of_nonneg_left_direct square
    (Arithmetic.sq_nonneg_direct ((1 / 2 : Rational) ^ (paid.index + later)))
  have split (value : Rational) : value ^ 4 = value ^ 2 * value ^ 2 := by ring1
  have fourthLe : ((1 / 2 : Rational) ^ (paid.index + later)) ^ 4 ≤
      ((1 / 2 : Rational) ^ (paid.index + later)) ^ 2 :=
    (split _).trans_le (fourth.trans_eq (Fraction.Field.mul_one_direct _))
  have occurrence := Arithmetic.mul_le_mul_of_nonneg_left_direct fourthLe nonnegative
  have stage := ((quarterRadius_scale_mono dominated (paid.index + later)).trans
    (quarterRadius_antitone (nonnegative.trans dominated) (Nat.le_add_right paid.index later))).trans_lt
      paid.payment
  rewrite [width]
  apply occurrence.trans_lt
  rewrite [dyadic_width_square, quarterRadius_eq_mul_pow, Fraction.Field.one_mul]
  rewrite [quarterRadius_eq_mul_pow] at stage
  exact stage

/-- The actual full index word pays its squared occurrence count times the fourth dyadic width.

The supplied word is exactly the original retained bank's ordered bounded
index enumeration. Unit-seed and continuation identities derive its count;
the original dyadic cancellation and Paid movement bound pay the whole
word without replacing repeated occurrences by distinct-entry counts.
-/
theorem count_width_fourth_paid (paid : Paid saved current movement target)
    (values : At scale path differential Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (savedOriginal : saved = (ofUnit values product).advance current) (later : Nat)
    (retained : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (continued : retained = paid.bank.advance later)
    (indices : List (Fin retained.entries.length)) (inventory : indices = List.ofFn (fun index => index))
    (allowance : Rational) (nonnegative : 0 ≤ allowance) (dominated : allowance ≤ movement) :
    (indices.length : Rational) * ((indices.length : Rational) *
      (allowance * ((1 / 2 : Rational) ^ (paid.index + later)) ^ 4)) < target := by
  have original : retained = (ofUnit values product).advance (paid.index + later) :=
    continued.trans ((congrArg (fun bank => bank.advance later) (paid.seed_eq savedOriginal)).trans
      (advance_add _ _ _))
  have length : indices.length = retained.entries.length :=
    (congrArg List.length inventory).trans OfFn.Basic.length_ofFn
  have count : indices.length = 2 ^ (paid.index + later) := by
    apply length.trans
    rewrite [original, advance_length]
    have seed : (ofUnit values product).entries.length = 1 := rfl
    rewrite [seed, Nat.mul_one]
    rfl
  rewrite [count, dyadic_count_fourth]
  exact ((quarterRadius_scale_mono dominated (paid.index + later)).trans
    (quarterRadius_antitone (nonnegative.trans dominated) (Nat.le_add_right paid.index later))).trans_lt
      paid.payment

end Paid

/-- The saved requested bank and every actual further continuation meet the original positive normalized target.

Payment uses the actual original finite search certificate and all-later
coherence derived from genuine quotient and secant bounds. The continuation
starts from the returned bank rather than reconstructing its preceding
observations or replacing its retained products.
-/
theorem Paid.normalized_tail {values : At scale path source Grid.unitInterval} {bank : Bank scale path source}
    {current : Nat} (expression : RationalPolynomial)
    (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {target : Rational}
    (paid : Paid bank current (4 * refinementScale floor secantBound valueBound) target)
    (original : bank = (ofUnit values).advance current) (later : Nat) :
    Gaussian.Norm.Basic.normSq ((paid.bank.advance later).cached.rotationProduct - paid.bank.cached.rotationProduct) <
      target := by
  have stages : UnitStages values (ofUnit values).advance := fun _ => rfl
  have close := stages.later_close expression originalExpression floor secantBound valueBound bounds
    (earlier := paid.index) (later := paid.index + later) (by omega0)
  rewrite [paid.seed_eq original, advance_add]
  exact close.trans_lt paid.payment

/-- Actual further continuations meet the requested endpoint metric tolerance with the original scale units. -/
theorem Paid.physical_tail {values : At scale path source Grid.unitInterval} {bank : Bank scale path source}
    {current : Nat} (expression : RationalPolynomial)
    (originalExpression : expression = Step.angularExpression scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {target : Rational}
    (paid : Paid bank current ((scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
      (4 * refinementScale floor secantBound valueBound)) target)
    (original : bank = (ofUnit values).advance current) (later : Nat) :
    let difference := paid.bank.cached.physicalProduct - (paid.bank.advance later).cached.physicalProduct
    ((Field.conformal (RationalFunction.mul scale scale)).formAt (map.eval ⟨1, 0⟩)).quadrance
      ⟨difference.re, difference.im⟩ < target := by
  have stages : UnitStages values (ofUnit values).advance := fun _ => rfl
  have close := stages.physical_later_le expression originalExpression floor secantBound valueBound bounds
    (earlier := paid.index) (later := paid.index + later) (by omega0)
  rewrite [paid.seed_eq original, advance_add]
  exact close.trans_lt paid.payment

end Bank

namespace Quadratic

/-- The genuine positive-parameter coefficient banks determine their actual uniform D-norm movement payment. -/
@[expose] def refinementScale (determinant floor secantBound valueBound : Rational) : Rational :=
  8 * determinant * (secantBound / (floor * floor) + determinant ^ 2 * (valueBound / floor) ^ 3)

/-- Original positive denominator and nonnegative coefficient bounds make the D-valued payment nonnegative. -/
theorem refinementScale_nonnegative {determinant floor secantBound valueBound : Rational}
    (positive : 0 < determinant) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    0 ≤ refinementScale determinant floor secantBound valueBound :=
  Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct (by decide) positive.le)
    (Arithmetic.add_le_add_direct
      (Field.div_nonneg_direct secantNonnegative
        (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le))
      (Arithmetic.mul_nonneg_direct (Arithmetic.sq_nonneg_direct determinant)
        (Arithmetic.pow_nonneg_direct (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3)))

/-- The original positive quadratic norm floor pays the coordinate error of these same retained products. -/
@[expose] def movement (determinant floor secantBound valueBound : Rational) : Rational :=
  refinementScale determinant floor secantBound valueBound / min 1 determinant

/-- The same genuine positive parameter and coefficient certificates make the coordinate movement nonnegative. -/
theorem movement_nonnegative {determinant floor secantBound valueBound : Rational}
    (positive : 0 < determinant) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    0 ≤ movement determinant floor secantBound valueBound :=
  Field.div_nonneg_direct (refinementScale_nonnegative positive floorPositive secantNonnegative valueNonnegative)
    (Fraction.Order.Basic.lt_min (by decide) positive).le

/-- A genuine local refinement error on a unit-bounded width is paid by its fourth power. -/
theorem refinementBound_le_fourth {determinant width floor secantBound valueBound : Rational}
    (positive : 0 < determinant)
    (widthNonnegative : 0 ≤ width) (widthLe : width ≤ 1) (floorPositive : 0 < floor)
    (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound) :
    refinementBound determinant width floor secantBound valueBound ≤
      (8 * determinant * (secantBound / (floor * floor) + determinant ^ 2 * (valueBound / floor) ^ 3)) * width ^ 4 := by
  have halfLe := Field.divide_le_self widthNonnegative (show (1 : Rational) ≤ 2 by decide)
  have quarterLe := Field.divide_le_self widthNonnegative (show (1 : Rational) ≤ 4 by decide)
  have halfNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 2 by decide)
  have quarterNonnegative := Field.div_nonneg_direct widthNonnegative (show (0 : Rational) ≤ 4 by decide)
  have h2 := Arithmetic.pow_le_pow_direct halfNonnegative halfLe 2
  have q2 := Arithmetic.pow_le_pow_direct quarterNonnegative quarterLe 2
  have q4 := Arithmetic.pow_le_pow_direct quarterNonnegative quarterLe 4
  have w2 := (Arithmetic.pow_le_pow_direct widthNonnegative widthLe 2).trans_eq (one_pow 2)
  have first := Arithmetic.mul_le_mul_direct q2 h2 (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.sq_nonneg_direct _)
  have second := Arithmetic.mul_le_mul_direct h2 q4 (Arithmetic.pow_nonneg_direct quarterNonnegative 4)
    (Arithmetic.sq_nonneg_direct _)
  have sixth := Arithmetic.mul_le_mul_of_nonneg_right_direct w2
    (Arithmetic.pow_nonneg_direct widthNonnegative 4)
  have firstScale := Field.div_nonneg_direct secantNonnegative
    (Arithmetic.mul_nonneg_direct floorPositive.le floorPositive.le)
  have secondScale := Arithmetic.pow_nonneg_direct
    (Field.div_nonneg_direct valueNonnegative floorPositive.le) 3
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.mul_le_mul_of_nonneg_right_direct first firstScale)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_right_direct (second.trans sixth) secondScale)
        (Arithmetic.sq_nonneg_direct determinant)))
    (Arithmetic.mul_nonneg_direct (show (0 : Rational) ≤ 8 by decide) positive.le)
  exact paid.trans_eq (by ring1)

end Quadratic

/-- Consecutive supplied original Gram stages have their squared D-norm error paid by the actual dyadic schedule.

Original unit-stage incidence fixes both inventories and every signed
physical occurrence. The supplied actual coefficient expression, domains,
value and secant banks derive all local errors before finite product stability
and exact count/width cancellation assemble the same retained products.
-/
theorem Bank.UnitStages.quadratic_adjacent_norm {form : GramForm Rational} (positive : form.Positive)
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant) normalizerFamily} (stages : Bank.UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    ((⟨(banks depth).cached.rotationProduct.re, (banks depth).cached.rotationProduct.im⟩ :
        Pair Rational form.determinant) -
      ⟨(banks (depth + 1)).cached.rotationProduct.re, (banks (depth + 1)).cached.rotationProduct.im⟩).norm ≤
      quarterRadius (Quadratic.refinementScale form.determinant floor secantBound valueBound) depth := by
  have widths : ∀ entry ∈ (banks depth).entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth :=
    (stages depth).symm ▸ (Bank.ofUnit values (Quadratic.multiply form.determinant)).advance_width
      (Bank.ofUnit_width values (Quadratic.multiply form.determinant)) depth
  have count : (banks depth).entries.length = 2 ^ depth := by
    rewrite [stages depth, Bank.advance_length,
      Bank.ofUnit_length values (Quadratic.multiply form.determinant), Nat.mul_one]
    rfl
  have localBound := (banks depth).quadratic_refinement_rotation_le positive coefficientOriginal
    (banks (depth + 1)) (stages.refine_entries depth) 0 1 ((1 / 2 : Rational) ^ depth)
    (stages.within depth) (fun entry member => (widths entry member).le) bounds.2.2.2.1
    expression original floor secantBound valueBound bounds.1 bounds.2.1 bounds.2.2.1
    bounds.2.2.2.2.1 bounds.2.2.2.2.2
  have widthBound := dyadic_width_bounds depth
  have fourth := Quadratic.refinementBound_le_fourth positive.2 widthBound.1 widthBound.2
    bounds.1 bounds.2.1 bounds.2.2.1
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (banks depth).entries.length)))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (banks depth).entries.length))
  apply localBound.trans (paid.trans_eq ?_)
  rewrite [count]
  exact dyadic_count_fourth _ _

/-- The original positive quadratic floor converts the SAME saved stage errors to coordinate-square payments. -/
theorem Bank.UnitStages.quadratic_adjacent {form : GramForm Rational} (positive : form.Positive)
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant) normalizerFamily} (stages : Bank.UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (depth : Nat) :
    Gaussian.Norm.Basic.normSq ((banks (depth + 1)).cached.rotationProduct - (banks depth).cached.rotationProduct) ≤
      quarterRadius (Quadratic.movement form.determinant floor secantBound valueBound) depth := by
  have paid := stages.quadratic_adjacent_norm positive coefficientOriginal expression original
    floor secantBound valueBound bounds depth
  have floorBound := Pair.scaled_square_sum_le_norm
    ((⟨(banks depth).cached.rotationProduct.re, (banks depth).cached.rotationProduct.im⟩ :
      Pair Rational form.determinant) -
        ⟨(banks (depth + 1)).cached.rotationProduct.re, (banks (depth + 1)).cached.rotationProduct.im⟩)
  have reversed : min 1 form.determinant * Gaussian.Norm.Basic.normSq
      ((banks (depth + 1)).cached.rotationProduct - (banks depth).cached.rotationProduct) =
      min 1 form.determinant *
        (((banks depth).cached.rotationProduct.re - (banks (depth + 1)).cached.rotationProduct.re) ^ 2 +
          ((banks depth).cached.rotationProduct.im - (banks (depth + 1)).cached.rotationProduct.im) ^ 2) := by
    dsimp only [Gaussian.Norm.Basic.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have bounded := (Field.le_div_iff_pos
    (Fraction.Order.Basic.lt_min (show (0 : Rational) < 1 by decide) positive.2)).mpr
      ((Fraction.Field.mul_comm _ _).trans_le (reversed.trans_le (floorBound.trans paid)))
  exact bounded.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    dsimp only [Quadratic.movement]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Every finite later quadratic word is paid by its derived coordinate schedule and original stage order. -/
theorem Bank.UnitStages.quadratic_later_close {form : GramForm Rational} (positive : form.Positive)
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant) normalizerFamily} (stages : Bank.UnitStages values banks)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq ((banks later).cached.rotationProduct - (banks earlier).cached.rotationProduct) ≤
      quarterRadius (4 * Quadratic.movement form.determinant floor secantBound valueBound) earlier :=
  GeometricApproximation.later_close_of_adjacent
    (fun depth => (banks depth).cached.rotationProduct) _
    (Quadratic.movement_nonnegative positive.2 bounds.1 bounds.2.1 bounds.2.2.1)
    (stages.quadratic_adjacent positive coefficientOriginal expression original floor secantBound valueBound bounds)
    ordered

/-- The original finite Paid search pays every actual later D-valued continuation without rebuilding its bank.

The same supplied request retains its start, target, computed stage and
original cached result. Source-derived all-later coherence supplies the
comparison; no desired transport or angular reading is a premise.
-/
theorem Bank.Paid.quadratic_normalized_tail {form : GramForm Rational} (positive : form.Positive)
    {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant) normalizerFamily}
    {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant) normalizerFamily} {current : Nat}
    (expression : RationalPolynomial) (originalExpression : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {target : Rational}
    (paid : Bank.Paid bank current (4 * Quadratic.movement form.determinant floor secantBound valueBound) target)
    (original : bank = (Bank.ofUnit values (Quadratic.multiply form.determinant)).advance current) (later : Nat) :
    Gaussian.Norm.Basic.normSq ((paid.bank.advance later).cached.rotationProduct - paid.bank.cached.rotationProduct) <
      target := by
  have stages : Bank.UnitStages values (Bank.ofUnit values (Quadratic.multiply form.determinant)).advance :=
    fun _ => rfl
  have retained := stages.quadratic_later_close positive coefficientOriginal expression originalExpression
    floor secantBound valueBound bounds (Nat.le_add_right paid.index later)
  have saved := paid.seed_eq original
  have next : paid.bank.advance later =
      (Bank.ofUnit values (Quadratic.multiply form.determinant)).advance (paid.index + later) := by
    rewrite [saved, Bank.advance_add]
    rfl
  rewrite [← saved, ← next] at retained
  exact retained.trans_lt paid.payment

/-- The saved finite request pays the actual Gram physical action on every finite later bank.

The original source bounds and paid search control the same retained
quadratic products. The original endpoint scales convert their difference
into the metric action of an arbitrary vector, including the zero vector.
-/
theorem Bank.Paid.gram_physical_tail_le {form : GramForm Rational} (positive : form.Positive)
    {coefficient : Rational → Rational}
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    {values : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation form.determinant)}
    {bank : Bank scale path source coefficient (Step.Gram.rotation form.determinant)
      (Quadratic.multiply form.determinant)} {current : Nat}
    (expression : RationalPolynomial) (originalExpression : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound)
    {target : Rational}
    (paid : Bank.Paid bank current (4 * Quadratic.movement form.determinant floor secantBound valueBound) target)
    (original : bank = (Bank.ofUnit values (Quadratic.multiply form.determinant)).advance current)
    (later : Nat) (vector : Point Rational) :
    (scale.eval (Point.environment (map.eval ⟨1, 0⟩))) ^ 2 *
      form.quadrance
        ⟨(Point.Vector.transform ((paid.bank.advance later).gramMatrix form) vector).x -
          (Point.Vector.transform (paid.bank.gramMatrix form) vector).x,
        (Point.Vector.transform ((paid.bank.advance later).gramMatrix form) vector).y -
          (Point.Vector.transform (paid.bank.gramMatrix form) vector).y⟩ ≤
      (scale.eval (Point.environment (map.eval ⟨0, 0⟩))) ^ 2 *
        ((form.determinant + 1) * target) * form.quadrance vector := by
  have saved := paid.seed_eq original
  have continued : Bank.UnitStagesFrom values paid.index (fun depth => paid.bank.advance depth) :=
    Bank.UnitStagesFrom.ofAdvance saved (fun depth => paid.bank.advance depth) (fun _ => rfl)
  have domains (depth : Nat) : ∀ entry ∈ (paid.bank.advance depth).entries,
      Step.Domain scale map entry.interval.start ∧ Step.Domain scale map entry.interval.finish := by
    intro entry member
    have within := continued.within depth entry member
    exact ⟨bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2),
      bounds.2.2.2.1 _ (within.1.trans within.2.1) within.2.2⟩
  have identity := Bank.gramMatrix_difference_quadrance form positive (paid.bank.advance later) paid.bank 0 1
    (continued.chain later) (continued.chain 0)
    (bounds.2.2.2.1 0 (by decide) (by decide)) (bounds.2.2.2.1 1 (by decide) (by decide))
    (domains later) (domains 0) vector
  rewrite [identity]
  have normalized := paid.quadratic_normalized_tail positive coefficientOriginal expression originalExpression
    floor secantBound valueBound bounds original later
  have pairBound := Pair.norm_le_scaled_square_sum positive.2.le
    ((⟨(paid.bank.advance later).cached.rotationProduct.re,
      (paid.bank.advance later).cached.rotationProduct.im⟩ : Pair Rational form.determinant) -
      ⟨paid.bank.cached.rotationProduct.re, paid.bank.cached.rotationProduct.im⟩)
  have coordinates :
      (((⟨(paid.bank.advance later).cached.rotationProduct.re,
        (paid.bank.advance later).cached.rotationProduct.im⟩ : Pair Rational form.determinant) -
        ⟨paid.bank.cached.rotationProduct.re, paid.bank.cached.rotationProduct.im⟩).re ^ 2 +
      ((⟨(paid.bank.advance later).cached.rotationProduct.re,
        (paid.bank.advance later).cached.rotationProduct.im⟩ : Pair Rational form.determinant) -
        ⟨paid.bank.cached.rotationProduct.re, paid.bank.cached.rotationProduct.im⟩).im ^ 2) =
      Gaussian.Norm.Basic.normSq
        ((paid.bank.advance later).cached.rotationProduct - paid.bank.cached.rotationProduct) := by
    dsimp only [Gaussian.Norm.Basic.normSq]
    simp only [Pair.sub_re, Pair.sub_im, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, -eq_self, -iff_self]
    rfl
  rewrite [coordinates] at pairBound
  have nonnegative : 0 ≤ form.determinant + 1 := by
    have result := Arithmetic.add_le_add_direct positive.2.le (show (0 : Rational) ≤ 1 by decide)
    exact result
  have paidBound := pairBound.trans
    (Arithmetic.mul_le_mul_of_nonneg_left_direct normalized.le nonnegative)
  exact Arithmetic.mul_le_mul_of_nonneg_right_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct paidBound
      (Arithmetic.sq_nonneg_direct (scale.eval (Point.environment (map.eval ⟨0, 0⟩)))))
    (form.quadrance_nonneg positive vector)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry

section ExpressionRefinement

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Metric renaming Gram → GramForm
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)

/-- Whole-cell Gram coefficient witnesses pay the actual retained midpoint child's truncated rotation.

The original source quotient supplies both generator values and their
secant bound. Genuine right-half membership controls the partial angles;
the fine factor ends at the same supplied physical time, rather than at
the original occurrence's terminal endpoint.
-/
theorem quadratic_refinement_right_unit_le {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {form : GramForm Rational} (positive : form.Positive) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (coefficientOriginal : coefficient = fun time => Conformal.Square.Gram.angular form scale (map.eval ⟨time, 0⟩)
      ⟨(source.tangent time).re, (source.tangent time).im⟩)
    (entry : Entry scale path source coefficient (Step.Gram.rotation form.determinant) normalizerFamily)
    (within : entry.interval.Within 0 1) (time width : Rational)
    (lower : Interval.midpoint entry.interval ≤ time) (upper : time ≤ entry.interval.finish)
    (widthBound : entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (original : expression = Step.Gram.angularExpression form scale map)
    (floor secantBound valueBound : Rational) (bounds : UnitBounds scale map expression floor secantBound valueBound) :
    ((⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩ :
        Pair Rational form.determinant) -
      (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational form.determinant) *
        ⟨(entry.refine.2.values.rotation.point time).re, (entry.refine.2.values.rotation.point time).im⟩).norm ≤
      Quadratic.refinementBound form.determinant width floor secantBound valueBound := by
  have middle := within.midpoint
  have startDomain := bounds.2.2.2.1 _ within.1 (within.2.1.trans within.2.2)
  have middleDomain := bounds.2.2.2.1 _ middle.1 middle.2
  have midpoint : Interval.midpoint entry.interval =
      entry.interval.start + (entry.interval.finish - entry.interval.start) / 2 := by
    calc
      _ = entry.interval.start + (Interval.midpoint entry.interval - entry.interval.start) := by ring1
      _ = _ := congrArg (entry.interval.start + ·) (Interval.midpoint_widths entry.interval).1
  have variation := Step.Gram.angular_variation_bound positive scale path source (Interval.midpoint entry.interval)
    entry.interval.start middleDomain startDomain expression original floor secantBound
    (bounds.2.2.2.2.1 _ _ middle.1 middle.2 within.1 (within.2.1.trans within.2.2))
  rewrite [← congrFun coefficientOriginal (Interval.midpoint entry.interval),
    ← congrFun coefficientOriginal entry.interval.start, (Interval.midpoint_widths entry.interval).1] at variation
  have startValue := Step.Gram.angular_value_bound positive scale path source entry.interval.start startDomain
    expression original floor valueBound (bounds.2.2.2.2.2 _ within.1 (within.2.1.trans within.2.2))
  have middleValue := Step.Gram.angular_value_bound positive scale path source (Interval.midpoint entry.interval)
    middleDomain expression original floor valueBound (bounds.2.2.2.2.2 _ middle.1 middle.2)
  rewrite [← congrFun coefficientOriginal entry.interval.start] at startValue
  rewrite [← congrFun coefficientOriginal (Interval.midpoint entry.interval)] at middleValue
  have paid := Step.Gram.rotation_right_le positive.2 (coefficient entry.interval.start)
    (coefficient (Interval.midpoint entry.interval)) entry.interval.start (Interval.midpoint entry.interval) time
    (entry.interval.finish - entry.interval.start) (secantBound / (floor * floor)) (valueBound / floor)
    (Fraction.Order.Arithmetic.sub_nonneg_direct within.2.1) midpoint lower
    (upper.trans_eq (show entry.interval.finish =
      entry.interval.start + (entry.interval.finish - entry.interval.start) by ring1)) variation
    (Fraction.Order.Field.div_nonneg_direct bounds.2.1
      (Fraction.Order.Arithmetic.mul_nonneg_direct bounds.1.le bounds.1.le))
    (Fraction.Order.Field.div_nonneg_direct bounds.2.2.1 bounds.1.le) startValue middleValue
  have actual : ((⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩ :
      Pair Rational form.determinant) -
      (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational form.determinant) *
        ⟨(entry.refine.2.values.rotation.point time).re, (entry.refine.2.values.rotation.point time).im⟩).norm ≤
      Quadratic.refinementBound form.determinant (entry.interval.finish - entry.interval.start)
        floor secantBound valueBound := by
    dsimp only [Entry.rotation]
    rewrite [entry.values.rotation_eq, entry.refine.1.values.rotation_eq, entry.refine.2.values.rotation_eq]
    exact paid
  exact actual.trans (Quadratic.refinementBound_mono positive.2
    (Fraction.Order.Arithmetic.sub_nonneg_direct within.2.1) widthBound bounds.1 bounds.2.1 bounds.2.2.1)

end ExpressionRefinement

section PartialExpressionRefinement

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Integration.Partition (Interval)

/-- True expression readbacks pay a retained quadratic occurrence's partial midpoint-child rotation.

The original finite secant and value certificates derive the two frozen
coefficient bounds and their variation. Actual right-half membership
controls the truncated angles at the supplied original time.
-/
theorem quadratic_refinement_right_of_expression_le
    {scale : RationalFunction 2} {map : RationalMap}
    {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}
    {parameter : Rational} (positive : 0 < parameter) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    (entry : Entry scale path source coefficient (Step.Gram.rotation parameter) normalizerFamily)
    (within : entry.interval.Within 0 1) (time width : Rational)
    (lower : Interval.midpoint entry.interval ≤ time) (upper : time ≤ entry.interval.finish)
    (widthBound : entry.interval.finish - entry.interval.start ≤ width)
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (bounds : UnitBounds scale map expression floor secantBound valueBound)
    (defined : ∀ point, 0 ≤ point → point ≤ 1 → expression.Defined (Gaussian.Cast.Path.ofCoordinate point))
    (coefficientOriginal : ∀ point, 0 ≤ point → point ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate point) = (⟨coefficient point, 0⟩ : Canonical)) :
    ((⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩ : Pair Rational parameter) -
      (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational parameter) *
        ⟨(entry.refine.2.values.rotation.point time).re, (entry.refine.2.values.rotation.point time).im⟩).norm ≤
      Quadratic.refinementBound parameter width floor secantBound valueBound := by
  have middle := within.midpoint
  have startUpper := within.2.1.trans within.2.2
  have startDefined := defined entry.interval.start within.1 startUpper
  have middleDefined := defined (Interval.midpoint entry.interval) middle.1 middle.2
  have midpoint : Interval.midpoint entry.interval =
      entry.interval.start + (entry.interval.finish - entry.interval.start) / 2 := by
    calc
      _ = entry.interval.start + (Interval.midpoint entry.interval - entry.interval.start) := by ring1
      _ = _ := congrArg (entry.interval.start + ·) (Interval.midpoint_widths entry.interval).1
  have readingBound (point : Rational) (lower : 0 ≤ point) (upper : point ≤ 1) :
      coefficient point ^ 2 ≤ valueBound / floor := by
    have value := bounds.2.2.2.2.2 point lower upper
    have actual := expression.eval_normSq_le _ (defined point lower upper) floor valueBound
      value.1 value.2.1 value.2.2
    rewrite [coefficientOriginal point lower upper] at actual
    exact (show coefficient point ^ 2 = coefficient point * coefficient point + 0 * 0 by ring1).trans_le actual
  have secant := bounds.2.2.2.2.1 (Interval.midpoint entry.interval) entry.interval.start
    middle.1 middle.2 within.1 startUpper
  have kernel := expression.kernel_normSq_le _ _ middleDefined startDefined floor secantBound
    secant.1 secant.2.1 secant.2.2.1 secant.2.2.2
  have difference := expression.difference_normSq_le _ _ middleDefined startDefined _ kernel
  rewrite [coefficientOriginal _ middle.1 middle.2, coefficientOriginal _ within.1 startUpper] at difference
  have variation : (coefficient (Interval.midpoint entry.interval) - coefficient entry.interval.start) ^ 2 ≤
      ((entry.interval.finish - entry.interval.start) / 2) ^ 2 * (secantBound / (floor * floor)) := by
    change _ ≤ _ at difference
    calc
      _ = _ := by
        dsimp only [Canonical.normSq]
        simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
        ring1
      _ ≤ _ := difference
      _ = _ := by
        dsimp only [Canonical.normSq]
        simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im, Gaussian.Cast.Path.ofCoordinate]
        rewrite [(Interval.midpoint_widths entry.interval).1]
        ring1
  have paid := Step.Gram.rotation_right_le positive (coefficient entry.interval.start)
    (coefficient (Interval.midpoint entry.interval)) entry.interval.start (Interval.midpoint entry.interval) time
    (entry.interval.finish - entry.interval.start) (secantBound / (floor * floor)) (valueBound / floor)
    (Arithmetic.sub_nonneg_direct within.2.1) midpoint lower
    (upper.trans_eq (show entry.interval.finish =
      entry.interval.start + (entry.interval.finish - entry.interval.start) by ring1)) variation
    (Fraction.Order.Field.div_nonneg_direct bounds.2.1 (Arithmetic.mul_nonneg_direct bounds.1.le bounds.1.le))
    (Fraction.Order.Field.div_nonneg_direct bounds.2.2.1 bounds.1.le)
    (readingBound _ within.1 startUpper) (readingBound _ middle.1 middle.2)
  have actual : ((⟨(entry.values.rotation.point time).re, (entry.values.rotation.point time).im⟩ :
      Pair Rational parameter) -
      (⟨entry.refine.1.rotation.re, entry.refine.1.rotation.im⟩ : Pair Rational parameter) *
        ⟨(entry.refine.2.values.rotation.point time).re, (entry.refine.2.values.rotation.point time).im⟩).norm ≤
      Quadratic.refinementBound parameter (entry.interval.finish - entry.interval.start)
        floor secantBound valueBound := by
    dsimp only [Entry.rotation]
    rewrite [entry.values.rotation_eq, entry.refine.1.values.rotation_eq, entry.refine.2.values.rotation_eq]
    exact paid
  exact actual.trans (Quadratic.refinementBound_mono positive (Arithmetic.sub_nonneg_direct within.2.1)
    widthBound bounds.1 bounds.2.1 bounds.2.2.1)

end PartialExpressionRefinement

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Entry

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat hiding Interval
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Integration.Partition (Interval)
open Purelib.Integration.Partition.Uniform
open Purelib.Approximation.Rational.Geometric
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Algebra.Quadratic (Pair)

variable {scale : RationalFunction 2} {map : RationalMap}
  {path : RationalMap.Horizontal map 0} {source : path.curve.Differential}

/-- Genuine coefficient-expression bounds pay adjacent retained quadratic word products in the original dyadic schedule.

Actual inventories determine the same original counts and widths. Independent
coefficient readbacks derive local refinement before unit-product stability
and finite count cancellation assemble the retained products.
-/
theorem Bank.UnitStages.quadratic_adjacent_norm_of_expression
    {parameter : Rational} (positive : 0 < parameter) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    {seed : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Quadratic.multiply parameter) normalizerFamily} (stages : Bank.UnitStages seed banks)
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (coefficientOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secants : ∀ first second, 0 ≤ first → first ≤ 1 → 0 ≤ second → second ≤ 1 →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound)
    (depth : Nat) :
    ((⟨(banks depth).cached.rotationProduct.re, (banks depth).cached.rotationProduct.im⟩ :
        Pair Rational parameter) -
      ⟨(banks (depth + 1)).cached.rotationProduct.re, (banks (depth + 1)).cached.rotationProduct.im⟩).norm ≤
      quarterRadius (Quadratic.refinementScale parameter floor secantBound valueBound) depth := by
  have widths : ∀ entry ∈ (banks depth).entries,
      entry.interval.finish - entry.interval.start = (1 / 2 : Rational) ^ depth :=
    (stages depth).symm ▸ (Bank.ofUnit seed (Quadratic.multiply parameter)).advance_width
      (Bank.ofUnit_width seed (Quadratic.multiply parameter)) depth
  have count : (banks depth).entries.length = 2 ^ depth := by
    rewrite [stages depth, Bank.advance_length,
      Bank.ofUnit_length seed (Quadratic.multiply parameter), Nat.mul_one]
    rfl
  have localBound := (banks depth).quadratic_refinement_of_expression_le positive
    (banks (depth + 1)) (stages.refine_entries depth) 0 1 ((1 / 2 : Rational) ^ depth)
    (stages.within depth) (fun entry member => (widths entry member).le)
    expression floor secantBound valueBound floorPositive secantNonnegative valueNonnegative
    defined coefficientOriginal secants values
  have widthBound := dyadic_width_bounds depth
  have fourth := Quadratic.refinementBound_le_fourth positive widthBound.1 widthBound.2
    floorPositive secantNonnegative valueNonnegative
  have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct fourth
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (banks depth).entries.length)))
    (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le (banks depth).entries.length))
  apply localBound.trans (paid.trans_eq ?_)
  rewrite [count]
  exact dyadic_count_fourth _ _

/-- The positive quadratic coordinate floor converts expression-derived word errors into coordinate payments. -/
theorem Bank.UnitStages.quadratic_adjacent_of_expression
    {parameter : Rational} (positive : 0 < parameter) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    {seed : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Quadratic.multiply parameter) normalizerFamily} (stages : Bank.UnitStages seed banks)
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (coefficientOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secants : ∀ first second, 0 ≤ first → first ≤ 1 → 0 ≤ second → second ≤ 1 →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound)
    (depth : Nat) :
    Gaussian.Norm.Basic.normSq ((banks (depth + 1)).cached.rotationProduct - (banks depth).cached.rotationProduct) ≤
      quarterRadius (Quadratic.movement parameter floor secantBound valueBound) depth := by
  have paid := stages.quadratic_adjacent_norm_of_expression positive expression
    floor secantBound valueBound floorPositive secantNonnegative valueNonnegative
    defined coefficientOriginal secants values depth
  have floorBound := Pair.scaled_square_sum_le_norm
    ((⟨(banks depth).cached.rotationProduct.re, (banks depth).cached.rotationProduct.im⟩ :
      Pair Rational parameter) -
        ⟨(banks (depth + 1)).cached.rotationProduct.re, (banks (depth + 1)).cached.rotationProduct.im⟩)
  have reversed : min 1 parameter * Gaussian.Norm.Basic.normSq
      ((banks (depth + 1)).cached.rotationProduct - (banks depth).cached.rotationProduct) =
      min 1 parameter *
        (((banks depth).cached.rotationProduct.re - (banks (depth + 1)).cached.rotationProduct.re) ^ 2 +
          ((banks depth).cached.rotationProduct.im - (banks (depth + 1)).cached.rotationProduct.im) ^ 2) := by
    dsimp only [Gaussian.Norm.Basic.normSq]
    simp only [Gaussian.Basic.sub_re, Gaussian.Basic.sub_im]
    ring1
  have bounded := (Field.le_div_iff_pos
    (Fraction.Order.Basic.lt_min (show (0 : Rational) < 1 by decide) positive)).mpr
      ((Fraction.Field.mul_comm _ _).trans_le (reversed.trans_le (floorBound.trans paid)))
  exact bounded.trans_eq (by
    rewrite [quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow]
    dsimp only [Quadratic.movement]
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1)

/-- Every finite later retained angular word is paid by its actual coefficient expression and original stage order. -/
theorem Bank.UnitStages.quadratic_later_close_of_expression
    {parameter : Rational} (positive : 0 < parameter) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    {seed : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {banks : Nat → Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Quadratic.multiply parameter) normalizerFamily} (stages : Bank.UnitStages seed banks)
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (coefficientOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secants : ∀ first second, 0 ≤ first → first ≤ 1 → 0 ≤ second → second ≤ 1 →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound)
    {earlier later : Nat} (ordered : earlier ≤ later) :
    Gaussian.Norm.Basic.normSq ((banks later).cached.rotationProduct - (banks earlier).cached.rotationProduct) ≤
      quarterRadius (4 * Quadratic.movement parameter floor secantBound valueBound) earlier :=
  GeometricApproximation.later_close_of_adjacent
    (fun depth => (banks depth).cached.rotationProduct) _
    (Quadratic.movement_nonnegative positive floorPositive secantNonnegative valueNonnegative)
    (stages.quadratic_adjacent_of_expression positive expression floor secantBound valueBound
      floorPositive secantNonnegative valueNonnegative defined coefficientOriginal secants values) ordered

/-- The original paid search controls every finite later angular word from its genuine coefficient tables.

The supplied payment retains its actual starting bank, stage, target and
computed continuation. Its original search payment is combined with the
expression-derived coherence, without rebuilding any preceding bank.
-/
theorem Bank.Paid.quadratic_normalized_tail_of_expression
    {parameter : Rational} (positive : 0 < parameter) {coefficient : Rational → Rational}
    {normalizerFamily : Rational → RationalMap}
    {seed : At scale path source Grid.unitInterval coefficient (Step.Gram.rotation parameter) normalizerFamily}
    {bank : Bank scale path source coefficient (Step.Gram.rotation parameter)
      (Quadratic.multiply parameter) normalizerFamily} {current : Nat}
    (expression : RationalPolynomial) (floor secantBound valueBound : Rational)
    (floorPositive : 0 < floor) (secantNonnegative : 0 ≤ secantBound) (valueNonnegative : 0 ≤ valueBound)
    (defined : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.Defined (Gaussian.Cast.Path.ofCoordinate time))
    (coefficientOriginal : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.eval (Gaussian.Cast.Path.ofCoordinate time) = (⟨coefficient time, 0⟩ : Canonical))
    (secants : ∀ first second, 0 ≤ first → first ≤ 1 → 0 ≤ second → second ≤ 1 →
      expression.SecantBounds (Gaussian.Cast.Path.ofCoordinate first) (Gaussian.Cast.Path.ofCoordinate second)
        floor secantBound)
    (values : ∀ time, 0 ≤ time → time ≤ 1 →
      expression.ValueBounds (Gaussian.Cast.Path.ofCoordinate time) floor valueBound)
    {target : Rational}
    (paid : Bank.Paid bank current (4 * Quadratic.movement parameter floor secantBound valueBound) target)
    (original : bank = (Bank.ofUnit seed (Quadratic.multiply parameter)).advance current) (later : Nat) :
    Gaussian.Norm.Basic.normSq ((paid.bank.advance later).cached.rotationProduct - paid.bank.cached.rotationProduct) <
      target := by
  have stages : Bank.UnitStages seed (Bank.ofUnit seed (Quadratic.multiply parameter)).advance := fun _ => rfl
  have retained := stages.quadratic_later_close_of_expression positive expression
    floor secantBound valueBound floorPositive secantNonnegative valueNonnegative
    defined coefficientOriginal secants values (Nat.le_add_right paid.index later)
  have saved := paid.seed_eq original
  have next : paid.bank.advance later =
      (Bank.ofUnit seed (Quadratic.multiply parameter)).advance (paid.index + later) := by
    rewrite [saved, Bank.advance_add]
    rfl
  rewrite [← saved, ← next] at retained
  exact retained.trans_lt paid.payment

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word

public section

namespace Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bank.Paid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Integration.Partition.Uniform

variable {scale : RationalFunction 2} {map : RationalMap} {path : RationalMap.Horizontal map 0}
  {differential : path.curve.Differential} {coefficient : Rational → Rational}
  {rotationFactory : Rational → Rational → RationalCurve} {normalizerFamily : Rational → RationalMap}
  {product : Multiplication} {saved : Bank scale path differential coefficient rotationFactory product normalizerFamily}
  {current : Nat}

/-- The original squared request pays the count-weighted radial width on every saved-family continuation.

The same retained search and bank certify the square of the desired radial
allowance. Exact original inventory/count and dyadic-width laws supply the
cancellation; no replacement seed, normalizer family or refinement is run.
-/
theorem count_width_squared_paid (movement target : Rational)
    (targetPositive : 0 < target) (paid : Paid saved current (movement ^ 2) (target ^ 2))
    (values : At scale path differential Grid.unitInterval coefficient rotationFactory normalizerFamily)
    (savedOriginal : saved = (ofUnit values product).advance current) (later : Nat)
    (retained : Bank scale path differential coefficient rotationFactory product normalizerFamily)
    (continued : retained = paid.bank.advance later)
    (indices : List (Fin retained.entries.length)) (inventory : indices = List.ofFn (fun index => index))
    (allowance : Rational) (nonnegative : 0 ≤ allowance) (dominated : allowance ≤ movement) :
    (indices.length : Rational) * (allowance * ((1 / 2 : Rational) ^ (paid.index + later)) ^ 2) < target := by
  have squarePaid := paid.count_width_fourth_paid values savedOriginal later retained continued indices inventory
    (allowance ^ 2) (Arithmetic.sq_nonneg_direct allowance)
    (Arithmetic.pow_le_pow_direct nonnegative dominated 2)
  have actualSquare :
      ((indices.length : Rational) * (allowance * ((1 / 2 : Rational) ^ (paid.index + later)) ^ 2)) ^ 2 =
      (indices.length : Rational) * ((indices.length : Rational) *
        (allowance ^ 2 * ((1 / 2 : Rational) ^ (paid.index + later)) ^ 4)) := by ring1
  have strictSquare := actualSquare.trans_lt squarePaid
  apply Arithmetic.lt_of_not_ge_direct
  intro contrary
  exact strictSquare.2 (Arithmetic.pow_le_pow_direct targetPositive.le contrary 2)

end Purelib.Geometry.Plane.Metric.Connection.Transport.Word.Bank.Paid

end
