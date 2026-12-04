module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight
public import Purelib.Data.Rat.Interval.Basic
import Purelib.Data.Rat.Interval.Arithmetic.Positive
import Purelib.Data.Rat.Interval.Arithmetic.Square
import Purelib.Integration.Partition.Interval.Reading.Enclosure
-- The exact endpoint fold reduces the omitted-side reading on the original tags.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Crossing.Reading
import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Enclosure

/-! # Signed ranges for the original horizontal traces of the height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Arithmetic (constant add mul scale add_contains mul_contains scale_contains
  floorAt floorAt_contains dividePositive dividePositive_contains)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.UpperCrossing (OmittedArc)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod
  (Quadrature densityEnclosure densityEnclosure_contains normalizerEnclosure normalizerEnclosure_contains)

/-- Compute the interval of the original horizontal induced coefficient on one clock cell. -/
private def horizontalRange (direction y : Rational) (periodDepth : Nat)
    (normalizer : {bounds : Bounds // 4 ≤ bounds.lower}) (cell : Bounds) : Bounds :=
  let x := scale direction cell
  let heightFactor := add (constant 1) (constant y)
  let dx := mul (scale 2 x) heightFactor
  let dy := x.square
  let speed := floorAt (add (constant 1) dx.square) 1
  let determinant := floorAt (add speed dy.square) 1
  let positive : (0 : Rational) < 1 := by decide +kernel
  let numerator := scale direction (mul (dividePositive dy determinant
    (positive.trans_le (Basic.le_max_left _ _))) (scale 2 heightFactor))
  let ratio := dividePositive numerator speed (positive.trans_le (Basic.le_max_left _ _))
  dividePositive (mul (densityEnclosure determinant periodDepth) ratio) normalizer.val
    ((show (0 : Rational) < 4 by decide +kernel).trans_le normalizer.property)

/-- The same enclosed tags contain the original horizontal coefficient at all finer auxiliary periods. -/
private theorem horizontalRange_contains (direction y : Rational) (periodDepth extra : Nat)
    {cell : Bounds} {time : Rational} (inside : cell.Contains time) :
    (horizontalRange direction y periodDepth (normalizerEnclosure periodDepth) cell).Contains
      (horizontalCoefficient (Quadrature.build (periodDepth + extra)) direction (direction * time) y) := by
  let x := scale direction cell
  let heightFactor := add (constant 1) (constant y)
  let dx := mul (scale 2 x) heightFactor
  let dy := x.square
  let speed := floorAt (add (constant 1) dx.square) 1
  let determinant := floorAt (add speed dy.square) 1
  let value := direction * time
  have xInside := scale_contains direction cell inside
  have one : (constant 1).Contains 1 := ⟨le_rfl, le_rfl⟩
  have yInside : (constant y).Contains y := ⟨le_rfl, le_rfl⟩
  have factor := add_contains _ _ one yInside
  have slope₁ := mul_contains _ _ (scale_contains 2 x xInside) factor
  have slope₂ := Bounds.square_contains xInside
  have rawSpeed := add_contains _ _ one (Bounds.square_contains slope₁)
  have floor : 1 ≤ 1 + (2 * value * (1 + y)) ^ 2 :=
    (show (1 : Rational) = 1 + 0 by decide +kernel).trans_le
      (Arithmetic.add_le_add_direct le_rfl (Arithmetic.sq_nonneg_direct _))
  have speedInside : speed.Contains (1 + (2 * value * (1 + y)) ^ 2) :=
    floorAt_contains rawSpeed floor
  have detInside : determinant.Contains (graphDeterminant value y) :=
    floorAt_contains (add_contains _ _ speedInside (Bounds.square_contains slope₂))
      (one_le_graphDeterminant value y)
  have positive : (0 : Rational) < 1 := by decide +kernel
  have detPositive : 0 < determinant.lower := positive.trans_le (Basic.le_max_left _ _)
  have speedPositive : 0 < speed.lower := positive.trans_le (Basic.le_max_left _ _)
  have numerator := scale_contains direction _ (mul_contains _ _
    (dividePositive_contains detPositive slope₂ detInside) (scale_contains 2 _ factor))
  have ratio := dividePositive_contains speedPositive numerator speedInside
  have weighted := mul_contains _ _
    (densityEnclosure_contains detInside (one_le_graphDeterminant value y) periodDepth extra) ratio
  have denPositive : 0 < (normalizerEnclosure periodDepth).val.lower :=
    (show (0 : Rational) < 4 by decide +kernel).trans_le (normalizerEnclosure periodDepth).property
  exact dividePositive_contains denPositive weighted (normalizerEnclosure_contains periodDepth extra)

/-- Read the original horizontal side on its directed clock, with horizontal coordinate `direction * time`. -/
@[expose] public def readHorizontal (grid : Quadrature) (direction y : Rational) (span : Bounds)
    (clockDepth : Nat) : Rational :=
  Clock.taggedReading (Clock.dyadic span clockDepth)
    (fun time => horizontalCoefficient grid direction (direction * time) y)

/-- Enclose all finer readings of the same original horizontal side. -/
public def horizontalEnclosure (direction y : Rational) (span : Bounds)
    (clockDepth periodDepth : Nat) : Bounds :=
  Clock.dyadicEnclosure (horizontalRange direction y periodDepth (normalizerEnclosure periodDepth))
    span clockDepth

/-- Independently refining the original side clock and the original period retains the signed enclosure. -/
public theorem horizontalEnclosure_contains (direction y : Rational) (span : Bounds)
    (clockDepth periodDepth clockExtra periodExtra : Nat) :
    (horizontalEnclosure direction y span clockDepth periodDepth).Contains
      (readHorizontal (Quadrature.build (periodDepth + periodExtra)) direction y span (clockDepth + clockExtra)) :=
  Clock.dyadicEnclosure_contains _ _ span clockDepth clockExtra (fun _ _ _ inside =>
    horizontalRange_contains direction y periodDepth periodExtra inside)

namespace Slab

variable {depth : Nat} (saved : Slab unit depth)

/-- The original oriented bottom extent from the left corner to the current inside marker. -/
@[expose] public def bottomSpan : Bounds :=
  ⟨0, saved.lower.interval.lower,
    (show (0 : Rational) ≤ 1 / 2 by decide +kernel).trans saved.refines.1.1⟩

/-- The genuine top horizontal clock runs left from the exact level-arc intersection. -/
@[expose] public def topSpan : Bounds := ⟨-(1 / 2), 0, by decide +kernel⟩

/-- The original bottom end-span missing from the earlier clock at a later inside marker. -/
@[expose] public def bottomExtension {later : Nat} (next : Slab unit later) (ordered : depth ≤ later) : Bounds :=
  ⟨saved.lower.interval.lower, next.lower.interval.lower, (saved.bottomBracket_refines next ordered).1⟩

/-- The new bottom end-span belongs to the same bracket as the missing curved end. -/
public theorem bottomExtension_refines {later : Nat} (next : Slab unit later) (ordered : depth ≤ later) :
    (saved.bottomExtension next ordered).Refines saved.lower.interval :=
  ⟨le_rfl, next.lower.interval.valid.trans (saved.bottomBracket_refines next ordered).2⟩

/-- The bottom coefficient's signed range on the full original meet bracket. -/
private def bottomEndpointRange (periodDepth : Nat) : Bounds :=
  horizontalRange 1 0 periodDepth (normalizerEnclosure periodDepth) saved.lower.interval

/-- The bottom end's original signed coefficient has a uniform nonnegative ceiling on its full bracket. -/
private def bottomEndpointCeiling (periodDepth : Nat) : Rational :=
  let range := saved.bottomEndpointRange periodDepth
  max 0 (max (-range.lower) range.upper)

/-- The original missing bottom term is separately paid by its true bracket width. -/
public def bottomEndpointEnclosure (periodDepth : Nat) : Bounds :=
  let ceiling := saved.bottomEndpointCeiling periodDepth
  let budget := ceiling * saved.lower.interval.width
  have nonnegative := Arithmetic.mul_nonneg_direct (Basic.le_max_left _ _) saved.lower.interval.width_nonneg
  ⟨-budget, budget, ((Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel)).trans
    nonnegative⟩

/-- The original additional bottom reading uses exactly the end-span from the earlier to the later marker. -/
@[expose] public def readBottomExtension {later : Nat} (next : Slab unit later) (ordered : depth ≤ later)
    (grid : Quadrature) (endpointDepth : Nat) : Rational :=
  readHorizontal grid 1 0 (saved.bottomExtension next ordered) endpointDepth

/-- All later bottom end readings lie in the independently paid original bracket interval. -/
public theorem bottomEndpointEnclosure_contains {later : Nat} (next : Slab unit later)
    (ordered : depth ≤ later) (periodDepth periodExtra endpointDepth : Nat) :
    (saved.bottomEndpointEnclosure periodDepth).Contains
      (saved.readBottomExtension next ordered (Quadrature.build (periodDepth + periodExtra)) endpointDepth) := by
  let grid := Quadrature.build (periodDepth + periodExtra)
  let span := saved.bottomExtension next ordered
  let source := fun time => horizontalCoefficient grid 1 (1 * time) 0
  let omitted := OmittedArc.read source span (saved.bottomExtension_refines next ordered) endpointDepth
  let range := saved.bottomEndpointRange periodDepth
  let ceiling := saved.bottomEndpointCeiling periodDepth
  have paid := omitted.total_le (ceiling := ceiling) (Basic.le_max_left _ _) (fun time inside => by
    have bounded : range.Contains (source time) := horizontalRange_contains 1 0 periodDepth periodExtra inside
    have low : -range.lower ≤ ceiling := (Basic.le_max_left _ _).trans (Basic.le_max_right _ _)
    exact ⟨((Arithmetic.neg_le_neg_direct low).trans_eq (neg_neg _)).trans bounded.1,
      bounded.2.trans ((Basic.le_max_right _ _).trans (Basic.le_max_right _ _))⟩)
  have first : -omitted.total ≤ ceiling * saved.lower.interval.width := (Basic.le_max_right _ _).trans paid
  have last : omitted.total ≤ ceiling * saved.lower.interval.width := (Basic.le_max_left _ _).trans paid
  exact ⟨(Arithmetic.neg_le_neg_direct first).trans_eq (neg_neg _), last⟩

end Slab

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
