module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Rate
public import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Terminal allowances in the same original implicit trim clock -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.RateBounds

open Purelib.Data.List.Rat.Linear (sum_mul_right)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Integration.Partition renaming Interval → ClockCell
open Purelib.Integration.Partition.Interval (Chain)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {box : Box} {normal : Fin 3}
  {first : DerivativeRanges equation box} {last : DerivativeRanges trim box}
  {patch : Patch equation box normal} {ranges : SecantRanges trim box}
  {firstJet : PolynomialJet first} {lastJet : PolynomialJet last} {clock : Bool}
  {signed : StrictSign (patch.trimSlopeRange ranges (solvingAxis normal clock))}

/-- A forward subchain of the retained terminal interval pays its entire signed reading. -/
private theorem terminal_abs_le {start finish : Rational} {cells : List ClockCell}
    (chain : Chain start finish cells) (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (exit : Data.Rat.Interval.Bounds) (startIn : exit.Contains start) (finishIn : exit.Contains finish)
    (read : ClockCell → Rational) {ceiling : Rational} (nonnegative : 0 ≤ ceiling)
    (bounded : ∀ cell ∈ cells, Fraction.abs (read cell) ≤ ceiling) :
    Fraction.abs (cells.map fun cell => cell.signedLength * read cell).sum ≤ exit.width * ceiling := by
  have zero : (cells.map fun cell => cell.signedLength * (0 : Rational)).sum = 0 := by
    rw [sum_mul_right ClockCell.signedLength 0 cells, Fraction.Field.mul_zero_direct]
  have omitZero (value : Rational) : value - 0 = value := by ring1
  have paid := chain.weightedReading_sub_le ordered read (fun _ => 0) (fun cell member => by
    rw [omitZero]
    exact bounded cell member)
  rw [zero, omitZero] at paid
  have width : finish - start ≤ exit.width :=
    Arithmetic.sub_le_sub_direct finishIn.2 startIn.1
  exact paid.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct width nonnegative)

/-- Charge original signed terminal samples to the retained exit width.

Each weight is the exact width of a cell in the original forward clock.
Signed traversal is applied to the same sampled differential. Both
endpoints belong to the retained terminal bracket, so the allowance also
covers strictly shorter terminal refinements inside that bracket.
-/
public theorem terminalReadings_le (saved : RateBounds patch ranges firstJet lastJet clock signed)
    {start finish : Rational} {cells : List ClockCell} (chain : Chain start finish cells)
    (ordered : ∀ cell ∈ cells, cell.start ≤ cell.finish)
    (exit : Data.Rat.Interval.Bounds) (startIn : exit.Contains start) (finishIn : exit.Contains finish)
    (tags : ClockCell → {point : Fin 3 → Rational // box.Contains point}) (grid : Quadrature) (forward : Bool) :
    let motion := fun cell =>
      differentialAt patch ranges firstJet lastJet clock signed (tags cell).val (tags cell).property
    Fraction.abs (cells.map fun cell => cell.signedLength * (motion cell).periodGeodesic grid forward).sum ≤
      exit.width * saved.geodesic ∧
    Fraction.abs (cells.map fun cell => cell.signedLength * (motion cell).periodConnection grid forward).sum ≤
      exit.width * saved.connection :=
  ⟨terminal_abs_le chain ordered exit startIn finishIn _ saved.geodesic_nonneg
      (fun cell _ => (saved.rates_le (tags cell).val (tags cell).property grid forward).1),
    terminal_abs_le chain ordered exit startIn finishIn _ saved.connection_nonneg
      (fun cell _ => (saved.rates_le (tags cell).val (tags cell).property grid forward).2)⟩

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.RateBounds
