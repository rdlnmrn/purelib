module

public import Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Fraction.Order.Field

/-! # Pay the original endpoint comparisons at a chosen finite tolerance -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Rational.Geometric.Search (Selection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

variable {firstInput sourceOutput continuedOutput lastInput : GeometricApproximation}
  {sourceScale continuedScale threshold allowance : Rational}
  {firstStart sourceStart continuedStart lastStart : Nat}

/-- Prepare both original named comparisons and their two residual requests at the chosen tolerance.

Every returned stage comes from the named equivalences or a bounded
quarter-radius search. Both endpoint and root programs are held values.
-/
public def prepare (firstInput sourceOutput continuedOutput lastInput : GeometricApproximation)
    (sourceCompared : NamedEquivalent firstInput.toApproximation.toNamed sourceOutput.toApproximation.toNamed)
    (targetCompared : NamedEquivalent continuedOutput.toApproximation.toNamed lastInput.toApproximation.toNamed)
    (sourceScale continuedScale threshold allowance : Rational)
    (sourceNonnegative : 0 ≤ sourceScale) (continuedNonnegative : 0 ≤ continuedScale)
    (thresholdPositive : 0 < threshold) (allowancePositive : 0 < allowance)
    (firstStart sourceStart continuedStart lastStart : Nat) :
    ParameterChord firstInput sourceOutput continuedOutput lastInput
      sourceScale continuedScale threshold allowance firstStart sourceStart continuedStart lastStart :=
  let first := (GeometricApproximation.equivalent_of_named firstInput sourceOutput sourceCompared).compare
    firstStart sourceStart allowance allowancePositive
  let last := (GeometricApproximation.equivalent_of_named continuedOutput lastInput targetCompared).compare
    continuedStart lastStart allowance allowancePositive
  let half := allowance / 2
  let halfPositive : 0 < half := Field.div_pos_direct allowancePositive (by decide)
  let source := Selection.build sourceScale sourceNonnegative first.rightIndex (min threshold half)
    (Basic.lt_min thresholdPositive halfPositive)
  let continued := Selection.build continuedScale continuedNonnegative last.leftIndex half halfPositive
  ⟨first, last, source, continued⟩

/-- Read the common stage of the four original paid comparisons and residual requests. -/
public def coveredFloor (paid : ParameterChord firstInput sourceOutput continuedOutput lastInput
    sourceScale continuedScale threshold allowance firstStart sourceStart continuedStart lastStart) : Nat :=
  Nat.max (Nat.max paid.first.leftIndex paid.sourceRequest.stage)
    (Nat.max paid.continuedRequest.stage paid.last.rightIndex)

/-- The same covered stage pays both original programs and both root residual clocks. -/
public theorem coveredFloor_covers (paid : ParameterChord firstInput sourceOutput continuedOutput lastInput
    sourceScale continuedScale threshold allowance firstStart sourceStart continuedStart lastStart) :
    paid.CoveredAt paid.coveredFloor := by
  open Purelib.Data in
  exact ⟨(Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _),
    (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_left _ _),
    (Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_right _ _),
    (Nat.Order.le_max_right _ _).trans (Nat.Order.le_max_right _ _)⟩

end Purelib.Curves.Superelliptic.Charts.Infinity.Variation.ParameterChord
