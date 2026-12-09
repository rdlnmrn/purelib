module

public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Data.Gaussian.Norm.Basic
public import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Clocked geometric allowances for actual path endpoint readings -/

namespace Purelib.Integration.Program.Gaussian

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius quarterRadius_antitone)

/-- The geometric allowance of one actual stage-indexed path endpoint. -/
@[expose] public def ParameterObservation (reading : Nat → Canonical) : Type :=
  {scale : Rational // 0 ≤ scale ∧ ∀ earlier later, earlier ≤ later →
    normSq (reading later - reading earlier) ≤ quarterRadius scale earlier}

/-- Two observations above a common floor obey the retained geometric allowance.

Each reading keeps its own independent stage. Only their actual order
determines which original geometric tail supplies the estimate.
-/
public theorem ParameterObservation.gap_of_floors_le {reading : Nat → Canonical}
    (paid : ParameterObservation reading) {floor first last : Nat}
    (firstFloor : floor ≤ first) (lastFloor : floor ≤ last) :
    normSq (reading last - reading first) ≤ quarterRadius paid.val floor := by
  rcases Nat.le_total first last with order | order
  · exact Basic.le_trans _ _ _ (paid.property.2 first last order)
      (quarterRadius_antitone paid.property.1 firstFloor)
  · rw [Gaussian.Norm.Bounds.normSq_sub_symm (reading last) (reading first)]
    exact Basic.le_trans _ _ _ (paid.property.2 last first order)
      (quarterRadius_antitone paid.property.1 lastFloor)

/-- Read the same observation along a schedule that stays above the requested index.

The reported allowance is unchanged. Even when the underlying stage order
reverses, both stages stay above the earlier requested index.
-/
public def ParameterObservation.atStages {reading : Nat → Canonical} (paid : ParameterObservation reading)
    (stages : Nat → Nat) (floor : ∀ index, index ≤ stages index) :
    ParameterObservation (fun index => reading (stages index)) :=
  ⟨paid.val, paid.property.1, fun earlier later ordered =>
    paid.gap_of_floors_le (floor earlier) (Nat.le_trans ordered (floor later))⟩

end Purelib.Integration.Program.Gaussian
