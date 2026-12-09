module

import Purelib.RationalFunctions.Curve.Turning.RationalMapSynchronization
import TestPurelib.Approximation.Gaussian.Logarithm.PolynomialPath
import Purelib.Polynomial.Clearance.Pair.Enclosure

/-! Synchronization of repeated original nonconstant mapped-word occurrences. -/

namespace TestPurelib.Approximation.Gaussian.Logarithm.RationalMapSynchronization

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell
open Purelib.Geometry.Rational.Plane
open Purelib.Polynomial
open Purelib.Polynomial.Ascending.Rational

/-- The actual nonlinear original cell and its certified reversal. -/
private def reverseMap := RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.compose
  (Cell.map PolynomialPath.cell) (RationalFunctions.Ascending.Rational.Basic.RationalPolynomial.affine 1 (-1))

private def reversed : Cell.Reversal PolynomialPath.cell :=
  Cell.Reversal.ofMap PolynomialPath.cell reverseMap
    (Parameterization.reversal_of_compose _ _ _ (Cell.parameterization PolynomialPath.cell).defined rfl rfl)

private theorem terminalNonzero : PolynomialPath.curve.point PolynomialPath.target.time ≠ 0 := by
  have actual := Cell.Oriented.nonzero (Cell.Oriented.forward PolynomialPath.cell) 1 (by decide) (by decide)
  rw [Cell.Oriented.last] at actual
  exact actual

/-- The original cell is visited three times, with genuine reversals between visits. -/
private def word : Word.Oriented PolynomialPath.differential PolynomialPath.source
    [PolynomialPath.target, PolynomialPath.source, PolynomialPath.target,
      PolynomialPath.source, PolynomialPath.target] :=
  .cons (Cell.Oriented.forward PolynomialPath.cell)
    (.cons (Cell.Oriented.backward PolynomialPath.cell reversed)
      (.cons (Cell.Oriented.forward PolynomialPath.cell)
        (.cons (Cell.Oriented.backward PolynomialPath.cell reversed)
          (.cons (Cell.Oriented.forward PolynomialPath.cell) (.nil _ terminalNonzero)))))

private def first := word.step ⟨0, by decide⟩
private def second := word.step ⟨2, by decide⟩
private def third := word.step ⟨4, by decide⟩

/-- Three separate indexed visits read the same physical parameter and actual map Jacobian. -/
example (time : Rational) :
    Cell.Oriented.sortedReading second time = Cell.Oriented.sortedReading first time ∧
    Cell.Oriented.sortedReading third time = Cell.Oriented.sortedReading first time ∧
    (Cell.Oriented.map second).derivativeEval (Data.Gaussian.Cast.Path.ofCoordinate time) =
      (Cell.Oriented.map first).derivativeEval (Data.Gaussian.Cast.Path.ofCoordinate time) ∧
    (Cell.Oriented.map third).derivativeEval (Data.Gaussian.Cast.Path.ofCoordinate time) =
      (Cell.Oriented.map first).derivativeEval (Data.Gaussian.Cast.Path.ofCoordinate time) :=
  Cell.Oriented.three_readings first second third rfl rfl rfl rfl time

/-- The original preparation is shared with the retained word bank. -/
private def prepared := Turning.Prepared.ofDifferential PolynomialPath.differential
  PolynomialPath.source.time PolynomialPath.target.time

/-- The independent whole scan uses an actual finite clearance on the original nonlinear edge. -/
private def enclosure := Clearance.Pair.Enclosure.Components.prepare
  prepared.edge.realPart prepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds)

private def wholeClearance : Clearance.Pair.Basic.Certificate
    prepared.edge.realPart prepared.edge.imagPart (⟨0, 1, by decide⟩ : Data.Rat.Interval.Bounds) where
  bound := enclosure.normFloor
  positive := by decide +kernel
  lower := fun _ inside => enclosure.normFloor_le inside

private theorem ordered : PolynomialPath.source.time < PolynomialPath.target.time := by
  rw [PolynomialPath.source_time, PolynomialPath.target_time]
  decide

private def whole : Turn.Path.Winding.Comparison prepared.edge 1 := by
  have proper : prepared.edge.start < prepared.edge.stop := by
    rw [prepared.edge_start, prepared.edge_stop]
    exact ordered
  apply Turn.Path.Winding.Comparison.ofClearance _ (by decide) proper
  refine ⟨wholeClearance.bound, wholeClearance.positive, ?_⟩
  intro time inside
  apply wholeClearance.lower time
  change prepared.edge.start ≤ time ∧ time ≤ prepared.edge.stop at inside
  rw [prepared.edge_start, prepared.edge_stop, PolynomialPath.source_time, PolynomialPath.target_time] at inside
  exact inside

private theorem sourceInside : whole.interval.Contains PolynomialPath.source.time := by
  have start := whole.start_eq.trans prepared.edge_start
  exact ⟨start.le, start.symm.le.trans whole.interval.valid⟩

private theorem targetInside : whole.interval.Contains PolynomialPath.target.time := by
  have stop := whole.stop_eq.trans prepared.edge_stop
  exact ⟨whole.interval.valid.trans stop.le, stop.symm.le⟩

private theorem wordStrict (index : Fin 5)
    (_different : (word.sourceIndex index).time ≠ (word.targetIndex index).time) :
    Cell.Oriented.Strict (word.step index) := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact ordered
  | succ index =>
    cases index with
    | zero => exact ordered
    | succ index =>
      cases index with
      | zero => exact ordered
      | succ index =>
        cases index with
        | zero => exact ordered
        | succ index =>
          cases index with
          | zero => exact ordered
          | succ index =>
            exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))))

private theorem wordSourceInside (index : Fin 5) : whole.interval.Contains (word.sourceIndex index).time := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact sourceInside
  | succ index =>
    cases index with
    | zero => exact targetInside
    | succ index =>
      cases index with
      | zero => exact sourceInside
      | succ index =>
        cases index with
        | zero => exact targetInside
        | succ index =>
          cases index with
          | zero => exact sourceInside
          | succ index =>
            exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))))

private theorem wordTargetInside (index : Fin 5) : whole.interval.Contains (word.targetIndex index).time := by
  rcases index with ⟨index, bound⟩
  cases index with
  | zero => exact targetInside
  | succ index =>
    cases index with
    | zero => exact sourceInside
    | succ index =>
      cases index with
      | zero => exact targetInside
      | succ index =>
        cases index with
        | zero => exact sourceInside
        | succ index =>
          cases index with
          | zero => exact targetInside
          | succ index =>
            exact False.elim (Nat.not_lt_zero index (Nat.lt_of_succ_lt_succ
              (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ
                (Nat.lt_of_succ_lt_succ (Nat.lt_of_succ_lt_succ bound))))))

/-- The original word bank materializes each indexed occurrence and its own cached scan. -/
private def bank := Word.Oriented.restrictionBank prepared whole word wordStrict wordSourceInside wordTargetInside
private def firstOccurrence := bank.mappedOccurrence ⟨0, by decide⟩
private def secondOccurrence := bank.mappedOccurrence ⟨2, by decide⟩
private def thirdOccurrence := bank.mappedOccurrence ⟨4, by decide⟩
private def firstBackward := bank.mappedOccurrence ⟨1, by decide⟩
private def secondBackward := bank.mappedOccurrence ⟨3, by decide⟩
private def backward := word.step ⟨1, by decide⟩

/-- Each retained indexed occurrence reads its own clearing at the first occurrence's physical time. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    Turn.Path.value firstOccurrence.clearing.val.edge 1 time =
        Algebra.Quadratic.Pair.scale (Evaluation.scalarEval time firstOccurrence.clearing.val.denominator ^ 2)
          (Turn.Path.value prepared.edge 1 (Cell.Oriented.sortedReading first time)) ∧
    Turn.Path.value secondOccurrence.clearing.val.edge 1 time =
        Algebra.Quadratic.Pair.scale (Evaluation.scalarEval time secondOccurrence.clearing.val.denominator ^ 2)
          (Turn.Path.value prepared.edge 1 (Cell.Oriented.sortedReading first time)) ∧
    Turn.Path.value thirdOccurrence.clearing.val.edge 1 time =
        Algebra.Quadratic.Pair.scale (Evaluation.scalarEval time thirdOccurrence.clearing.val.denominator ^ 2)
          (Turn.Path.value prepared.edge 1 (Cell.Oriented.sortedReading first time)) :=
  ⟨(firstOccurrence.synchronized_value first rfl rfl 1 time inside).2.2,
    (secondOccurrence.synchronized_value first rfl rfl 1 time inside).2.2,
    (thirdOccurrence.synchronized_value first rfl rfl 1 time inside).2.2⟩

/-- Reversed indexed visits retain their actual Jacobian and parent sorted reading. -/
example (time : Rational) (inside : Cell.unitBounds.Contains time) :
    (Cell.Oriented.map backward).derivativeEval (Data.Gaussian.Cast.Path.ofCoordinate time) =
      -(Cell.map PolynomialPath.cell).derivativeEval (Data.Gaussian.Cast.Path.ofCoordinate (1 - time)) ∧
    Cell.Oriented.sortedReading backward time = Cell.Oriented.sortedReading first time ∧
    Turn.Path.value secondBackward.clearing.val.edge 1 time =
      Algebra.Quadratic.Pair.scale (Evaluation.scalarEval time secondBackward.clearing.val.denominator ^ 2)
        (Turn.Path.value prepared.edge 1 (Cell.Oriented.sortedReading backward time)) := by
  refine ⟨?_, ?_, (secondBackward.synchronized_value backward rfl rfl 1 time inside).2.2⟩
  · exact (Cell.Reversal.relation reversed time inside.1 inside.2).2.2
  · exact Cell.Oriented.sortedReading_backward_parent PolynomialPath.cell reversed time inside.1 inside.2

/-- Both reverse entries retain the source bank's original cached clearings. -/
example : firstBackward.clearing.val = bank.sortedClearing ⟨1, by decide⟩ ∧
    secondBackward.clearing.val = bank.sortedClearing ⟨3, by decide⟩ :=
  ⟨firstBackward.clearing.property, secondBackward.clearing.property⟩

/-- The common physical reading really moves from zero to one. -/
example : Cell.Oriented.sortedReading first 0 = 0 ∧ Cell.Oriented.sortedReading first 1 = 1 := by
  change Cell.Oriented.sortedReading (Cell.Oriented.forward PolynomialPath.cell) 0 = 0 ∧
    Cell.Oriented.sortedReading (Cell.Oriented.forward PolynomialPath.cell) 1 = 1
  rw [Cell.Oriented.sortedReading_forward, Cell.Oriented.sortedReading_forward,
    PolynomialPath.cell_map, PolynomialPath.map_eval, PolynomialPath.map_eval]
  exact ⟨rfl, rfl⟩

section ProductOutput

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {leftCurve rightCurve : RationalCurve}
variable {leftDifferential : Differential leftCurve} {rightDifferential : Differential rightCurve}
variable {productDifferential : Differential (leftCurve.mul rightCurve)}
variable {leftSource leftTarget : BranchAt leftCurve} {rightSource rightTarget : BranchAt rightCurve}
variable {productSource productTarget : BranchAt (leftCurve.mul rightCurve)}

/-- Three arbitrary original occurrences compare their actual outputs on any literal shared selected map. -/
example (left : Cell.Oriented leftDifferential leftSource leftTarget)
    (right : Cell.Oriented rightDifferential rightSource rightTarget)
    (product : Cell.Oriented productDifferential productSource productTarget)
    (rightMap : Cell.Oriented.map right = Cell.Oriented.map left)
    (productMap : Cell.Oriented.map product = Cell.Oriented.map left)
    (leftSingletons : ∀ stage, ∃ model, ((Cell.Oriented.primitive left).program.model stage).cells = [model])
    (rightSingletons : ∀ stage, ∃ model, ((Cell.Oriented.primitive right).program.model stage).cells = [model])
    (productSingletons : ∀ stage, ∃ model, ((Cell.Oriented.primitive product).program.model stage).cells = [model]) :
    Equivalence.NamedEquivalent (Cell.Oriented.primitive product).program.output.name
      (CoherentNamed.add (Cell.Oriented.primitive left).program.output
        (Cell.Oriented.primitive right).program.output).name :=
  Cell.Oriented.commonMap_product_output left right product rightMap productMap
    leftSingletons rightSingletons productSingletons

/-- The same original admissions retain all three physical denominator and nonzero guards. -/
example (left : Cell.Oriented leftDifferential leftSource leftTarget)
    (right : Cell.Oriented rightDifferential rightSource rightTarget)
    (product : Cell.Oriented productDifferential productSource productTarget)
    (rightMap : Cell.Oriented.map right = Cell.Oriented.map left)
    (productMap : Cell.Oriented.map product = Cell.Oriented.map left)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let physical := ((Cell.Oriented.map left).eval (Data.Gaussian.Cast.Path.ofCoordinate time)).re
    leftCurve.denominatorAt physical ≠ 0 ∧ leftCurve.point physical ≠ 0 ∧
      rightCurve.denominatorAt physical ≠ 0 ∧ rightCurve.point physical ≠ 0 ∧
      (leftCurve.mul rightCurve).denominatorAt physical ≠ 0 ∧ (leftCurve.mul rightCurve).point physical ≠ 0 :=
  Cell.Oriented.commonMap_product_domains left right product rightMap productMap time lower upper

/-- Genuine backward cells use their selected reversed maps and original reversed programs in the same law. -/
example (left : Cell leftDifferential leftTarget leftSource) (leftReverse : Cell.Reversal left)
    (right : Cell rightDifferential rightTarget rightSource) (rightReverse : Cell.Reversal right)
    (product : Cell productDifferential productTarget productSource) (productReverse : Cell.Reversal product)
    (rightMap : Cell.Reversal.map rightReverse = Cell.Reversal.map leftReverse)
    (productMap : Cell.Reversal.map productReverse = Cell.Reversal.map leftReverse)
    (leftSingletons : ∀ stage, ∃ model, ((Cell.Reversal.primitive leftReverse).program.model stage).cells = [model])
    (rightSingletons : ∀ stage, ∃ model, ((Cell.Reversal.primitive rightReverse).program.model stage).cells = [model])
    (productSingletons : ∀ stage, ∃ model,
      ((Cell.Reversal.primitive productReverse).program.model stage).cells = [model]) :
    Equivalence.NamedEquivalent (Cell.Reversal.primitive productReverse).program.output.name
      (CoherentNamed.add (Cell.Reversal.primitive leftReverse).program.output
        (Cell.Reversal.primitive rightReverse).program.output).name :=
  Cell.Oriented.commonMap_product_output (.backward left leftReverse) (.backward right rightReverse)
    (.backward product productReverse) rightMap productMap leftSingletons rightSingletons productSingletons

end ProductOutput

section WordProductOutput

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The actual five-visit word compares with supplied matched factor and product words.

The other two original words, their selected-map equalities and the singleton
witnesses remain explicit inputs; the existing word alone cannot supply them.
-/
example {rightCurve : RationalCurve} {rightDifferential : Differential rightCurve}
    {productDifferential : Differential (PolynomialPath.curve.mul rightCurve)}
    {rightSource : BranchAt rightCurve} {productSource : BranchAt (PolynomialPath.curve.mul rightCurve)}
    {rightTargets : List (BranchAt rightCurve)}
    {productTargets : List (BranchAt (PolynomialPath.curve.mul rightCurve))}
    (right : Word.Oriented rightDifferential rightSource rightTargets)
    (product : Word.Oriented productDifferential productSource productTargets)
    (rightLength : 5 = rightTargets.length) (productLength : 5 = productTargets.length)
    (rightMap : ∀ index : Fin 5,
      Cell.Oriented.map (right.step (Fin.cast rightLength index)) = Cell.Oriented.map (word.step index))
    (productMap : ∀ index : Fin 5,
      Cell.Oriented.map (product.step (Fin.cast productLength index)) = Cell.Oriented.map (word.step index))
    (leftSingletons : ∀ index stage, ∃ model,
      ((Cell.Oriented.primitive (word.step index)).program.model stage).cells = [model])
    (rightSingletons : ∀ index stage, ∃ model,
      ((Cell.Oriented.primitive (right.step index)).program.model stage).cells = [model])
    (productSingletons : ∀ index stage, ∃ model,
      ((Cell.Oriented.primitive (product.step index)).program.model stage).cells = [model]) :
    Equivalence.NamedEquivalent
      (RefinementProgram.outputSum (product.primitiveTo product.terminal rfl).programs).name
      (CoherentNamed.add (RefinementProgram.outputSum (word.primitiveTo word.terminal rfl).programs)
        (RefinementProgram.outputSum (right.primitiveTo right.terminal rfl).programs)).name :=
  Word.Oriented.commonMap_product_output word right product word.terminal right.terminal product.terminal
    rfl rfl rfl rightLength productLength rightMap productMap
    leftSingletons rightSingletons productSingletons

end WordProductOutput

end TestPurelib.Approximation.Gaussian.Logarithm.RationalMapSynchronization
