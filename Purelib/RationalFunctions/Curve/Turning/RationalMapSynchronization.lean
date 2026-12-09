module

public import Purelib.RationalFunctions.Curve.Turning.RationalMapWord
import Purelib.RationalFunctions.Curve.Logarithm.Admission
public import Purelib.RationalFunctions.Curve.Logarithm.Product
import Purelib.Tactic.Ring
import Purelib.Integration.Program.Gaussian.Combination

/-!
# Synchronization of original mapped occurrences

Equality of the selected original rational maps, together with the actual
orientation correspondence, synchronizes sorted physical readings. Equality of
maps also identifies the actual quotient-rule Jacobians, independently of
any cancellation or equality of endpoint readings.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell.Oriented

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.RationalFunctions.Ascending.Rational.Basic (RationalPolynomial)

variable {leftCurve rightCurve : RationalCurve}
variable {leftDifferential : Differential leftCurve} {rightDifferential : Differential rightCurve}
variable {leftSource leftTarget : BranchAt leftCurve} {rightSource rightTarget : BranchAt rightCurve}

/-- Equal original selected maps and equal directions give the same sorted physical reading. -/
theorem sortedReading_eq_of_map_eq (left : Oriented leftDifferential leftSource leftTarget)
    (right : Oriented rightDifferential rightSource rightTarget)
    (sameMap : map left = map right) (sameDirection : left.isBackward = right.isBackward)
    (time : Rational) : sortedReading left time = sortedReading right time := by
  unfold sortedReading
  rw [sameMap, sameDirection]

/-- Equal original selected maps have the same actual quotient-rule Jacobian. -/
theorem jacobian_eq_of_map_eq (left : Oriented leftDifferential leftSource leftTarget)
    (right : Oriented rightDifferential rightSource rightTarget)
    (sameMap : map left = map right) (time : Rational) :
    (map left).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (map right).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) := by
  rw [sameMap]

/-- Three original occurrences with the same selected map and direction have common sorted readings and Jacobians. -/
theorem three_readings {thirdCurve : RationalCurve} {thirdDifferential : Differential thirdCurve}
    {thirdSource thirdTarget : BranchAt thirdCurve}
    (left : Oriented leftDifferential leftSource leftTarget)
    (right : Oriented rightDifferential rightSource rightTarget)
    (third : Oriented thirdDifferential thirdSource thirdTarget)
    (rightMap : map right = map left) (thirdMap : map third = map left)
    (rightDirection : right.isBackward = left.isBackward) (thirdDirection : third.isBackward = left.isBackward)
    (time : Rational) :
    sortedReading right time = sortedReading left time ∧ sortedReading third time = sortedReading left time ∧
    (map right).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (map left).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) ∧
    (map third).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (map left).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) :=
  ⟨sortedReading_eq_of_map_eq right left rightMap rightDirection time,
    sortedReading_eq_of_map_eq third left thirdMap thirdDirection time,
    jacobian_eq_of_map_eq right left rightMap time, jacobian_eq_of_map_eq third left thirdMap time⟩

private theorem identity_eval (time : Rational) :
    (RationalPolynomial.affine 0 1).eval
      (Gaussian.Cast.Path.ofCoordinate time) = Gaussian.Cast.Path.ofCoordinate time := by
  change (RationalPolynomial.affine 0 1).eval
    (⟨time, 0⟩ : Gaussian.Basic.Canonical) = ⟨time, 0⟩
  rw [RationalPolynomial.affine_eval]
  apply Gaussian.Basic.ext
  · change 0 + 1 * time = time
    ring1
  · rfl

/-- An original identity-map occurrence supplies its original physical coefficient admission.

The singleton evidence names each retained program model. The map equation is
an equality of the original rational-polynomial tables, so evaluation and the
quotient-rule Jacobian both follow from the affine map laws.
-/
theorem identity_admits (cell : Oriented leftDifferential leftSource leftTarget)
    (identity : map cell = RationalPolynomial.affine 0 1)
    (singletons : ∀ stage, ∃ model, ((primitive cell).program.model stage).cells = [model]) :
    (primitive cell).program.Admits (fun time => leftDifferential.tangent time / leftCurve.point time) := by
  apply (admits cell singletons).congr
  intro time _ _
  rw [identity, identity_eval, RationalPolynomial.affine_derivativeEval]
  change (leftDifferential.tangent time / leftCurve.point time) * 1 = _
  rw [Data.Gaussian.Basic.mul_one]

/-- The actual identity-map occurrence supplies its original physical denominator and nonzero guards. -/
theorem identity_domain (cell : Oriented leftDifferential leftSource leftTarget)
    (identity : map cell = RationalPolynomial.affine 0 1)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    leftCurve.denominatorAt time ≠ 0 ∧ leftCurve.point time ≠ 0 := by
  have actual := admission cell 0 time lower upper
  rw [identity, identity_eval] at actual
  exact ⟨actual.1, actual.2.1⟩

/-- The three original occurrences admit their own physical domains at the same selected-map reading.

Each denominator and nonzero guard comes from its own occurrence's admission.
The shared reading is an equality of the actual selected rational maps, with no
assumption about sorted traversal orientation.
-/
theorem commonMap_product_domains {productDifferential : Differential (leftCurve.mul rightCurve)}
    {productSource productTarget : BranchAt (leftCurve.mul rightCurve)}
    (left : Oriented leftDifferential leftSource leftTarget)
    (right : Oriented rightDifferential rightSource rightTarget)
    (product : Oriented productDifferential productSource productTarget)
    (rightMap : map right = map left) (productMap : map product = map left)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let physical := ((map left).eval (Gaussian.Cast.Path.ofCoordinate time)).re
    leftCurve.denominatorAt physical ≠ 0 ∧ leftCurve.point physical ≠ 0 ∧
      rightCurve.denominatorAt physical ≠ 0 ∧ rightCurve.point physical ≠ 0 ∧
      (leftCurve.mul rightCurve).denominatorAt physical ≠ 0 ∧ (leftCurve.mul rightCurve).point physical ≠ 0 := by
  have leftDomain := admission left 0 time lower upper
  have rightDomain := admission right 0 time lower upper
  have productDomain := admission product 0 time lower upper
  rw [rightMap] at rightDomain
  rw [productMap] at productDomain
  exact ⟨leftDomain.1, leftDomain.2.1, rightDomain.1, rightDomain.2.1, productDomain.1, productDomain.2.1⟩

/-- Original product occurrences with the same selected map compare their retained program outputs.

Each supplied singleton witness identifies a model cell of the corresponding
original program. The product rule is applied at the actual selected map
reading, using each factor occurrence's own physical-domain admission. All
three coefficients retain the selected map's actual signed Jacobian, including
for backward occurrences. Sorted-time comparisons require their separate
orientation correspondence.
-/
def commonMap_product_output {productDifferential : Differential (leftCurve.mul rightCurve)}
    {productSource productTarget : BranchAt (leftCurve.mul rightCurve)}
    (left : Oriented leftDifferential leftSource leftTarget)
    (right : Oriented rightDifferential rightSource rightTarget)
    (product : Oriented productDifferential productSource productTarget)
    (rightMap : map right = map left) (productMap : map product = map left)
    (leftSingletons : ∀ stage, ∃ model, ((primitive left).program.model stage).cells = [model])
    (rightSingletons : ∀ stage, ∃ model, ((primitive right).program.model stage).cells = [model])
    (productSingletons : ∀ stage, ∃ model, ((primitive product).program.model stage).cells = [model]) :
    Approximation.Gaussian.Equivalence.NamedEquivalent (primitive product).program.output.name
      (Approximation.Gaussian.Name.Coherent.CoherentNamed.add
        (primitive left).program.output (primitive right).program.output).name := by
  have leftAdmitted := admits left leftSingletons
  have rightAdmitted := admits right rightSingletons
  have productAdmitted := admits product productSingletons
  rw [rightMap] at rightAdmitted
  rw [productMap] at productAdmitted
  apply productAdmitted.add_output_equivalent leftAdmitted rightAdmitted
  intro time lower upper
  have domains := commonMap_product_domains left right product rightMap productMap time lower upper
  have productRule := leftDifferential.logarithmic_mul rightDifferential productDifferential
    ((map left).eval (Gaussian.Cast.Path.ofCoordinate time)).re
    domains.1 domains.2.2.1 domains.2.1 domains.2.2.2.1
  rw [productRule]
  ring1

/-- Original product occurrences with an identity map compare their retained program outputs.

Each singleton premise concerns the corresponding original program model. The
factor domains and nonzero witnesses are obtained from those occurrences'
original admissions, and the existing product law performs the comparison.
-/
def identity_product_output {productDifferential : Differential (leftCurve.mul rightCurve)}
    {productSource productTarget : BranchAt (leftCurve.mul rightCurve)}
    (left : Oriented leftDifferential leftSource leftTarget)
    (right : Oriented rightDifferential rightSource rightTarget)
    (product : Oriented productDifferential productSource productTarget)
    (leftIdentity : map left = RationalPolynomial.affine 0 1)
    (rightMap : map right = map left) (productMap : map product = map left)
    (leftSingletons : ∀ stage, ∃ model, ((primitive left).program.model stage).cells = [model])
    (rightSingletons : ∀ stage, ∃ model, ((primitive right).program.model stage).cells = [model])
    (productSingletons : ∀ stage, ∃ model, ((primitive product).program.model stage).cells = [model]) :
    Approximation.Gaussian.Equivalence.NamedEquivalent (primitive product).program.output.name
      (Approximation.Gaussian.Name.Coherent.CoherentNamed.add
        (primitive left).program.output (primitive right).program.output).name := by
  have rightIdentity := rightMap.trans leftIdentity
  have productIdentity := productMap.trans leftIdentity
  exact Logarithm.Product.program_output leftDifferential rightDifferential productDifferential
    (primitive left).program (primitive right).program (primitive product).program
    (identity_admits left leftIdentity leftSingletons)
    (identity_admits right rightIdentity rightSingletons)
    (identity_admits product productIdentity productSingletons)
    (fun time lower upper => (identity_domain left leftIdentity time lower upper).1)
    (fun time lower upper => (identity_domain right rightIdentity time lower upper).1)
    (fun time lower upper => (identity_domain left leftIdentity time lower upper).2)
    (fun time lower upper => (identity_domain right rightIdentity time lower upper).2)

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Cell.Oriented

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational.Plane
open Purelib.Geometry.Rational.Plane.Turn.Path
open Purelib.Polynomial.Ascending.Rational
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

private theorem programs_indexed {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets) (finish : BranchAt curve)
    (same : word.terminal = finish) {count : Nat} (length_eq : count = targets.length) :
    List.ofFn (fun index : Fin count =>
      (Cell.Oriented.primitive (word.step (Fin.cast length_eq index))).program) =
        (word.primitiveTo finish same).programs := by
  rw [primitiveTo_programs, ← word.map_positions (fun cell => (Cell.Oriented.primitive cell).program),
    word.positions_eq, Data.List.OfFn.Basic.map_ofFn]
  exact Data.List.OfFn.Basic.ofFn_cast length_eq
    (fun index => (Cell.Oriented.primitive (word.step index)).program)

/-- Matched original words compare their ordered primitive-program output sums.

The three actual words have equal lengths and each matched original position
supplies the selected-map equalities and its own singleton model witnesses.
The result retains each assembler's original program list and occurrence order.
No correspondence between independently refined words is inferred.
-/
def commonMap_product_output {leftCurve rightCurve : RationalCurve}
    {leftDifferential : Differential leftCurve} {rightDifferential : Differential rightCurve}
    {productDifferential : Differential (leftCurve.mul rightCurve)}
    {leftSource : BranchAt leftCurve} {rightSource : BranchAt rightCurve}
    {productSource : BranchAt (leftCurve.mul rightCurve)}
    {leftTargets : List (BranchAt leftCurve)} {rightTargets : List (BranchAt rightCurve)}
    {productTargets : List (BranchAt (leftCurve.mul rightCurve))}
    (left : Oriented leftDifferential leftSource leftTargets)
    (right : Oriented rightDifferential rightSource rightTargets)
    (product : Oriented productDifferential productSource productTargets)
    (leftFinish : BranchAt leftCurve) (rightFinish : BranchAt rightCurve)
    (productFinish : BranchAt (leftCurve.mul rightCurve))
    (leftTerminal : left.terminal = leftFinish) (rightTerminal : right.terminal = rightFinish)
    (productTerminal : product.terminal = productFinish)
    (rightLength : leftTargets.length = rightTargets.length)
    (productLength : leftTargets.length = productTargets.length)
    (rightMap : ∀ index : Fin leftTargets.length,
      Cell.Oriented.map (right.step (Fin.cast rightLength index)) = Cell.Oriented.map (left.step index))
    (productMap : ∀ index : Fin leftTargets.length,
      Cell.Oriented.map (product.step (Fin.cast productLength index)) = Cell.Oriented.map (left.step index))
    (leftSingletons : ∀ index stage, ∃ model,
      ((Cell.Oriented.primitive (left.step index)).program.model stage).cells = [model])
    (rightSingletons : ∀ index stage, ∃ model,
      ((Cell.Oriented.primitive (right.step index)).program.model stage).cells = [model])
    (productSingletons : ∀ index stage, ∃ model,
      ((Cell.Oriented.primitive (product.step index)).program.model stage).cells = [model]) :
    Equivalence.NamedEquivalent
      (RefinementProgram.outputSum (product.primitiveTo productFinish productTerminal).programs).name
      (CoherentNamed.add (RefinementProgram.outputSum (left.primitiveTo leftFinish leftTerminal).programs)
        (RefinementProgram.outputSum (right.primitiveTo rightFinish rightTerminal).programs)).name := by
  let leftProgram := fun index : Fin leftTargets.length => (Cell.Oriented.primitive (left.step index)).program
  let rightProgram := fun index : Fin leftTargets.length =>
    (Cell.Oriented.primitive (right.step (Fin.cast rightLength index))).program
  let productProgram := fun index : Fin leftTargets.length =>
    (Cell.Oriented.primitive (product.step (Fin.cast productLength index))).program
  have compared := RefinementProgram.outputSum_add productProgram leftProgram rightProgram
    (List.ofFn fun index : Fin leftTargets.length => index)
    (fun index _ => Cell.Oriented.commonMap_product_output (left.step index)
      (right.step (Fin.cast rightLength index)) (product.step (Fin.cast productLength index))
      (rightMap index) (productMap index) (leftSingletons index)
      (rightSingletons (Fin.cast rightLength index)) (productSingletons (Fin.cast productLength index)))
  rw [Data.List.OfFn.Basic.map_ofFn, Data.List.OfFn.Basic.map_ofFn, Data.List.OfFn.Basic.map_ofFn] at compared
  change Equivalence.NamedEquivalent
    (RefinementProgram.outputSum (List.ofFn fun index : Fin leftTargets.length =>
      (Cell.Oriented.primitive (product.step (Fin.cast productLength index))).program)).name
    (CoherentNamed.add (RefinementProgram.outputSum (List.ofFn fun index : Fin leftTargets.length =>
      (Cell.Oriented.primitive (left.step index)).program))
      (RefinementProgram.outputSum (List.ofFn fun index : Fin leftTargets.length =>
        (Cell.Oriented.primitive (right.step (Fin.cast rightLength index))).program))).name at compared
  have leftPrograms : (List.ofFn fun index : Fin leftTargets.length =>
      (Cell.Oriented.primitive (left.step index)).program) =
        (left.primitiveTo leftFinish leftTerminal).programs := by
    rw [primitiveTo_programs, ← left.map_positions (fun cell => (Cell.Oriented.primitive cell).program),
      left.positions_eq, Data.List.OfFn.Basic.map_ofFn]
    rfl
  rw [
    programs_indexed product productFinish productTerminal productLength,
    leftPrograms,
    programs_indexed right rightFinish rightTerminal rightLength] at compared
  exact compared

variable {curve : RationalCurve} {source : BranchAt curve} {targets : List (BranchAt curve)}
variable {start stop parameter : Rational} {prepared : Turning.Prepared curve start stop}
variable {whole : Winding.Comparison prepared.edge parameter}
variable {word : Oriented prepared.differential source targets}
variable {strict : ∀ index, (word.sourceIndex index).time ≠ (word.targetIndex index).time →
  Cell.Oriented.Strict (word.step index)}
variable {sourceInside : ∀ index, whole.interval.Contains (word.sourceIndex index).time}
variable {targetInside : ∀ index, whole.interval.Contains (word.targetIndex index).time}

/-- A retained indexed clearing reads at another original occurrence's synchronized physical time.

The occurrence keeps its original bank, index, scan, entry and complete clearing.
Equality of the actual selected maps supplies the Jacobian equality; equality
of the retained directions supplies the sorted-parameter correspondence. The
map domain comes from this occurrence's own original cell admission.
-/
theorem RestrictionBank.MappedOccurrence.synchronized_value
    {bank : RestrictionBank prepared whole word strict sourceInside targetInside} {index : Fin targets.length}
    (occurrence : bank.MappedOccurrence index)
    {referenceCurve : RationalCurve} {referenceDifferential : Differential referenceCurve}
    {referenceSource referenceTarget : BranchAt referenceCurve}
    (reference : Cell.Oriented referenceDifferential referenceSource referenceTarget)
    (sameMap : Cell.Oriented.map (word.step index) = Cell.Oriented.map reference)
    (sameDirection : (word.step index).isBackward = reference.isBackward)
    (axis time : Rational) (inside : Cell.unitBounds.Contains time) :
    (Cell.Oriented.map (word.step index)).Defined (Gaussian.Cast.Path.ofCoordinate time) ∧
    (Cell.Oriented.map (word.step index)).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) =
      (Cell.Oriented.map reference).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) ∧
    Turn.Path.value occurrence.clearing.val.edge axis time =
      Algebra.Quadratic.Pair.scale (Evaluation.scalarEval time occurrence.clearing.val.denominator ^ 2)
        (Turn.Path.value prepared.edge axis (Cell.Oriented.sortedReading reference time)) := by
  refine ⟨Cell.Oriented.defined (word.step index) time inside.1 inside.2,
    Cell.Oriented.jacobian_eq_of_map_eq (word.step index) reference sameMap time, ?_⟩
  rw [← Cell.Oriented.sortedReading_eq_of_map_eq (word.step index) reference sameMap sameDirection time]
  exact occurrence.clearing.val.value axis time inside

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end
