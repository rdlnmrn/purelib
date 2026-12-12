module

import Purelib.Approximation.Matrix.Operational.Named
import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Stationary
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
public import Purelib.Approximation.Gaussian.Logarithm.Real.Progressive.Positive.Coherent
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Endpoint.Observation
public import Purelib.RationalFunctions.Curve.Logarithm.Angular
import Purelib.Geometry.Rational.Plane.Turn.Path
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Arithmetic.Neg
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Approximation.Gaussian.Coherent.Additive

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# Stationary signed-word endpoint potentials

A stationary signed word retains its original occurrence order. Its actual
endpoint parameters and hence their squared norms agree; the independent
canonical endpoint observations are compared at the same retained direction.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.RationalCurve.Turning
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Integration.CertifiedProgram
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Integration.Path.Primitive
open Purelib.Approximation.Gaussian.Coherent.Additive (subtractName)

/-- Stationarity at every original occurrence identifies the word's actual endpoint parameters. -/
theorem stationary_terminal {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time) :
    source.time = (terminal word).time := by
  induction word with
  | nil => rfl
  | cons head tail ih =>
      have first := same ⟨0, Nat.zero_lt_succ _⟩
      have rest := ih (fun index => same index.succ)
      exact first.trans rest

/-- The actual endpoint squared norms agree for the same stationary word. -/
theorem stationary_norm {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time) :
    Gaussian.Norm.Basic.normSq (curve.point source.time) =
      Gaussian.Norm.Basic.normSq (curve.point (terminal word).time) :=
  congrArg (fun time => Gaussian.Norm.Basic.normSq (curve.point time)) (stationary_terminal word same)

/-- The retained scan's endpoint directions agree at the actual stationary parameters. -/
theorem stationary_direction {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop) :
    scan.traversal.initial.direction = scan.traversal.terminal.direction := by
  have ends : scan.interval.lower = scan.interval.upper :=
    scan.start_eq.trans (prepared.edge_start.trans
      (source_eq.symm.trans ((stationary_terminal word same).trans (terminal_eq.trans
        (prepared.edge_stop.symm.trans scan.stop_eq.symm)))))
  apply Path.Sample.direction_eq_of_value_eq
  exact congrArg (Path.value prepared.edge 1) ends

/-- The original stationary word's independently retained scan has zero crossings.

The comparison keeps its own original traversal and cover. Every point in
the retained interval is its common physical parameter, so the cover's
actual imaginary signs agree, including on the positive-real cut.
-/
theorem stationary_crossings {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop) :
    scan.traversal.crossings = 0 := by
  have ends : scan.interval.lower = scan.interval.upper :=
    scan.start_eq.trans (prepared.edge_start.trans
      (source_eq.symm.trans ((stationary_terminal word same).trans (terminal_eq.trans
        (prepared.edge_stop.symm.trans scan.stop_eq.symm)))))
  apply scan.traversal.crossings_eq.trans
  apply scan.traversal.cover.crossings_zero_of_imaginary_sign
    (Sign.ofCoordinate (prepared.edge.imagPart.eval scan.interval.lower))
  intro time inside
  have equal : time = scan.interval.lower := Basic.le_antisymm _ _ (ends ▸ inside.2) inside.1
  rw [equal]

/-- Equal positive rational inputs give the same original positive logarithm program. -/
private theorem positiveLog_eq (first last : Rational) (firstPositive : 0 < first) (lastPositive : 0 < last)
    (same : first = last) :
    Positive.Coherent.positiveLog (Named.exact (coordinate first)) (PositiveReal.exact first firstPositive) =
      Positive.Coherent.positiveLog (Named.exact (coordinate last)) (PositiveReal.exact last lastPositive) := by
  cases same
  rfl

/-- Independently retained endpoint observations of a stationary word have equivalent actual potentials.

The positive logarithms use the actual squared norms and their supplied
positivity proofs. Both canonical endpoint observations retain their own
prefixes and output-to-geometry comparisons, while the stationary original
word and independent scan derive their common norm and direction.
-/
def stationary_potentials {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop)
    (canonical : Source 1) (period : Program Source.periodOperations)
    (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × Geometric.GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
    (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
    (firstCompared : NamedEquivalent first.fold.1.name (geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (geometricNamed last.fold.2).name)
    (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.time))
    (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))
    (firstPotential lastPotential : CoherentNamed)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.time))))
          (PositiveReal.exact _ firstPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))))
          (PositiveReal.exact _ lastPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) last.fold.1)) :
    NamedEquivalent firstPotential.name lastPotential.name := by
  have radius := positiveLog_eq _ _ firstPositive lastPositive (stationary_norm word same)
  have angular := Source.Endpoint.Observation.equivalent_ofComparisons canonical period periodOriginal periodFold
    periodGeometricOriginal scan.traversal.initial.direction scan.traversal.terminal.direction
    (stationary_direction word same prepared scan source_eq terminal_eq) first last firstCompared lastCompared
  rewrite [firstOriginal, lastOriginal, radius]
  apply Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
  · exact NamedEquivalent.refl _
  · exact Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects _ _ _ _
      (NamedEquivalent.refl _) angular

/-- The original stationary integral compares with its actual target-minus-source potential increment.

The same ordered signed occurrences and their independently saved geometric
observations pay the original integral against zero. The independently saved
endpoint observations and the actual norm and direction identities cancel
only the target-minus-source potential increment; no endpoint reading is
assumed.
-/
def stationary_increment {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop)
    (canonical : Source 1) (period : Program Source.periodOperations)
    (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × Geometric.GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
    (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
    (firstCompared : NamedEquivalent first.fold.1.name (geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (geometricNamed last.fold.2).name)
    (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.time))
    (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))
    (firstPotential lastPotential : CoherentNamed)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.time))))
          (PositiveReal.exact _ firstPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))))
          (PositiveReal.exact _ lastPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) last.fold.1))
    (integral : PrimitivePath.Integral word.primitive)
    (geometric : Fin targets.length → Geometric.GeometricApproximation)
    (geometricOriginal : ∀ index, geometric index = (Cell.Oriented.primitive (word.step index)).program.geometric) :
    NamedEquivalent integral.output.name (subtractName lastPotential firstPotential).name := by
  have potentials := stationary_potentials word same prepared scan source_eq terminal_eq canonical period
    periodOriginal periodFold periodGeometricOriginal first last firstCompared lastCompared firstPositive
    lastPositive firstPotential lastPotential firstOriginal lastOriginal
  have incrementZero : NamedEquivalent (subtractName lastPotential firstPotential).name
      (CoherentNamed.Coherence.exact 0).name := by
    have transported := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      lastPotential firstPotential (CoherentNamed.neg firstPotential) (CoherentNamed.neg firstPotential)
      potentials.symm (NamedEquivalent.refl _)
    exact transported.trans (Arithmetic.Neg.coherentAdd_neg_right firstPotential)
  exact (word.output_zero same integral geometric geometricOriginal).trans incrementZero.symm

/-- Read the original stationary integral against its actual endpoints and signed scan count.

The same original signed word, integral, source observations and canonical
endpoint observations supply the result. Its canonical period remains the
supplied operand, and the independently retained scan determines the signed
integer coefficient; its vanishing follows from the stationary geometry.
-/
def stationary_reading {curve : RationalCurve} {differential : Differential curve}
    {source : BranchAt curve} {targets : List (BranchAt curve)}
    (word : Oriented differential source targets)
    (same : ∀ index, (word.sourceIndex index).time = (word.targetIndex index).time)
    {start stop : Rational} (prepared : Prepared curve start stop)
    (scan : Path.Winding.Comparison prepared.edge 1)
    (source_eq : source.time = start) (terminal_eq : (terminal word).time = stop)
    (canonical : Source 1) (period : Program Source.periodOperations)
    (periodOriginal : period = canonical.periodProgram)
    (periodFold : CoherentNamed × Geometric.GeometricApproximation)
    (periodGeometricOriginal : periodFold.2 = RefinementProgram.geometricSum canonical.word)
    (first : Source.Endpoint.Observation canonical periodFold scan.traversal.initial.direction)
    (last : Source.Endpoint.Observation canonical periodFold scan.traversal.terminal.direction)
    (firstCompared : NamedEquivalent first.fold.1.name (geometricNamed first.fold.2).name)
    (lastCompared : NamedEquivalent last.fold.1.name (geometricNamed last.fold.2).name)
    (firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.time))
    (lastPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))
    (firstPotential lastPotential : CoherentNamed)
    (firstOriginal : firstPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.time))))
          (PositiveReal.exact _ firstPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) first.fold.1))
    (lastOriginal : lastPotential = CoherentNamed.add
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
        (Positive.Coherent.positiveLog
          (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (terminal word).time))))
          (PositiveReal.exact _ lastPositive)))
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) last.fold.1))
    (integral : PrimitivePath.Integral word.primitive)
    (geometric : Fin targets.length → Geometric.GeometricApproximation)
    (geometricOriginal : ∀ index, geometric index = (Cell.Oriented.primitive (word.step index)).program.geometric)
    (periodOutputOriginal : periodFold.1 = RefinementProgram.outputSum canonical.word)
    (complexPeriod : CoherentNamed)
    (periodNameOriginal : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) periodFold.1) :
    Source.Endpoint.Reading integral.output firstPotential lastPotential complexPeriod scan.traversal.crossings := by
  have canonicalPeriod : complexPeriod = CoherentNamed.mul
      (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
      (RefinementProgram.outputSum canonical.word) :=
    periodNameOriginal.trans (congrArg
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)) periodOutputOriginal)
  cases canonicalPeriod
  have count := stationary_crossings word same prepared scan source_eq terminal_eq
  have increment := stationary_increment word same prepared scan source_eq terminal_eq canonical period
    periodOriginal periodFold periodGeometricOriginal first last firstCompared lastCompared firstPositive
    lastPositive firstPotential lastPotential firstOriginal lastOriginal integral geometric geometricOriginal
  rewrite [count]
  change NamedEquivalent integral.output.name (CoherentNamed.add (subtractName lastPotential firstPotential)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact 0)
      (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
        (RefinementProgram.outputSum canonical.word)))).name
  let complexPeriod := CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit)
    (RefinementProgram.outputSum canonical.word)
  have normalized := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (subtractName lastPotential firstPotential) (subtractName lastPotential firstPotential)
    (CoherentNamed.mul (CoherentNamed.Coherence.exact 0) complexPeriod) (CoherentNamed.Coherence.exact 0)
    (NamedEquivalent.refl _) (Arithmetic.Mul.coherentMul_zero_left complexPeriod)
  exact increment.trans ((Arithmetic.Add.coherentAdd_zero_right _).symm.trans normalized.symm)

end Purelib.RationalFunctions.Curve.RationalCurve.Logarithm.Word.Oriented

end
