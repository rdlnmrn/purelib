module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame
public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word.Enclosure
import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.List.OfFn.Basic

/-! # Canonical angular source preparation on the original graph-strip boundary -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Rational.Plane.Turn (Lifted)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.Topology.Chain.PathBoundary (pathEndpoints_ofFn)

open Frame (occurrence)

/-- The complete finite positions read the exact original alternating boundary sequence. -/
public theorem occurrence_word : List.ofFn occurrence = word := by decide +kernel

variable {parameter : Rational} {curves : Sum Index Index → RationalCurve}
variable (roots : ∀ item, Prepared (curves item) 0 1)
variable (scans : ∀ item, Comparison (roots item).edge parameter)

/-- Consecutive positions of the saved word join at their original side or corner. -/
private theorem adjacent
    (sideCorner : ∀ side, (scans (.inl side)).traversal.terminal.direction =
      (scans (.inr side)).traversal.initial.direction)
    (cornerSide : ∀ side, (scans (.inr side)).traversal.terminal.direction =
      (scans (.inl (next side))).traversal.initial.direction)
    (first last : Fin 8) (consecutive : first.val + 1 = last.val) :
    (scans (occurrence first)).traversal.terminal.direction =
      (scans (occurrence last)).traversal.initial.direction := by
  have options : ∀ i j : Fin 8, i.val + 1 = j.val →
      i = 0 ∧ j = 1 ∨ i = 1 ∧ j = 2 ∨ i = 2 ∧ j = 3 ∨ i = 3 ∧ j = 4 ∨
        i = 4 ∧ j = 5 ∨ i = 5 ∧ j = 6 ∨ i = 6 ∧ j = 7 := by decide +kernel
  rcases options first last consecutive with
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact sideCorner 0
  · have joined := cornerSide 0
    rw [next_zero] at joined
    exact joined
  · exact sideCorner 1
  · have joined := cornerSide 1
    rw [next_one] at joined
    exact joined
  · exact sideCorner 2
  · have joined := cornerSide 2
    rw [next_two] at joined
    exact joined
  · exact sideCorner 3

/-- The same original independent strip scans construct their canonical angular source bank.

The existing source factory builds the admitted programs and their
endpoint, chord and radial-cell observations from those original
preparations and covers. The supplied canonical quarter observations
and original whole period are adopted by that same factory.
-/
@[noinline] public def angularSources (positive : 0 < parameter)
    (defined : ∀ item time, (scans item).interval.Contains time → (curves item).denominatorAt time ≠ 0)
    (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word) :
    WordInputs.Preparation (fun index => roots (occurrence index))
      (fun index => scans (occurrence index)) canonical periodView := by
  by_cases unit : parameter = 1
  · subst parameter
    exact WordInputs.ofUnitScansEnclosed (fun index => roots (occurrence index))
      (fun index => scans (occurrence index)) (fun index => defined (occurrence index)) canonical heads headsOriginal
      periodView periodOriginal periodGeometric
  · exact WordInputs.ofScans (fun index => roots (occurrence index)) (fun index => scans (occurrence index)) positive
      (fun index => defined (occurrence index)) (fun _ => by decide +kernel) canonical heads headsOriginal
      periodView periodOriginal periodGeometric

/-- The existing angular source calibration reads one period from the original joined full lift.

The original preparation supplies the same per-occurrence programs and
whole observation used by the canonical period theorem. Only occurrence
indices are presented in the equivalent bounded finite order.
-/
@[noinline] public def angularPeriod (canonical : Source parameter)
    (periodView : CoherentNamed × GeometricApproximation)
    (saved : WordInputs.Preparation (fun index => roots (occurrence index))
      (fun index => scans (occurrence index)) canonical periodView)
    (sideCorner : ∀ side, (scans (.inl side)).traversal.terminal.direction =
      (scans (.inr side)).traversal.initial.direction)
    (cornerSide : ∀ side, (scans (.inr side)).traversal.terminal.direction =
      (scans (.inl (next side))).traversal.initial.direction)
    (full : Lifted.sum saved.input.positive (fun item => (scans item).traversal.turn) word =
      Lifted.fullTurn saved.input.positive) : NamedEquivalent saved.whole.value.name periodView.1.name := by
  let first (index : Fin 8) := (scans (occurrence index)).traversal.initial.direction
  let last (index : Fin 8) := (scans (occurrence index)).traversal.terminal.direction
  have closing : last 7 = first 0 := by
    have joined := cornerSide 3
    rw [next_three] at joined
    exact joined
  have meetings := adjacent roots scans sideCorner cornerSide
  have path := pathEndpoints_ofFn first last (fun index : Fin 8 => index)
    (fun index : Fin 7 => meetings index.castSucc index.succ rfl)
  have ordered : Lifted.sum saved.input.positive (fun index => (scans (occurrence index)).traversal.turn)
      (List.ofFn fun index : Fin 8 => index) = Lifted.fullTurn saved.input.positive := by
    have listed : (List.ofFn fun index : Fin 8 => index).map occurrence = word :=
      Purelib.Data.List.OfFn.Basic.map_ofFn.trans occurrence_word
    exact ((Lifted.sum_map saved.input.positive (fun item => (scans item).traversal.turn) occurrence
      (List.ofFn fun index : Fin 8 => index)).symm.trans
        ((congrArg (Lifted.sum saved.input.positive (fun item => (scans item).traversal.turn)) listed).trans full))
  exact saved.input.period (0 : Fin 8) (7 : Fin 8) rfl rfl meetings closing (path.castFinish closing) ordered

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank

open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Geometry.Plane.Metric.Field (DeterminantFactor)
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Multivariate (RationalFunction)

variable {strip : GraphStrip} {metric : Field} {parameter : Rational} {density : RationalFunction 2}
variable {geometry : Boundary.Bank strip}
variable {sides : ∀ side : Index, Prepared (geometry.get side).differential.tangentCurve 0 1}
variable {corners : ∀ side : Index, Prepared (cornerCurve geometry side) 0 1}

/-- Prepare the actual framed sources and calibrate their original angular whole to one period.

The same physical maps supply the curve-domain proofs, cyclic endpoint
joins and crossing comparison. The actual source bank and the calibration
are returned together, using the original independent scans and the
original canonical quarter and period observations.
-/
@[noinline] public def angularOfDomains (saved : Bank metric density geometry sides corners)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (densityDefined : ∀ point, strip.Contains point → density.Defined (environment point))
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter) (positive : 0 < parameter)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared)
    (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word) :
    (actual : WordInputs.Preparation (fun index => (saved.get (occurrence index)).direction)
      (fun index => scans (occurrence index)) canonical periodView) ×
      NamedEquivalent actual.whole.value.name periodView.1.name := by
  have defined (item : Sum Index Index) (time : Rational) (inside : (scans item).interval.Contains time) :
      (saved.get item).action.horizontal.curve.denominatorAt time ≠ 0 := by
    have ends := comparison_unit (saved.get item).direction (scans item)
    exact saved.defined_of_domains metricAdmitted densityDefined regular proper expressions item time
      (ends.1 ▸ inside.1) (ends.2 ▸ inside.2)
  let actual := angularSources (fun item => (saved.get item).direction) scans positive defined canonical heads
    headsOriginal periodView periodOriginal periodGeometric
  have complete := saved.triangularReadings metricAdmitted densityDefined regular proper expressions
    sideScans cornerScans scans positive lowerA lowerD mixedSquared positiveA positiveD mixedNonnegative bounds
  exact ⟨actual, angularPeriod (fun item => (saved.get item).direction) scans canonical periodView actual
    complete.1 complete.2.1 complete.2.2⟩

/-- Prepare and calibrate the original exact metric coframe using its checked domains. -/
@[noinline] public def angular (saved : Bank metric density geometry sides corners)
    (factor : DeterminantFactor.On metric parameter density strip.Contains)
    (_metricExpressions : Field.Expressions metric)
    (metricAdmitted : ∀ point, strip.Contains point → metric.Admitted point)
    (regular : strip.Regular) (proper : strip.horizontal.lower < strip.horizontal.upper)
    (expressions : RationalMap.Expressions strip.forward)
    (sideScans : ∀ side, Comparison (sides side).edge parameter)
    (cornerScans : ∀ side, Comparison (corners side).edge parameter)
    (scans : ∀ item, Comparison (saved.get item).direction.edge parameter) (positive : 0 < parameter)
    (lowerA lowerD mixedSquared : Rational) (positiveA : 0 < lowerA) (positiveD : 0 < lowerD)
    (mixedNonnegative : 0 ≤ mixedSquared)
    (bounds : ∀ point, strip.Contains point →
      lowerA ≤ (metric.formAt point).matrix.a ∧ lowerD ≤ density.eval (environment point) ∧
        (metric.formAt point).matrix.b ^ 2 ≤ mixedSquared)
    (canonical : Source parameter) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (periodView : CoherentNamed × GeometricApproximation)
    (periodOriginal : periodView.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : periodView.2 = RefinementProgram.geometricSum canonical.word) :
    (actual : WordInputs.Preparation (fun index => (saved.get (occurrence index)).direction)
      (fun index => scans (occurrence index)) canonical periodView) ×
      NamedEquivalent actual.whole.value.name periodView.1.name :=
  saved.angularOfDomains metricAdmitted
    (fun point inside => factor.density_defined point (metricAdmitted point inside) inside)
    regular proper expressions sideScans cornerScans scans positive lowerA lowerD mixedSquared positiveA positiveD
    mixedNonnegative bounds canonical heads headsOriginal periodView periodOriginal periodGeometric

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Boundary.Frame.Bank
