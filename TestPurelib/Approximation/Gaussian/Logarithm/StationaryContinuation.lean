module
import Purelib.Approximation.Matrix.Operational.Named

import Purelib.RationalFunctions.Curve.Logarithm.Source.Word
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare
import Purelib.Data.Vector.Dependent
import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Stationary

open Purelib.Approximation.Matrix.Operational.Named (geometricNamed)

/-!
# A stationary signed-word continuation

The original line, reanchored chart, source stages and nonempty word retain
an actual stationary rational parameter map and its primitive program.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.StationaryContinuation

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
open Purelib.Integration.Path.Primitive (PrimitivePath)
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.Canonical
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

/-- The actual physical line. -/
private def curve := Line.imaginaryLine 0
/-- The line’s retained derivative cache. -/
private def differential := Differential.ofCurve curve
/-- The line reads its real coordinate. -/
private theorem point (time : Rational) : curve.point time = coordinate time := Line.imaginaryLine_point 0 time
/-- The original unit anchor. -/
private def seed := Chart.Anchor.Unit.exactOneAnchor.castExact (show (1 : Data.Gaussian.Basic.Canonical) =
    curve.point 1 by rw [point]; rfl)
/-- The original point is nonzero. -/
private theorem nonzero : curve.point 1 ≠ 0 := by rw [point]; decide
/-- The reanchor denominator is nonzero. -/
private theorem denominator : (curve.point 1)⁻¹ * curve.point 1 + 1 ≠ 0 := by rw [point]; decide
/-- The reduced endpoint lies in the source disk. -/
private theorem bound : Data.Gaussian.Norm.Basic.normSq
    (((curve.point 1)⁻¹ * curve.point 1 - 1) / ((curve.point 1)⁻¹ * curve.point 1 + 1)) ≤ 1 / 9 := by
  rw [point]
  decide
/-- The original reanchored chart. -/
private def terminal := seed.reanchorExact nonzero (curve.point 1) denominator bound
/-- The original source branch. -/
private def source : BranchAt curve := BranchAt.ofChart 1 seed
/-- The original target branch. -/
private def target : BranchAt curve := BranchAt.ofChart 1 terminal
/-- The retained reduced endpoint is zero. -/
private theorem reduced : Reconstruction.exactReducedValue (curve.point 1) terminal.chart = coordinate 0 := by
  change ((curve.point 1)⁻¹ * curve.point 1 - 1) / ((curve.point 1)⁻¹ * curve.point 1 + 1) = _
  rw [point]
  decide
/-- The original zero reduced coordinate. -/
private def sourceCoordinate :=
  Spatial.Coordinate.build 0 (Reconstruction.exactReducedValue (curve.point 1) terminal.chart)
/-- The retained original source stages. -/
private def stages depth := Local.Primitive.Stage.build sourceCoordinate depth
/-- The original inverse Cayley parameter map. -/
private def map := Line.Logarithm.parameterMap 1 0
/-- The map denominator stays nonzero. -/
private theorem denominator_ne (time : Rational) : 1 - 0 * time ≠ (0 : Rational) := by
  rw [Rat.Fraction.Field.zero_mul_direct]
  decide
/-- The original map reads the constant physical parameter. -/
private theorem map_eval (time : Rational) : map.eval (Gaussian.Cast.Path.ofCoordinate time) = coordinate 1 := by
  rw [map, Line.Logarithm.eval 1 0 time (denominator_ne time)]
  rw [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.zero_mul_direct]
  decide
/-- The original map has a zero formal derivative. -/
private theorem map_derivative (time : Rational) :
    map.derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
  rw [map, Line.Logarithm.derivative 1 0 time (denominator_ne time)]
  rw [Rat.Fraction.Field.mul_zero_direct, Rat.Fraction.Field.zero_mul_direct]
  decide
/-- The original map covers its coincident endpoints. -/
private theorem parameterization : Parameterization map 1 1 := by
  refine ⟨by decide, ?_, ?_, map_eval 0, map_eval 1, ?_, ?_, ?_⟩
  · intro time _ _
    exact Line.Logarithm.defined 1 0 time (denominator_ne time)
  · intro time _ _
    rw [map_eval]
    rfl
  · intro time _ _
    rw [map_eval]
    exact ⟨by decide, by decide⟩
  · intro time lower upper
    have same : time = 1 := upper.antisymm lower
    exact ⟨0, by decide, by decide, (map_eval 0).trans (congrArg coordinate same.symm)⟩
  · intro time _ _
    rw [map_derivative]
    decide

/-- The original map pulls back the physical differential at the actual reduced endpoint. -/
private theorem pullback : Pullback differential source
    (Reconstruction.exactReducedValue (curve.point 1) terminal.chart) map := by
  rw [reduced]
  exact Line.Logarithm.pullback differential source 0 1 (by decide) (by decide) (by decide)
    (by decide) parameterization

/-- The actual original cell retains its source program and stationary map. -/
private def cell : Cell differential source target :=
  Cell.ofReanchor differential source target nonzero denominator bound rfl stages map parameterization pullback

/-- The nonempty original word contains the retained stationary cell. -/
private def word : Word differential source [target] := .cons cell (.nil target nonzero)

/-- The two actual branch parameters coincide. -/
private theorem same_time : source.time = target.time := by
  change (1 : Rational) = 1
  rfl

/-- The actual complementary-parameter reversal of the stationary original cell. -/
private def reversed : Cell.Reversal cell :=
  Cell.Reversal.ofMap cell (Line.Logarithm.parameterMapReverse 1 0)
    (Line.Logarithm.parameterMapReverse_law 1 0 (by decide) (by decide))

/-- Three original occurrences retain the forward, backward, forward order. -/
private def signedWord : Word.Oriented differential source [target, source, target] :=
  .cons (Cell.Oriented.forward cell)
    (.cons (Cell.Oriented.backward cell reversed)
      (.cons (Cell.Oriented.forward cell) (.nil target nonzero)))

/-- The reversal and repeated original forward occurrence keep their signed order. -/
theorem signed_orientations : signedWord.orientations = [false, true, false] := rfl

/-- A forward, backward, forward word retains coincident physical parameters at each position. -/
private theorem three_stationary {c : RationalCurve} {d : Differential c}
    {first last : BranchAt c} (forward : Cell.Oriented d first last)
    (backward : Cell.Oriented d last first) (included : c.point last.time ≠ 0)
    (same : first.time = last.time) (index : Fin 3) :
    let path : Word.Oriented d first [last, first, last] :=
      .cons forward (.cons backward (.cons forward (.nil last included)))
    (path.sourceIndex index).time = (path.targetIndex index).time := by
  refine Fin.cases same (fun next => Fin.cases same.symm
    (fun last => Fin.cases same (fun impossible => Fin.elim0 impossible) last) next) index

/-- Every actual occurrence has the same physical endpoint parameter. -/
private theorem signed_stationary (index : Fin 3) :
    (signedWord.sourceIndex index).time = (signedWord.targetIndex index).time :=
  three_stationary (Cell.Oriented.forward cell) (Cell.Oriented.backward cell reversed) nonzero same_time index

/-- The completed original integral keeps its ordered outputs. -/
private def signedIntegral := signedWord.primitive.prepareIntegral

/-- The geometric family records the actual program at each original position. -/
private def signedGeometric (index : Fin 3) : Geometric.GeometricApproximation :=
  (Cell.Oriented.primitive (signedWord.step index)).program.geometric

/-- The actual three-occurrence signed integral has a zero comparison. -/
def signed_integral_output_zero :
    Equivalence.NamedEquivalent signedIntegral.output.name (CoherentNamed.Coherence.exact 0).name :=
  signedWord.output_zero signed_stationary signedIntegral signedGeometric (fun _ => rfl)

open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)

/-- The same physical differential is independently prepared on its stationary interval. -/
private def prepared := Turning.Prepared.ofDifferential differential 1 1

/-- The independently resolved original singleton interval. -/
private def interval : Rat.Interval.Bounds := ⟨1, 1, by decide⟩

/-- The original finite scan uses its actual event certificate. -/
private def scan : Path.Winding.Comparison prepared.edge (1 : Rational) :=
  Path.Winding.Comparison.ofResolution (by decide) (by rw [prepared.edge_eq]; rfl)
    (by rw [prepared.edge_eq]; rfl)
    (.cell ((Prepare.cauchyEventResolution? prepared.edge.realPart prepared.edge.imagPart interval).get (by decide)))

/-- The four retained canonical curves, in their original order. -/
private def canonicalCurves := vectorOfFn Line.Radial.diamondSide

/-- Each canonical preparation retains its original curve. -/
private def canonicalPreparations := DependentVector.ofFn (fun entry : Fin 4 =>
  Turning.Prepared.ofCurve (canonicalCurves entry) 0 1)

/-- The genuine unit canonical period source and its original preparation bank. -/
private def canonical := Source.ofPrepared 1 (by decide) canonicalCurves
  (vectorOfFn_apply _) canonicalPreparations

/-- The four completed source heads in the canonical occurrence order. -/
private def quarterHeads := vectorOfFn (fun entry : Fin 4 => (canonical.programs entry).output)

/-- The complete retained period output and geometric observation. -/
private def periodFold := (RefinementProgram.outputSum canonical.word, RefinementProgram.geometricSum canonical.word)

/-- The first independently completed chronological endpoint observation. -/
private def firstObservation := Endpoint.Observation.prepare canonical periodFold quarterHeads
  (fun entry => vectorOfFn_apply _ entry) scan.traversal.initial.direction

/-- The second independently completed chronological endpoint observation. -/
private def lastObservation := Endpoint.Observation.prepare canonical periodFold quarterHeads
  (fun entry => vectorOfFn_apply _ entry) scan.traversal.terminal.direction

/-- The two original period folds compare through the retained four source heads. -/
private def periodCompared := RefinementProgram.outputSum_equivalent_geometricSum_ofObservations
  (fun entry : Fin 4 => canonical.programs entry) quarterHeads
  (fun entry => vectorOfFn_apply _ entry) [0, 1, 2, 3] periodFold.1 periodFold.2 rfl rfl

/-- A saved endpoint observation compares its original output and geometry. -/
private def endpointCompared {phase : Direction (1 : Rational)}
    (actual : Endpoint.Observation canonical periodFold phase) :
    Equivalence.NamedEquivalent actual.fold.1.name (geometricNamed actual.fold.2).name :=
  Endpoint.equivalent actual.initial.quadrant actual.initial.time actual.raw periodFold actual.fold actual.fold_eq
    (Endpoint.folds_equivalent canonical actual.initial.quadrant actual.initial.program quarterHeads actual.head
      (fun entry => vectorOfFn_apply _ entry) actual.head_eq actual.raw actual.raw_output actual.raw_geometric)
    periodCompared

open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Logarithm.Real.Progressive

/-- The first actual squared norm is strictly positive. -/
private theorem firstPositive : 0 < Gaussian.Norm.Basic.normSq (curve.point source.time) := by
  change 0 < Gaussian.Norm.Basic.normSq (curve.point 1)
  rw [point]
  decide

/-- The last actual squared norm is strictly positive. -/
private theorem lastPositive :
    0 < Gaussian.Norm.Basic.normSq (curve.point (Word.Oriented.terminal signedWord).time) := by
  change 0 < Gaussian.Norm.Basic.normSq (curve.point 1)
  rw [point]
  decide

/-- The first actual positive-norm logarithm and original canonical endpoint fold. -/
private def firstPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point source.time))))
      (PositiveReal.exact _ firstPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) firstObservation.fold.1)

/-- The independently completed terminal positive-norm logarithm and endpoint fold. -/
private def lastPotential := CoherentNamed.add
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.half)
    (Positive.Coherent.positiveLog
      (Named.exact (coordinate (Gaussian.Norm.Basic.normSq (curve.point (Word.Oriented.terminal signedWord).time))))
      (PositiveReal.exact _ lastPositive)))
  (CoherentNamed.mul (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) lastObservation.fold.1)

/-- The actual original complex period retains the canonical period output. -/
private def complexPeriod := CoherentNamed.mul
  (CoherentNamed.Coherence.exact Gaussian.Constants.imaginaryUnit) periodFold.1

/-- A supplied original finished prefix continues through the actual three signed occurrences.

The supplied one-step prefix ends at the retained source branch. Its step,
finished controller and the continuation's original callback remain inputs.
-/
theorem supplied_prefix
    {Step : BranchAt curve → BranchAt curve → Type} {Included : BranchAt curve → Prop}
    (pathSource : ∀ {first last}, Step first last → PrimitivePath (BranchAt.output first) (BranchAt.output last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (pathSource step))
    {first : BranchAt curve}
    (initialPath : Data.List.Path Step Included first [source])
    (step : Step initialPath.terminal target) (included : Included target)
    (pathOriginal : HEq (pathSource step) signedWord.primitive)
    (initial : Lifted (1 : Rational)) (initial_eq : initial.direction = scan.traversal.initial.direction)
    (finished : SourceReading.Finished BranchAt.output pathSource observed initialPath firstPotential complexPeriod
      initial.winding) :
    ∃ _ : SourceReading.Finished BranchAt.output pathSource observed
        (initialPath.append (.cons step (.nil target included))) lastPotential complexPeriod
        (initial.winding + scan.traversal.crossings),
      ∃ branch : Path.Branch scan.traversal initial,
        branch.final.winding = initial.winding + scan.traversal.crossings := by
  cases initialPath with
  | cons head tail =>
    cases tail with
    | nil _ prefixIncluded =>
      have pathEq : pathSource step = signedWord.primitive := eq_of_heq pathOriginal
      let initialPath : Data.List.Path Step Included first [source] := .cons head (.nil source prefixIncluded)
      let actual := SourceReading.Finished.appendStationaryWord (differential := differential)
        (targets := [target, source, target]) pathSource observed initialPath signedWord
        signed_stationary prepared scan rfl rfl rfl canonical canonical.periodProgram rfl periodFold rfl
        firstObservation lastObservation (endpointCompared firstObservation) (endpointCompared lastObservation)
        firstPositive lastPositive firstPotential lastPotential rfl rfl signedGeometric (fun _ => rfl) rfl
        complexPeriod rfl step included pathEq initial initial_eq finished
      exact ⟨actual.1, actual.2, actual.2.winding_eq⟩

/-- The three selected signed maps agree with the original scan and its branch. -/
theorem signed_maps_and_branch (initial : Lifted (1 : Rational))
    (initial_eq : initial.direction = scan.traversal.initial.direction) :
    (∀ index time, 0 ≤ time → time ≤ 1 →
      (Cell.Oriented.map (signedWord.step index)).eval (Gaussian.Cast.Path.ofCoordinate time) =
        coordinate scan.interval.lower) ∧
      (Path.Branch.ofComparison scan initial initial_eq).final.winding = initial.winding :=
  signedWord.stationary_branch signed_stationary prepared scan rfl rfl initial initial_eq

end TestPurelib.Approximation.Gaussian.Logarithm.StationaryContinuation
