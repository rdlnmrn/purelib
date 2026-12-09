module

import Purelib.RationalFunctions.Curve.Logarithm.Source.Word
import Purelib.RationalFunctions.Curve.Basic
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Polynomial.Dense.Rational.CauchyIndex.Events.Prepare

/-!
# Empty original logarithm word with an independent scan

The original constant unit curve, anchored source, empty word, Integral and
zero-width scanner are constructed separately and retained for readback.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.WordCorrespondence

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Integration.Path.Primitive
open Purelib.Polynomial.Dense.Rational.CauchyIndex.Events
open Purelib.RationalFunctions.Curve
open Purelib.RationalFunctions.Curve.RationalCurve
open Purelib.RationalFunctions.Curve.RationalCurve.Logarithm

/-- The retained physical curve is the constant unit quotient. -/
private def curve : RationalCurve := ⟨⟨[1]⟩, ⟨[1]⟩⟩

/-- Its original point at the source parameter is exactly one. -/
private theorem curve_point : curve.point 0 = 1 := by decide

/-- The source keeps the actual unit chart at the original physical point. -/
private def source : BranchAt curve :=
  BranchAt.ofChart 0 (Chart.Anchor.Unit.exactOneAnchor.castExact curve_point.symm)

/-- The actual source point is nonzero. -/
private theorem nonzero : curve.point source.time ≠ 0 := by
  change curve.point 0 ≠ 0
  rw [curve_point]
  decide

/-- Retain the curve's original differential cache. -/
private def differential := Differential.ofCurve curve

/-- The original source word has no programme occurrences. -/
private def word : Word differential source [] := .nil source nonzero

/-- Retain the actual Integral over that exact original word. -/
private def integral : PrimitivePath.Integral word.primitive := word.primitive.prepareIntegral

/-- Retain the independent original preparation with coincident parameter endpoints. -/
private def prepared := Turning.Prepared.ofDifferential differential 0 0

/-- Run the finite scanner on the preparation's actual zero-width interval. -/
private def attempt := Prepare.cauchyEventResolution? prepared.edge.realPart prepared.edge.imagPart
  ⟨0, 0, by decide⟩

/-- The original finite scanner succeeds on this concrete zero-width interval. -/
private theorem success : attempt.isSome = true := by decide

/-- Adopt the independent scanner's actual retained result. -/
private def scan : Path.Winding.Comparison prepared.edge 1 :=
  Path.Winding.Comparison.ofResolution (by decide) prepared.edge_start.symm prepared.edge_stop.symm
    (.cell (attempt.get success))

/-- The source word and its Integral retain their actual empty programme and head lists. -/
theorem original_inventories : word.primitive.programs = [] ∧ integral.heads = [] := ⟨rfl, rfl⟩

/-- The independent original scan has zero crossings because its parameter interval has zero width. -/
theorem original_crossings : scan.traversal.crossings = 0 :=
  Word.nil_crossings (differential := differential) source nonzero prepared scan rfl rfl

/-- Retain the initial lift of the independently scanned source direction. -/
private def initial : Lifted (1 : Rational) :=
  Lifted.positiveTurn (by decide) scan.traversal.initial.direction

/-- The original word transports that same lift along the retained scan. -/
private def branch : Path.Branch scan.traversal initial :=
  word.branch prepared scan rfl rfl rfl initial rfl

/-- The actual branch winding uses the same initial lift and the same scanner crossings. -/
theorem branch_winding : branch.final.winding = initial.winding + scan.traversal.crossings :=
  branch.winding_eq

/-- The source-reading factory consumes the same Integral and scan at any retained potential and period. -/
private def reading (potential period : CoherentNamed) :
    SourceReading integral potential potential period scan.traversal.crossings :=
  SourceReading.ofEmptyWord source nonzero integral potential period prepared scan rfl rfl rfl

/-- Its comparison is the actual constructed empty-word controller. -/
theorem reading_original (potential period : CoherentNamed) :
    (reading potential period).comparison =
      SourceReading.emptyWordComparison source nonzero integral potential period prepared scan rfl rfl :=
  SourceReading.ofEmptyWord_comparison source nonzero integral potential period prepared scan rfl rfl rfl

/-- A genuine supplied prefix continues through its own empty word and the same independent scan.

The prefix remains an input: this check does not manufacture its unit
calibration or identify its initial lifted winding with an unrelated count.
-/
theorem continued_winding
    {Step : BranchAt curve → BranchAt curve → Type} {Included : BranchAt curve → Prop}
    (pathSource : ∀ {first last}, Step first last → PrimitivePath (BranchAt.output first) (BranchAt.output last))
    (observed : ∀ {first last} (step : Step first last), PrimitivePath.Integral (pathSource step))
    {first : BranchAt curve} {vertices : List (BranchAt curve)}
    (initialPath : Data.List.Path Step Included first vertices)
    (step : Step initialPath.terminal initialPath.terminal) (included : Included initialPath.terminal)
    (excluded : curve.point initialPath.terminal.time ≠ 0)
    (same : pathSource step = Word.primitive (.nil initialPath.terminal excluded : Word differential _ []))
    (potential period : CoherentNamed) {start stop : Rational} (preparation : Turning.Prepared curve start stop)
    (comparison : Path.Winding.Comparison preparation.edge (1 : Rational))
    (first_eq : initialPath.terminal.time = start) (last_eq : initialPath.terminal.time = stop)
    (differential_eq : preparation.differential = differential)
    (lift : Lifted (1 : Rational)) (lift_eq : lift.direction = comparison.traversal.initial.direction)
    (finished : SourceReading.Finished BranchAt.output pathSource observed initialPath potential period lift.winding) :
    let actual := SourceReading.Finished.appendEmptyWord pathSource observed initialPath step included excluded same
      potential period preparation comparison first_eq last_eq differential_eq lift lift_eq finished
    actual.2.final.winding = lift.winding + comparison.traversal.crossings := by
  exact (SourceReading.Finished.appendEmptyWord pathSource observed initialPath step included excluded same
    potential period preparation comparison first_eq last_eq differential_eq lift lift_eq finished).2.winding_eq

end TestPurelib.Approximation.Gaussian.Logarithm.WordCorrespondence
