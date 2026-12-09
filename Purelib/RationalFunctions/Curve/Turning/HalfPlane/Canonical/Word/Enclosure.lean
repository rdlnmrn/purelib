module

public import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Canonical.Word
import Purelib.RationalFunctions.Curve.Turning.HalfPlane.Sources.Cover.Enclosure
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Integration.Program.Gaussian.Combination
import Purelib.Tactic.Ring

/-! # Original unit angular words with local cover enclosures -/

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs

open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Rational.Plane.Turn.Path.Winding (Comparison)
open Purelib.Integration.Program
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)

/-- Complete the original unit angular word from its unchanged scans using actual local enclosures.

Each original strict cover supplies the whole turning quotient bounds and
its same restricted source programmes. The endpoint chords use the original
source pivot and the affine endpoint equations. The canonical reference
retains exactly its supplied quarter heads and period observations.
-/
@[noinline] public def ofUnitScansEnclosed {count : Nat} {curves : Fin count → RationalCurve}
    (roots : ∀ index, Prepared (curves index) 0 1) (scans : ∀ index, Comparison (roots index).edge 1)
    (defined : ∀ index time, (scans index).interval.Contains time → (curves index).denominatorAt time ≠ 0)
    (canonical : Source 1) (heads : VectorData CoherentNamed 4)
    (headsOriginal : ∀ index, heads index = (canonical.programs index).output)
    (period : CoherentNamed × GeometricApproximation)
    (periodOriginal : period.1 = RefinementProgram.outputSum canonical.word)
    (periodGeometric : period.2 = RefinementProgram.geometricSum canonical.word) :
    Preparation roots scans canonical period := by
  let partials := vectorOfFn (fun index => (roots index).edge.derivatives)
  have partialsOriginal := vectorOfFn_apply (fun index => (roots index).edge.derivatives)
  let raw := vectorOfFn fun index => (roots index).turningExpression (partials index) 1
  have rawOriginal := vectorOfFn_apply (fun index => (roots index).turningExpression (partials index) 1)
  let first := fun index => (scans index).start_eq.trans (roots index).edge_start
  let last := fun index => (scans index).stop_eq.trans (roots index).edge_stop
  let enclosed := DependentVector.ofFn fun index =>
    CoverSources.ofEnclosure (roots index) (scans index).traversal.cover (first index) (last index) (raw index)
      ((rawOriginal index).trans (congrArg (fun actual => (roots index).turningExpression actual 1)
        (partialsOriginal index)))
  let banks : Covers roots scans raw (fun index => (enclosed.get index).lower)
      (fun index => (enclosed.get index).upper) (fun index => (enclosed.get index).numerator) :=
    DependentVector.ofFn (fun index => (enclosed.get index).sources)
  let programs := fun index => (banks.get index).whole.program
  have admitted (index : Fin count) : (programs index).Admits ((roots index).turningCoefficient 1) := by
    apply (banks.get index).whole_admitted (partials index) (partialsOriginal index) (rawOriginal index) _ (by decide)
    intro time lower upper
    have same : (0 : Rational) + (1 - 0) * time = time := by ring1
    rewrite [same]
    exact defined index time ⟨(first index).trans_le lower, upper.trans_eq (last index).symm⟩
  let observations := DependentVector.ofFn fun index : Fin count =>
    let program := programs index
    let head := (banks.get index).output
    let geometric := program.geometric
    let original := (banks.get index).output_original
    let compared := Comparison.output_equivalent_geometric_ofObservations program head geometric original rfl
    RefinementProgram.Observation.ofCaches program head geometric original rfl compared rfl
  let whole := Sum.observedFold (fun index => (observations.get index).output)
    (fun index => (observations.get index).geometric) (fun index => (observations.get index).comparison)
    (List.ofFn fun index : Fin count => index)
  let input := ofCoversSelectingEnclosed (roots := roots) (scans := scans) (positive := by decide)
    (defined := defined) (proper := fun _ => by decide) (canonical := canonical) (heads := heads)
    (headsOriginal := headsOriginal) (period := period) (periodOriginal := periodOriginal)
    (periodGeometric := periodGeometric) (fun _ _ => true) banks partials partialsOriginal rawOriginal
    programs admitted (fun index => observations.get index) whole
  exact ⟨programs, (fun index => observations.get index), whole, input⟩

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.CoverSources.Chords.WordInputs
