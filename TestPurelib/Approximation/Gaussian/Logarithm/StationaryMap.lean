module

import Purelib.RationalFunctions.Curve.Logarithm.Parameterization.Stationary
import Purelib.RationalFunctions.Curve.Logarithm.Reversal
import Purelib.RationalFunctions.Curve.Canonical.Line.Logarithm
import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchor.Unit
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive

/-!
# A stationary original logarithm cell

The original line, reanchored chart, source stages and nonempty word retain
an actual stationary rational parameter map and its primitive program.
-/

namespace TestPurelib.Approximation.Gaussian.Logarithm.StationaryMap

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.RationalEmbedding.PolynomialEmbedding (coordinate)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Logarithm
open Purelib.Approximation.Gaussian.Logarithm.Chart.Exact
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Integration.Polynomial.Gaussian.Cell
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

/-- Forward orientation preserves the same original program occurrence. -/
theorem forward_program_count : (Word.Oriented.forward word).primitive.programs.length = 1 := rfl

/-- The original cell retains the supplied map. -/
private theorem cell_map : Cell.map cell = map :=
  Cell.ofReanchor_map differential source target nonzero denominator bound rfl stages map parameterization pullback

/-- The original cell's map has zero formal derivative at every unit parameter. -/
theorem original_derivative (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Cell.map cell).derivativeEval (Gaussian.Cast.Path.ofCoordinate time) = 0 := by
  rw [cell_map]
  exact parameterization.derivativeEval_eq_zero rfl time lower upper

/-- The same program retained by the original logarithm cell. -/
@[irreducible] private def originalProgram : Integration.Program.Gaussian.Basic.RefinementProgram :=
  (Cell.primitive cell).program

/-- The named program is the same retained cell program. -/
private theorem originalProgram_eq : originalProgram = (Cell.primitive cell).program := by
  unfold originalProgram
  rfl

/-- The two retained branch parameters coincide. -/
private theorem same_time : source.time = target.time := by
  change (1 : Rational) = 1
  rfl

/-- The original cell's admission pays every retained model cell against zero. -/
theorem original_payment : originalProgram.AdmitsZero := by
  rewrite [originalProgram_eq]
  exact @Cell.admitsZero curve differential source target cell same_time

/-- The actual forward word's selected occurrence retains its original zero payment. -/
theorem original_word_payment :
    (Cell.Oriented.primitive ((Word.Oriented.forward word).step ⟨0, by decide⟩)).program.AdmitsZero := by
  apply (Word.Oriented.forward word).step_admitsZero
  change source.time = target.time
  exact same_time

/-- The supplied original output and geometric observation compare to coherent zero. -/
def original_output_zero (output : CoherentNamed) (geometric : Geometric.GeometricApproximation)
    (outputOriginal : output = originalProgram.output) (geometricOriginal : geometric = originalProgram.geometric) :
    Equivalence.NamedEquivalent output.name (CoherentNamed.Coherence.exact 0).name :=
  original_payment.output_zero_ofObservations output geometric outputOriginal geometricOriginal

/-- The completed original integral's chronological head uses its retained observation. -/
def original_integral_head_zero
    (actual : Integration.Path.Primitive.PrimitivePath.Integral (Word.primitive word))
    (geometric : Geometric.GeometricApproximation) (geometricOriginal : geometric = originalProgram.geometric) :
    Equivalence.NamedEquivalent (actual.head ⟨0, by decide⟩).name (CoherentNamed.Coherence.exact 0).name := by
  apply original_output_zero (actual.head ⟨0, by decide⟩) geometric
  · rewrite [originalProgram_eq]
    exact actual.head_original ⟨0, by decide⟩
  · exact geometricOriginal

/-- The completed original word integral, retaining its saved output and head bank. -/
private def originalIntegral := (Word.primitive word).prepareIntegral

/-- The saved geometric observation of the same original program. -/
private def savedGeometric : Geometric.GeometricApproximation := originalProgram.geometric

/-- The saved whole output of the actual original nonempty word compares to zero. -/
def original_integral_output_zero :
    Equivalence.NamedEquivalent originalIntegral.output.name (CoherentNamed.Coherence.exact 0).name := by
  let adopted := Word.Oriented.forwardIntegral word target rfl originalIntegral
  have compared := Word.Oriented.singleton_output_zero (Cell.Oriented.forward cell) nonzero same_time
    adopted savedGeometric (by rw [savedGeometric, originalProgram_eq]; rfl)
  dsimp only [adopted] at compared
  exact (Word.Oriented.forwardIntegral_output word target rfl originalIntegral) ▸ compared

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

/-- Both numerator and denominator of this map retain the nonconstant table `1 + t`. -/
private def quotientMatrix : Purelib.LinearAlgebra.Coordinates2.Matrix Rational := ⟨1, 1, 1, 1⟩

/-- The actual original nonconstant-table quotient is parameterized on the unit interval. -/
private theorem quotientParameterization : Parameterization
    (Geometry.Projective.Homography.Parameter.expression quotientMatrix) 1 1 := by
  have result := Parameterization.ofHomography
    (Geometry.Projective.Homography.Parameter.expression quotientMatrix) quotientMatrix rfl
    (by decide) (by decide) (by decide)
  exact result

/-- The nonconstant original numerator table retains its linear coefficient. -/
theorem quotient_numerator :
    (Geometry.Projective.Homography.Parameter.expression quotientMatrix).numerator.coefficients = [1, 1] := rfl

/-- The original nonconstant-table quotient has zero formal derivative on its domain. -/
theorem quotient_derivative (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    (Geometry.Projective.Homography.Parameter.expression quotientMatrix).derivativeEval
      (Gaussian.Cast.Path.ofCoordinate time) = 0 :=
  quotientParameterization.derivativeEval_eq_zero rfl time lower upper

end TestPurelib.Approximation.Gaussian.Logarithm.StationaryMap
