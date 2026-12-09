module

public import Purelib.RationalFunctions.Curve.Turning.Frame
public import Purelib.Integration.Program.Gaussian.Admission

/-!
# Retained source observations across stationary metric frames

Actual original matrix-image positions and first jets derive the two
turning coefficients under a genuine vertex Gram isometry. The existing
finite-sample admission operation adopts both complete observations and
retains their programme, geometric and comparison caches.
-/

public section

namespace Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Plane.Point.Vector (transform)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared (MatrixImage)
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {start stop parameter : Rational}

variable {sourceCurve targetCurve : RationalCurve}
  {sourceForm targetForm : Gram Rational}
  {sourceChange : Pair.ParameterMap Rational sourceForm.determinant parameter}
  {targetChange : Pair.ParameterMap Rational targetForm.determinant parameter}
  {sourceAxis targetAxis : Point Rational}

/-- Compare two complete original stationary-image observations through their genuine vertex Gram isometry.

Both programmes keep their original admissions, observations, output heads
and completed comparison factors. The actual image jets derive coefficient
agreement; the existing finite-sample adopter constructs only its middle
comparison and retains the original chronological controller composition.
-/
def isometry_output_equivalent_ofObservations
    (first : Prepared sourceCurve start stop) (last : Prepared targetCurve start stop)
    (source : Gram.Frame sourceForm sourceChange sourceAxis)
    (target : Gram.Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Gram.Isometry sourceForm targetForm map) (positive : 0 < parameter)
    (sourcePositive : 0 < sourceChange.factor) (targetPositive : 0 < targetChange.factor)
    {sourceMatrix targetMatrix : Matrix2 (RationalFunction 2)}
    (sourceImage : MatrixImage first sourceMatrix) (targetImage : MatrixImage last targetMatrix)
    (sourceResult : Prepared sourceImage.horizontal.curve start stop)
    (targetResult : Prepared targetImage.horizontal.curve start stop)
    (sourcePartials targetPartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction sourceMatrix sourceImage.coordinates.val) sourcePartials)
    (targetEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction targetMatrix targetImage.coordinates.val) targetPartials)
    (geometry : ∀ time, 0 ≤ time → time ≤ 1 →
      let original := start + (stop - start) * time
      sourceCurve.denominatorAt original ≠ 0 ∧ targetCurve.denominatorAt original ≠ 0 ∧
      Matrix2.RationalFunctions.Defined sourceMatrix (Point.environment (⟨original, 0⟩ : Point Rational)) ∧
      Matrix2.RationalFunctions.Defined targetMatrix (Point.environment (⟨original, 0⟩ : Point Rational)) ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational)) sourceMatrix =
        source.map.matrix ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational)) targetMatrix =
        target.map.matrix ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational))
        (Matrix2.map (RationalFunction.derivative 0) sourceMatrix) = ⟨0, 0, 0, 0⟩ ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational))
        (Matrix2.map (RationalFunction.derivative 0) targetMatrix) = ⟨0, 0, 0, 0⟩ ∧
      last.chartPoint original = transform map.matrix (first.chartPoint original) ∧
      last.chartTangent original = transform map.matrix (first.chartTangent original) ∧
      first.chartPoint original ≠ ⟨0, 0⟩)
    (sourceProgram targetProgram : RefinementProgram)
    (sourceAdmitted : sourceProgram.Admits (sourceResult.turningCoefficient parameter))
    (targetAdmitted : targetProgram.Admits (targetResult.turningCoefficient parameter))
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    NamedEquivalent sourceObservation.output.name targetObservation.output.name := by
  exact sourceAdmitted.observations_equivalent
    (targetAdmitted.congr (isometry_turningCoefficient first last source target map isometry positive
          sourcePositive targetPositive
      sourceImage targetImage sourceResult targetResult sourcePartials targetPartials sourceEquations targetEquations
      geometry)) sourceObservation targetObservation

/-- The stationary-image adopter retains both complete observations and their original comparison pointers. -/
theorem isometry_output_equivalent_ofObservations_original
    (first : Prepared sourceCurve start stop) (last : Prepared targetCurve start stop)
    (source : Gram.Frame sourceForm sourceChange sourceAxis)
    (target : Gram.Frame targetForm targetChange targetAxis) (map : Matrix2.Invertible Rational)
    (isometry : Gram.Isometry sourceForm targetForm map) (positive : 0 < parameter)
    (sourcePositive : 0 < sourceChange.factor) (targetPositive : 0 < targetChange.factor)
    {sourceMatrix targetMatrix : Matrix2 (RationalFunction 2)}
    (sourceImage : MatrixImage first sourceMatrix) (targetImage : MatrixImage last targetMatrix)
    (sourceResult : Prepared sourceImage.horizontal.curve start stop)
    (targetResult : Prepared targetImage.horizontal.curve start stop)
    (sourcePartials targetPartials : RationalMap.FirstDerivatives)
    (sourceEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction sourceMatrix sourceImage.coordinates.val) sourcePartials)
    (targetEquations : RationalMap.FirstDerivatives.Equations
      (RationalMap.matrixAction targetMatrix targetImage.coordinates.val) targetPartials)
    (geometry : ∀ time, 0 ≤ time → time ≤ 1 →
      let original := start + (stop - start) * time
      sourceCurve.denominatorAt original ≠ 0 ∧ targetCurve.denominatorAt original ≠ 0 ∧
      Matrix2.RationalFunctions.Defined sourceMatrix (Point.environment (⟨original, 0⟩ : Point Rational)) ∧
      Matrix2.RationalFunctions.Defined targetMatrix (Point.environment (⟨original, 0⟩ : Point Rational)) ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational)) sourceMatrix =
        source.map.matrix ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational)) targetMatrix =
        target.map.matrix ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational))
        (Matrix2.map (RationalFunction.derivative 0) sourceMatrix) = ⟨0, 0, 0, 0⟩ ∧
      Matrix2.RationalFunctions.eval (Point.environment (⟨original, 0⟩ : Point Rational))
        (Matrix2.map (RationalFunction.derivative 0) targetMatrix) = ⟨0, 0, 0, 0⟩ ∧
      last.chartPoint original = transform map.matrix (first.chartPoint original) ∧
      last.chartTangent original = transform map.matrix (first.chartTangent original) ∧
      first.chartPoint original ≠ ⟨0, 0⟩)
    (sourceProgram targetProgram : RefinementProgram)
    (sourceAdmitted : sourceProgram.Admits (sourceResult.turningCoefficient parameter))
    (targetAdmitted : targetProgram.Admits (targetResult.turningCoefficient parameter))
    (sourceObservation : sourceProgram.Observation) (targetObservation : targetProgram.Observation) :
    isometry_output_equivalent_ofObservations first last source target map isometry positive
      sourcePositive targetPositive
      sourceImage targetImage sourceResult targetResult sourcePartials targetPartials sourceEquations targetEquations
      geometry sourceProgram targetProgram sourceAdmitted targetAdmitted sourceObservation targetObservation =
      sourceAdmitted.observations_equivalent
        (targetAdmitted.congr (isometry_turningCoefficient first last source target map isometry positive
          sourcePositive targetPositive
      sourceImage targetImage sourceResult targetResult sourcePartials targetPartials sourceEquations targetEquations
      geometry))
        sourceObservation targetObservation := by rfl

end Purelib.RationalFunctions.Curve.RationalCurve.Turning.Prepared.MatrixImage

end
