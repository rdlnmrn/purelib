module
public import Purelib.LinearAlgebra.Coordinates2.Integral
public import Purelib.Geometry.Projective.Line.Matrix
import Purelib.Geometry.Projective.Line.Gaussian

public import Purelib.Approximation.Gaussian.FractionalAction.Integral.Homogeneous
import Purelib.Approximation.Gaussian.Provenance.Rational.Division
public import Purelib.Approximation.Gaussian.Division.Prepared.Rational
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient
import Purelib.Approximation.Gaussian.Provenance.Rational.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Exact rational readings of original integral fractional actions

Both actual matrix rows retain their original input and exact coefficient
readings. A successful denominator check prepares that same row, computes
the actual numerical action and propagates its exact rational reading.
-/

public section

namespace Purelib.Approximation.Gaussian.FractionalAction.Integral.Rational

open Purelib.Approximation.Gaussian.Provenance.Rational.Basic (RationalSidecar)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Division
open Purelib.Data.Gaussian
open Purelib.LinearAlgebra.Matrix.Basic (IntegralMatrix)
open Purelib.Approximation.Gaussian.FractionalAction.Integral.Basic
  (fractionalRow fractionalDenominator fractionalNumerator fractionalLinear)

variable {tau : CoherentNamed}

/-- Read an original matrix row using the actual retained rational input and integer coefficients. -/
@[noinline, nospecialize] def row (input : RationalSidecar tau) (matrix : IntegralMatrix) (index : Fin 2) :
    RationalSidecar (fractionalRow matrix tau index) :=
  let constant := RationalSidecar.exact (Cast.integralGaussian (matrix index 0))
  let coefficient := RationalSidecar.exact (Cast.integralGaussian (matrix index 1))
  let affine := constant.add (coefficient.mul input)
  ⟨affine.value, NamedEquivalent.trans (Homogeneous.fractionalRow_affine matrix tau index) affine.equivalent⟩

/-- The row's exact reading is computed from the same retained input and original signed coefficients. -/
theorem row_value (input : RationalSidecar tau) (matrix : IntegralMatrix) (index : Fin 2) :
    (row input matrix index).value = Cast.integralGaussian (matrix index 0) +
      Cast.integralGaussian (matrix index 1) * input.value :=
  (Eq.refl _).trans (Eq.refl _)

/-- Input-retention and row-channel laws for `Rows`. -/
structure RowsLaws (input : RationalSidecar tau) (matrix : IntegralMatrix)
    (source : RationalSidecar tau) (request : IntegralMatrix)
    (denominator numerator : CoherentNamed) : Prop where
  /-- The retained source is the original input. -/
  source_eq : source = input
  /-- The retained request is the original matrix. -/
  request_eq : request = matrix
  /-- The cache is the original matrix's first row. -/
  denominator_eq : denominator = fractionalDenominator matrix tau
  /-- The cache is the original matrix's second row. -/
  numerator_eq : numerator = fractionalNumerator matrix tau

/-- Both original matrix rows and exact readings, retaining the complete original input and request. -/
structure Rows (input : RationalSidecar tau) (matrix : IntegralMatrix) where
  /-- The exact original input sidecar. -/
  source : RationalSidecar tau
  /-- The entire original requested matrix. -/
  request : IntegralMatrix
  /-- The actual original denominator channel. -/
  denominator : CoherentNamed
  /-- The exact reading at this same actual denominator. -/
  denominatorReading : RationalSidecar denominator
  /-- The actual original numerator channel. -/
  numerator : CoherentNamed
  /-- The exact reading at this same actual numerator. -/
  numeratorReading : RationalSidecar numerator
  /-- Input-retention and row-channel laws. -/
  laws : RowsLaws input matrix source request denominator numerator

constructive_injectivity Rows

/-- The retained source is the original input. -/
theorem Rows.source_eq {input : RationalSidecar tau} {matrix : IntegralMatrix} (rows : Rows input matrix) :
    rows.source = input :=
  rows.laws.source_eq

/-- The retained request is the original matrix. -/
theorem Rows.request_eq {input : RationalSidecar tau} {matrix : IntegralMatrix} (rows : Rows input matrix) :
    rows.request = matrix :=
  rows.laws.request_eq

/-- The cache is the original matrix's first row. -/
theorem Rows.denominator_eq {input : RationalSidecar tau} {matrix : IntegralMatrix} (rows : Rows input matrix) :
    rows.denominator = fractionalDenominator matrix tau :=
  rows.laws.denominator_eq

/-- The cache is the original matrix's second row. -/
theorem Rows.numerator_eq {input : RationalSidecar tau} {matrix : IntegralMatrix} (rows : Rows input matrix) :
    rows.numerator = fractionalNumerator matrix tau :=
  rows.laws.numerator_eq

/-- Cache both actual matrix rows and their exact readings once, without performing any division. -/
@[noinline, nospecialize] def readRows (input : RationalSidecar tau) (matrix : IntegralMatrix) : Rows input matrix :=
  let denominator := fractionalDenominator matrix tau
  let numerator := fractionalNumerator matrix tau
  ⟨input, matrix, denominator, row input matrix 0, numerator, row input matrix 1, ⟨rfl, rfl, rfl, rfl⟩⟩

open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → ChartMatrix

/-- The projective matrix image reads the actual two cached rows in numerator–denominator order. -/
theorem readRows_projective (input : RationalSidecar tau) (matrix : IntegralMatrix) :
    let rows := readRows input matrix
    Line.Matrix.act (ChartMatrix.ofIntegralMatrix matrix) (Line.Proj.affine input.value) =
      ⟨rows.numeratorReading.value, rows.denominatorReading.value⟩ := by
  dsimp only
  change _ = (⟨(row input matrix 1).value, (row input matrix 0).value⟩ : Line.GaussianLine)
  rw [row_value, row_value]
  apply Line.Proj.ext <;>
    simp only [Line.Matrix.act, Line.Proj.affine, ChartMatrix.ofIntegralMatrix, mul_one] <;> apply add_comm

/-- An actual prepared fractional step with its exact original rows, productive output and retained rational reading. -/
structure Ready {input : RationalSidecar tau} {matrix : IntegralMatrix} (rows : Rows input matrix) where
  /-- The same cached original rows used by this action. -/
  source : Rows input matrix
  /-- The retained rows are the original supplied cache. -/
  source_eq : source = rows
  /-- The exact denominator reading has passed its nonzero check. -/
  nonzero : rows.denominatorReading.value ≠ 0
  /-- The actual prepared presentation of that same denominator. -/
  preparation : Prepared rows.denominator
  /-- Preparation consumes this exact original denominator reading and condition. -/
  preparation_eq : preparation = rows.denominatorReading.prepare nonzero
  /-- The actual productive multiplication by the retained reciprocal. -/
  output : CoherentNamed
  /-- The numerical output uses the cached original numerator and supplied preparation. -/
  output_eq : output = CoherentNamed.mul rows.numerator (preparation.quotient (Coherence.exact 1))
  /-- Exact provenance at this same actual numerical output. -/
  reading : RationalSidecar output
  /-- The output's exact value uses both original cached row readings. -/
  value_eq : reading.value = rows.numeratorReading.value / rows.denominatorReading.value

constructive_injectivity Ready

/-- Execute one nonzero checked row cache and retain its actual output and exact rational evidence. -/
@[noinline, nospecialize] def Rows.prepare {input : RationalSidecar tau} {matrix : IntegralMatrix}
    (rows : Rows input matrix) (nonzero : rows.denominatorReading.value ≠ 0) : Ready rows :=
  let preparation := rows.denominatorReading.prepare nonzero
  let output := CoherentNamed.mul rows.numerator (preparation.quotient (Coherence.exact 1))
  let reading := rows.numeratorReading.divide rows.denominatorReading preparation nonzero
  ⟨rows, rfl, nonzero, preparation, rfl, output, rfl, reading,
    rows.numeratorReading.divide_value rows.denominatorReading preparation nonzero⟩

/-- Read the retained denominator preparation at the exact original matrix row. -/
@[noinline, nospecialize] def Ready.toPreparation {input : RationalSidecar tau} {matrix : IntegralMatrix}
    {rows : Rows input matrix} (ready : Ready rows) :
    Prepared.DenominatorPreparation (fractionalDenominator matrix tau) :=
  rows.denominator_eq ▸
    (⟨ready.preparation.denominator, ready.preparation.apart, ready.preparation.equivalent⟩ :
      Prepared.DenominatorPreparation rows.denominator)

/-- The cached numerical output is the original fractional action through its same retained preparation. -/
theorem Ready.output_spec {input : RationalSidecar tau} {matrix : IntegralMatrix}
    {rows : Rows input matrix} (ready : Ready rows) :
    ready.output = fractionalLinear matrix tau ready.toPreparation := by
  rcases rows with ⟨source, request, denominator, denominatorReading, numerator, numeratorReading,
    ⟨source_eq, request_eq, denominator_eq, numerator_eq⟩⟩
  cases denominator_eq
  cases numerator_eq
  rcases ready with ⟨sourceRows, sourceRows_eq, nonzero, preparation, preparation_eq,
    output, output_eq, reading, value_eq⟩
  exact output_eq

/-- Exiting the actual homogeneous row cache at a nonzero final denominator recovers the prepared affine reading. -/
theorem Ready.projective_reading {input : RationalSidecar tau} {matrix : IntegralMatrix}
    (ready : Ready (readRows input matrix)) :
    (Line.Matrix.act (ChartMatrix.ofIntegralMatrix matrix) (Line.Proj.affine input.value)).Equivalent
      (Line.Proj.affine ready.reading.value) := by
  rw [readRows_projective, ready.value_eq]
  exact Line.Gaussian.Proj.equivalent_affineReading _ ready.nonzero

end Purelib.Approximation.Gaussian.FractionalAction.Integral.Rational

end
