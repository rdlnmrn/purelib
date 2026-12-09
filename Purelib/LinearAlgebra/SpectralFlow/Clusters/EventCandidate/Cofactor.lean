module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Source
import Purelib.Data.Fin
import Purelib.Polynomial.Dense.Bivariate.Gaussian.Lift
import Purelib.Polynomial.Dense.Power
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Arithmetic.Mul
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Reverse
import Purelib.Tactic.Ring

/-! Finite polynomial cofactors for the retained event candidate pencil. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Fin (divNat modNat mkDivMod_divNat_modNat)
open Purelib.Data.Vector.Basic (vectorOfFn_apply)
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra renaming Matrix → SquareMatrix
open Purelib.LinearAlgebra.PolynomialMatrix
open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Bivariate.Gaussian.Lift
open Purelib.Polynomial.Approximation
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Approximation.CoherentEvaluation
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Riemann.RootContinuation.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)
open Purelib.RootIsolation

/-- Sum a finite indexed family of bivariate tables in its original index order. -/
def bivariateSum : (size : Nat) → (Fin size → Bivariate.Basic.DenseBivariate Canonical) →
    Bivariate.Basic.DenseBivariate Canonical
  | 0, _ => Bivariate.Basic.zero
  | size + 1, values => Bivariate.Basic.add (values 0) (bivariateSum size fun index => values index.succ)

/-- Evaluation reads the same finite bivariate sum at the supplied coordinates. -/
theorem bivariateSum_eval : (size : Nat) → (values : Fin size → Bivariate.Basic.DenseBivariate Canonical) →
    (spectral parameter : Canonical) →
    Bivariate.Basic.eval (bivariateSum size values) spectral parameter =
      sumFin (fun index => Bivariate.Basic.eval (values index) spectral parameter)
  | 0, values, spectral, parameter => by
      rw [bivariateSum, Bivariate.Basic.eval_zero]
      unfold sumFin
      rw [List.ofFn_zero]
      rfl
  | size + 1, values, spectral, parameter => by
      rw [bivariateSum, Bivariate.Basic.eval_add, bivariateSum_eval, sumFin_succ]

/-- Regard an inner polynomial as a constant in the spectral coordinate. -/
def innerPolynomial (p : GaussianPolynomial) : Bivariate.Basic.DenseBivariate Canonical := ⟨[p]⟩

/-- The inner embedding reads the original parameter polynomial. -/
theorem innerPolynomial_eval (p : GaussianPolynomial) (spectral parameter : Canonical) :
    Bivariate.Basic.eval (innerPolynomial p) spectral parameter = p.eval parameter := by
  change (0 * spectral + p.eval parameter : Canonical) = _
  ring1

/-- The original coordinate polynomial, used for finite powers in either variable. -/
def coordinatePolynomial : GaussianPolynomial := ⟨[1, 0]⟩

/-- The coordinate polynomial reads the same supplied scalar. -/
theorem coordinatePolynomial_eval (point : Canonical) : coordinatePolynomial.eval point = point := by
  change ((0 * point + 1) * point + 0 : Canonical) = point
  ring1

/-- A finite inner-coordinate power, with its original exponent. -/
def innerPower (degree : Nat) : Bivariate.Basic.DenseBivariate Canonical :=
  innerPolynomial (Power.power coordinatePolynomial degree)

/-- A finite outer-coordinate power, with its original exponent. -/
def outerPower (degree : Nat) : Bivariate.Basic.DenseBivariate Canonical :=
  SeparatedVariables.lifted (Power.power coordinatePolynomial degree)

/-- Read the original parameter power. -/
theorem innerPower_eval (degree : Nat) (spectral parameter : Canonical) :
    Bivariate.Basic.eval (innerPower degree) spectral parameter = parameter ^ degree := by
  rw [innerPower, innerPolynomial_eval, Power.eval_power, coordinatePolynomial_eval]

/-- Read the original spectral power. -/
theorem outerPower_eval (degree : Nat) (spectral parameter : Canonical) :
    Bivariate.Basic.eval (outerPower degree) spectral parameter = spectral ^ degree := by
  rw [outerPower, eval_lifted, Power.eval_power, coordinatePolynomial_eval]

variable {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
variable {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
variable {root : CertifiedName track} {view : NormalizedCache cache} {input : FTA.Positive.Input.PositiveInput q}

/-- The inverse row index determined by the two original unit coordinates. -/
def EventCandidateSource.unitIndex (_source : EventCandidateSource root view input) (positive : 0 < n) :
    Fin (n * q.natDegree) :=
  Fin.mkDivMod ⟨0, positive⟩ ⟨0, input.degreePositive⟩

/-- The finite cofactor of the original characteristic in the pencil residual.

Each summand uses an actual retained inverse entry and the corresponding
parameter-power coordinate of the original block vector. -/
def EventCandidateSource.characteristicCofactor (source : EventCandidateSource root view input)
    (positive : 0 < n) : Bivariate.Basic.DenseBivariate Canonical :=
  bivariateSum (n * q.natDegree) fun row =>
    if (divNat row).val + 1 < n then Bivariate.Basic.zero else
      Bivariate.Basic.mul (SeparatedVariables.lifted (source.pencil.data.inverse (source.unitIndex positive) row))
        (innerPower (modNat row).val)

/-- The finite cofactor of the original parameter-polynomial error in the same residual. -/
def EventCandidateSource.parameterCofactor (source : EventCandidateSource root view input)
    (positive : 0 < n) : Bivariate.Basic.DenseBivariate Canonical :=
  bivariateSum (n * q.natDegree) fun row =>
    if (divNat row).val + 1 < n then Bivariate.Basic.zero else
      Bivariate.Basic.mul (SeparatedVariables.lifted (source.pencil.data.inverse (source.unitIndex positive) row))
        (bivariateSum n fun column => Bivariate.Basic.mul (outerPower column.val)
          (innerPolynomial (companionErrorPolynomial source.companion.matrix
            (Purelib.Data.Vector.Basic.vectorOfFn fun index =>
              if index.val + 1 = q.natDegree then source.companion.leadingInverse else 0)
            (Purelib.Data.List.getD view.table.coeffs.tail.reverse column.val 0).coeffs (modNat row))))

/-- The characteristic cofactor reads the original inverse row and block powers. -/
theorem EventCandidateSource.characteristicCofactor_eval (source : EventCandidateSource root view input)
    (positive : 0 < n) (spectral parameter : Canonical) :
    Bivariate.Basic.eval (source.characteristicCofactor positive) spectral parameter =
      sumFin (fun row => if (divNat row).val + 1 < n then 0 else
        (source.pencil.data.inverse (source.unitIndex positive) row).eval spectral *
          parameter ^ (modNat row).val) := by
  rw [characteristicCofactor, bivariateSum_eval]
  apply sumFin_congr
  intro row
  by_cases condition : (divNat row).val + 1 < n
  · rw [ite_eq_left condition, Bivariate.Basic.eval_zero, ite_eq_left condition]
  · rw [ite_eq_right condition, Bivariate.Basic.eval_mul, eval_lifted, innerPower_eval, ite_eq_right condition]

/-- The parameter-error cofactor reads the same cached inverse row and Horner error polynomials. -/
theorem EventCandidateSource.parameterCofactor_eval (source : EventCandidateSource root view input)
    (positive : 0 < n) (spectral parameter : Canonical) :
    Bivariate.Basic.eval (source.parameterCofactor positive) spectral parameter =
      sumFin (fun row => if (divNat row).val + 1 < n then 0 else
        (source.pencil.data.inverse (source.unitIndex positive) row).eval spectral *
          sumFin (fun column : Fin n => spectral ^ column.val * source.coefficientError parameter column
            (modNat row))) := by
  rw [parameterCofactor, bivariateSum_eval]
  apply sumFin_congr
  intro row
  by_cases condition : (divNat row).val + 1 < n
  · rw [ite_eq_left condition, Bivariate.Basic.eval_zero, ite_eq_left condition]
  · rw [ite_eq_right condition, Bivariate.Basic.eval_mul, eval_lifted, bivariateSum_eval, ite_eq_right condition]
    congr 1
    apply sumFin_congr
    intro column
    rw [Bivariate.Basic.eval_mul, outerPower_eval, innerPolynomial_eval, companionErrorPolynomial_eval,
      source.coefficientError_eq]

/-- The retained pencil has the actual characteristic and parameter-error factors at every scalar pair.

Both cofactors are finite bivariate tables computed from the same retained
inverse row and Horner errors; neither coordinate is assumed to be a root. -/
theorem EventCandidateSource.polynomial_cofactors (source : EventCandidateSource root view input)
    (positive : 0 < n) (spectral parameter : Canonical) :
    source.pencil.polynomial.eval spectral =
      Bivariate.Basic.eval view.table spectral parameter *
          Bivariate.Basic.eval (source.characteristicCofactor positive) spectral parameter +
        q.eval parameter * Bivariate.Basic.eval (source.parameterCofactor positive) spectral parameter := by
  rw [source.polynomial_residual_factored spectral parameter positive,
    source.characteristicCofactor_eval positive spectral parameter,
    source.parameterCofactor_eval positive spectral parameter]
  rw [SquareMatrix.Multiplication.matrixVector_apply, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro row
  rw [Evaluation.evalMatrix_apply]
  rw [source.factoredBlockResidual_apply, source.blockResidual_apply]
  by_cases condition : (divNat row).val + 1 < n
  · have zero : spectral * eventBlockPowers n q.natDegree spectral parameter row -
        SquareMatrix.Multiplication.matrixVector source.matrix
          (eventBlockPowers n q.natDegree spectral parameter) row = 0 := by
      rw [← mkDivMod_divNat_modNat row, source.matrixLaws.matrix_eq, eventBlockCompanion_shift _ _ _ _ _ condition,
        sub_self]
    rw [zero, ite_eq_left condition, ite_eq_left condition]
    ring1
  · have terminal := source.terminal_residual_factored spectral parameter (divNat row) (modNat row) condition
    rw [mkDivMod_divNat_modNat] at terminal
    rw [terminal, ite_eq_right condition, ite_eq_right condition]
    unfold EventCandidateSource.unitIndex
    ring1

/-- Evaluate a finite bivariate table at the retained event and a coherent spectral reading. -/
def bivariateEventReading (root : CertifiedName track) (table : Bivariate.Basic.DenseBivariate Canonical)
    (spectral : Reading) : Reading :=
  eventPolynomial root spectral table.coeffs.reverse

/-- A sample reads the same finite table at the same event and spectral samples. -/
theorem bivariateEventReading_sample (root : CertifiedName track) (table : Bivariate.Basic.DenseBivariate Canonical)
    (spectral : Reading) (sample : Nat) :
    (bivariateEventReading root table spectral).source.sample sample =
      Bivariate.Basic.eval table (spectral.source.sample sample) (root.geometric.sample sample) := by
  rw [bivariateEventReading, eventPolynomial_sample, Purelib.Data.List.Reverse.reverse_reverse]
  rfl

/-- Evaluate an original Gaussian polynomial at the supplied coherent spectral reading. -/
def spectralPolynomialReading (polynomial : GaussianPolynomial) (spectral : Reading) : Reading :=
  ⟨Horner.polynomialEval polynomial spectral.channel,
    Evaluation.evaluate polynomial spectral.source,
    evaluate_agrees polynomial spectral.channel spectral.source spectral.agreement⟩

/-- The original pencil is the actual characteristic fibre times its computed finite cofactor.

The cofactor is constructed from the same retained inverse row and event
parameter. The parameter-error term is removed using the original event root
certificate, uniformly for every coherent spectral reading. -/
def EventCandidateSource.characteristic_factor (source : EventCandidateSource root view input)
    (positive : 0 < n) (table : CoefficientTable) (tableEq : table = progressiveTail view root.value)
    (spectral : Reading) : Equivalence.NamedEquivalent
      (spectralPolynomialReading source.pencil.polynomial spectral).channel.name
      ((characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq spectral).mul
        (bivariateEventReading root (source.characteristicCofactor positive) spectral)).channel.name := by
  let pencil := spectralPolynomialReading source.pencil.polynomial spectral
  let characteristic := characteristicReadingAt view root.value root.geometric root.geometric_agrees
    table tableEq spectral
  let cofactor := bivariateEventReading root (source.characteristicCofactor positive) spectral
  let error := (eventCoefficient root q).mul (bivariateEventReading root (source.parameterCofactor positive) spectral)
  let right := (characteristic.mul cofactor).add error
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq pencil.source.toApproximation
    right.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      change (Evaluation.evaluate source.pencil.polynomial spectral.source).sample index = _
      rw [Evaluation.evaluate_sample]
      change _ = ((characteristic.source.mul cofactor.source).add error.source).sample index
      rw [GeometricApproximation.add_sample, GeometricApproximation.mul_sample]
      change _ = characteristic.source.sample index * cofactor.source.sample index +
        ((eventCoefficient root q).source.mul
          (bivariateEventReading root (source.parameterCofactor positive) spectral).source).sample index
      rw [GeometricApproximation.mul_sample]
      change _ = characteristic.source.sample index * cofactor.source.sample index +
        (Evaluation.evaluate q root.geometric).sample index * _
      rw [Evaluation.evaluate_sample, characteristicReadingAt_sample, bivariateEventReading_sample,
        bivariateEventReading_sample]
      exact source.polynomial_cofactors positive _ _)
  have identity := pencil.agreement.trans (samples.toNamed.trans right.agreement.symm)
  have zero : Equivalence.NamedEquivalent error.channel.name
      (Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed.Coherence.exact 0).name := by
    have product := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      (eventCoefficient root q).channel (Name.Coherent.CoherentNamed.Coherence.exact 0)
      (bivariateEventReading root (source.parameterCofactor positive) spectral).channel
      (bivariateEventReading root (source.parameterCofactor positive) spectral).channel
      root.polynomial_zero (Equivalence.NamedEquivalent.refl _)
    exact product.trans (Arithmetic.Mul.coherentMul_zero_left _)
  have sum := Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (characteristic.mul cofactor).channel (characteristic.mul cofactor).channel error.channel
    (Name.Coherent.CoherentNamed.Coherence.exact 0) (Equivalence.NamedEquivalent.refl _) zero
  exact identity.trans (sum.trans (Arithmetic.Add.coherentAdd_zero_right _))

end Purelib.LinearAlgebra.SpectralFlow.Clusters
