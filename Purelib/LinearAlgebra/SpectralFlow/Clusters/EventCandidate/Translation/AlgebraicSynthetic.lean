module

public import Purelib.LinearAlgebra.SpectralFlow.Clusters.EventCandidate.Translation.Synthetic
import Purelib.Data.List.Map
import Purelib.Approximation.Gaussian.Arithmetic.Add
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Division.Prepared.Factor
import Purelib.Tactic.QuotientFreeOmega

/-! Synthetic division retaining algebraic owners for every intermediate coefficient. -/

public section

namespace Purelib.LinearAlgebra.SpectralFlow.Clusters.AlgebraicSynthetic

open Purelib.LinearAlgebra.Matrix.Determinant.Coherent (Reading)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Provenance
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.LinearAlgebra.Matrix.Hermitian.Path (RawPiece)
open Purelib.LinearAlgebra.PolynomialMatrix.Characteristic (CoefficientCache)
open Purelib.Polynomial.Dense.Gaussian.Coefficient.Progressive.Table (CoefficientTable)
open Purelib.Roots.Coherent.CoherentRoot (GaussianPolynomial Box WindingOneTrack CertifiedName)

/-- Compute the synthetic quotient and remainder with their original algebraic sidecars.

The recurrence uses the same multiplication and addition as coherent synthetic
division, so each quotient occurrence retains a sidecar for that very reading. -/
@[expose] def divideAux (root leading : AlgebraicReading) :
    List AlgebraicReading → List AlgebraicReading × AlgebraicReading
  | [] => ([], leading)
  | coefficient :: remaining =>
    let next : AlgebraicReading := ⟨(leading.1.mul root.1).add coefficient.1,
      (leading.2.mul root.2).add coefficient.2⟩
    let result := divideAux root next remaining
    (leading :: result.1, result.2)

/-- Forgetting sidecars reads back the original coherent synthetic computation. -/
theorem divideAux_readings (root leading : AlgebraicReading) : ∀ remaining : List AlgebraicReading,
    ((divideAux root leading remaining).1.map (fun value => value.1), (divideAux root leading remaining).2.1) =
      CoherentSynthetic.divideAux root.1 leading.1 (remaining.map (fun value => value.1))
  | [] => rfl
  | coefficient :: remaining => by
    let nextLeading : AlgebraicReading := ⟨(leading.1.mul root.1).add coefficient.1,
      (leading.2.mul root.2).add coefficient.2⟩
    have next := divideAux_readings root nextLeading remaining
    exact congrArg (fun result : List Reading × Reading => (leading.1 :: result.1, result.2)) next

/-- The algebraic quotient has one entry for each original trailing coefficient. -/
theorem divideAux_length (root leading : AlgebraicReading) (remaining : List AlgebraicReading) :
    (divideAux root leading remaining).1.length = remaining.length := by
  have same := congrArg Prod.fst (divideAux_readings root leading remaining)
  have lengths := congrArg List.length same
  rw [Purelib.Data.List.Map.length_map, CoherentSynthetic.divideAux_length,
    Purelib.Data.List.Map.length_map] at lengths
  exact lengths

/-- The retained algebraic remainder compares to evaluation of the same original coefficients. -/
def remainder (root leading : AlgebraicReading) (remaining : List AlgebraicReading) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
      (divideAux root leading remaining).2.1.channel.name
      (CoherentSynthetic.evaluate root.1 ((leading :: remaining).map (fun value => value.1))).channel.name := by
  have reading := congrArg Prod.snd (divideAux_readings root leading remaining)
  change (divideAux root leading remaining).2.1 = _ at reading
  rw [reading]
  exact CoherentSynthetic.remainder root.1 leading.1 (remaining.map (fun value => value.1))

/-- Compute only the quotient, stopping before the unused final remainder. -/
@[expose] def quotientAux (root leading : AlgebraicReading) : List AlgebraicReading → List AlgebraicReading
  | [] => []
  | [_] => [leading]
  | coefficient :: next :: remaining =>
    let retained : AlgebraicReading := ⟨(leading.1.mul root.1).add coefficient.1,
      (leading.2.mul root.2).add coefficient.2⟩
    leading :: quotientAux root retained (next :: remaining)

/-- The quotient-only computation returns the same original synthetic quotient. -/
theorem quotientAux_eq (root leading : AlgebraicReading) : ∀ remaining : List AlgebraicReading,
    quotientAux root leading remaining = (divideAux root leading remaining).1
  | [] => rfl
  | [_] => rfl
  | coefficient :: next :: remaining => by
    let retained : AlgebraicReading := ⟨(leading.1.mul root.1).add coefficient.1,
      (leading.2.mul root.2).add coefficient.2⟩
    exact congrArg (List.cons leading) (quotientAux_eq root retained (next :: remaining))

/-- Strip one coordinate using the retained coefficient and root sidecars. -/
@[expose] def quotient (root : AlgebraicReading) : List AlgebraicReading → List AlgebraicReading
  | [] => []
  | leading :: remaining => quotientAux root leading remaining

/-- Each stripping step removes exactly one displayed coefficient, when present. -/
theorem quotient_length (root : AlgebraicReading) (coefficients : List AlgebraicReading) :
    (quotient root coefficients).length = coefficients.length - 1 := by
  cases coefficients with
  | nil => rfl
  | cons leading remaining =>
    change (quotientAux root leading remaining).length = (remaining.length + 1) - 1
    rw [quotientAux_eq, divideAux_length]
    exact Nat.add_sub_cancel remaining.length 1

/-- Strip the supplied ordered root occurrences, retaining algebraic quotient coefficients. -/
@[expose] def strip : List AlgebraicReading → List AlgebraicReading → List AlgebraicReading
  | [], coefficients => coefficients
  | root :: roots, coefficients => strip roots (quotient root coefficients)

/-- The actual retained coefficient count decreases for every supplied occurrence. -/
theorem strip_length : ∀ (roots coefficients : List AlgebraicReading),
    (strip roots coefficients).length = coefficients.length - roots.length
  | [], coefficients => (Nat.sub_zero coefficients.length).symm
  | root :: roots, coefficients => by
    rw [strip, strip_length, quotient_length]
    change (coefficients.length - 1) - roots.length = coefficients.length - (roots.length + 1)
    omega0

/-- A nonempty residual retains the same original leading coefficient occurrence. -/
theorem strip_leading : ∀ (roots : List AlgebraicReading) (leading : AlgebraicReading)
    (remaining : List AlgebraicReading), roots.length < (leading :: remaining).length →
      ∃ tail, strip roots (leading :: remaining) = leading :: tail
  | [], _, remaining, _ => ⟨remaining, rfl⟩
  | root :: roots, leading, [], bound => by
    change roots.length + 1 < 1 at bound
    exact (Nat.not_lt_of_ge (Nat.succ_le_succ (Nat.zero_le roots.length)) bound).elim
  | root :: roots, leading, coefficient :: remaining, bound => by
    have length := divideAux_length root
      ⟨(leading.1.mul root.1).add coefficient.1, (leading.2.mul root.2).add coefficient.2⟩ remaining
    have nextBound : roots.length <
        (leading :: (divideAux root
          ⟨(leading.1.mul root.1).add coefficient.1,
            (leading.2.mul root.2).add coefficient.2⟩ remaining).1).length := by
      change roots.length < _ + 1
      rw [length]
      change roots.length + 1 < (remaining.length + 1) + 1 at bound
      omega0
    have retained := strip_leading roots leading _ nextBound
    change ∃ tail, strip roots (quotientAux root leading (coefficient :: remaining)) = leading :: tail
    rw [quotientAux_eq]
    exact retained

/-- The original coefficient sidecars evaluate to the retained characteristic fibre. -/
def characteristic_readback {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (owner : Algebraic.Sidecar root.value) (point : Reading) :
    Equivalence.NamedEquivalent
      (CoherentSynthetic.evaluate point
        ((view.table.coeffs.map (algebraicEventCoefficient root owner)).map (fun value => value.1))).channel.name
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq
        point).channel.name := by
  let ascending := view.table.coeffs.reverse.map (algebraicEventCoefficient root owner)
  let original := eventPolynomial root point view.table.coeffs.reverse
  have compared := CoherentSynthetic.translatedReadback point ascending
  dsimp only [ascending] at compared
  rw [← Purelib.Data.List.Reverse.map_reverse, ← Purelib.Data.List.Reverse.map_reverse,
    Purelib.Data.List.Reverse.reverse_reverse] at compared
  have samples := Sequence.Equivalence.approximationEquivalentOfSamplesEq
    (evaluateTranslated point ascending).source.toApproximation original.source.toApproximation (fun index => by
      rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample]
      exact original_coefficients_sample root owner point index view.table.coeffs.reverse)
  exact compared.trans ((evaluateTranslated point ascending).agreement.trans
    (samples.toNamed.trans (original.agreement.symm.trans
      (eventCandidate_characteristic root view table tableEq point).symm)))

/-- A characteristic zero gives a zero of the original ordered algebraic coefficient readings. -/
def characteristic_zero {n : Nat} {piece : RawPiece n} {cache : CoefficientCache piece}
    {q : GaussianPolynomial} {ambient : Box} {track : WindingOneTrack q ambient}
    (root : CertifiedName track) (view : NormalizedCache cache) (table : CoefficientTable)
    (tableEq : table = progressiveTail view root.value) (owner : Algebraic.Sidecar root.value) (point : Reading)
    (zero : Equivalence.Zero.ZeroIdentity
      (characteristicReadingAt view root.value root.geometric root.geometric_agrees table tableEq point).channel) :
    Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate point
        ((view.table.coeffs.map (algebraicEventCoefficient root owner)).map (fun value => value.1))).channel :=
  (characteristic_readback root view table tableEq owner point).trans zero

/-- A certified zero removes the retained remainder from the original synthetic factorization. -/
def factor_of_zero (root leading : AlgebraicReading) (remaining : List AlgebraicReading) (point : Reading)
    (retained : List AlgebraicReading) (retained_eq : retained = quotient root (leading :: remaining))
    (zero : Purelib.Approximation.Gaussian.Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate root.1 ((leading :: remaining).map (fun value => value.1))).channel) :
    Purelib.Approximation.Gaussian.Equivalence.NamedEquivalent
      (CoherentSynthetic.evaluate point ((leading :: remaining).map (fun value => value.1))).channel.name
      ((point.add root.1.neg).mul
        (CoherentSynthetic.evaluate point
          (retained.map (fun value => value.1)))).channel.name := by
  let readings := remaining.map (fun value => value.1)
  let divided := CoherentSynthetic.divideAux root.1 leading.1 readings
  let linear := point.add root.1.neg
  let original := CoherentSynthetic.evaluate point divided.1
  let cached := CoherentSynthetic.evaluate point (retained.map (fun value => value.1))
  have quotientEq : retained.map (fun value => value.1) = divided.1 := by
    rw [retained_eq, quotient, quotientAux_eq]
    exact congrArg Prod.fst (divideAux_readings root leading remaining)
  have quotientReading : Equivalence.NamedEquivalent original.channel.name cached.channel.name := by
    dsimp only [original, cached]
    rw [quotientEq]
    exact Equivalence.NamedEquivalent.refl _
  have remainderZero : Equivalence.Zero.ZeroIdentity divided.2.channel :=
    zero.transport (CoherentSynthetic.remainder root.1 leading.1 readings).symm
  have factor := CoherentSynthetic.factor root.1 leading.1 readings point
  have product := Arithmetic.Add.addRightZero (linear.mul original).channel divided.2.channel remainderZero
  have compare := Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    linear.channel linear.channel original.channel cached.channel (Equivalence.NamedEquivalent.refl _) quotientReading
  exact factor.trans (product.trans compare)

/-- Distinct coherent zeros transfer a zero to the actual retained synthetic quotient.

The prepared difference belongs to the original readings. Both zeros concern
the same original coefficient list; no eigenvalue or multiplicity is assumed. -/
def quotient_zero (root point leading : AlgebraicReading) (remaining : List AlgebraicReading)
    (difference : Division.Prepared (point.1.add root.1.neg).channel)
    (rootZero : Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate root.1 ((leading :: remaining).map (fun value => value.1))).channel)
    (pointZero : Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate point.1 ((leading :: remaining).map (fun value => value.1))).channel) :
    Equivalence.Zero.ZeroIdentity
      (CoherentSynthetic.evaluate point.1
        ((quotient root (leading :: remaining)).map (fun value => value.1))).channel := by
  let quotientReading := CoherentSynthetic.evaluate point.1
    ((quotient root (leading :: remaining)).map (fun value => value.1))
  have factor := factor_of_zero root leading remaining point.1 (quotient root (leading :: remaining)) rfl rootZero
  have productZero : Equivalence.Zero.ZeroIdentity ((point.1.add root.1.neg).mul quotientReading).channel :=
    pointZero.transport factor
  exact difference.zero_other_factor quotientReading.channel productZero

end Purelib.LinearAlgebra.SpectralFlow.Clusters.AlgebraicSynthetic

end
