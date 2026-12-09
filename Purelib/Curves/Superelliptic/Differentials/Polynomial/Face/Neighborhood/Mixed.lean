module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.Variation
import Purelib.RootIsolation.Power.MeshCoords.Value
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Nat.Order

/-!
# Uniform mixed-coefficient tails on the retained physical-face square

The original row cache supplies one cleared polynomial at each actual
query point. Its original Y output and the uniform numerator bound prepare
the same Y/H names. Original denominator clearing and finite operational
comparison then pay a positive tail of the full ordered mixed sum.
All denominator occurrences and mixed cross terms remain present.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.SpatialNeighborhood

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Algebra.FiniteSum.Fin
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {polynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared polynomial current}
  {value : Value prepared polynomial sampled} {start : Nat} {cap : Fraction.Rational}
  {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}

/-- One original region payment and cached point-independent mixed quadrance on the same face square.

The actual inverse source-box bound is read once before the original
residual search. The lower scalar keeps the separate quarter numerator,
whole-ball and comparison factors; no coefficient reading is observed.
-/
@[expose] def MixedPayment (retained : SpatialNeighborhood prepared polynomial sampled value start cap) : Type :=
  (radiusSq : {bound : Fraction.Rational // bound =
    (Coordinates.Evaluations.sourceBox mesh coordinates sampled.physicalSheet).normSqBound}) ×
  (_denominator : Coordinates.QueryAt.UniformPayment clearance retained.spatial.payment.selection.stage) ×
    {lower : Fraction.Rational // lower = sampled.apartTail.2.lowerSq / 4 / 8 / 4 /
      (1 + 2 * (1 + radiusSq.val ^ (degree.value - 1))) ∧ 0 < lower}

/-- Pay the same original region once and retain a common positive bound for the original mixed sampler.

The actual mesh, inverse-bank value and sampled H tail supply the scalar
bound. No new face query, root program, row polynomial or observation is
constructed. Each nearby coefficient comparison keeps its own paid floor.
-/
def prepareMixedPayment (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (prepared : FaceEvaluation rows nonzero budget mesh coordinates) (polynomial : CoefficientPolynomial)
    (sampled : Sampling prepared polynomial current) {value : Value prepared polynomial sampled}
    (retained : SpatialNeighborhood prepared polynomial sampled value start cap) : MixedPayment retained := by
  let radiusSq := (Coordinates.Evaluations.sourceBox mesh coordinates sampled.physicalSheet).normSqBound
  let denominator := Coordinates.QueryAt.prepareUniformPayment clearance retained.spatial.payment.selection.stage
  let lower := sampled.apartTail.2.lowerSq / 4 / 8 / 4 / (1 + 2 * (1 + radiusSq ^ (degree.value - 1)))
  have radiusNonnegative : 0 ≤ radiusSq :=
    (Coordinates.Evaluations.sourceBox mesh coordinates sampled.physicalSheet).normSqBound_nonneg
  have incrementPositive : 0 < 1 + radiusSq ^ (degree.value - 1) :=
    Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Fraction.Order.Arithmetic.pow_nonneg_direct radiusNonnegative _)
  have upperPositive : 0 < 1 + 2 * (1 + radiusSq ^ (degree.value - 1)) :=
    Fraction.Order.Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      (Fraction.Order.Arithmetic.mul_nonneg_direct (by decide) incrementPositive.le)
  have lowerPositive : 0 < lower := Fraction.Order.Field.div_pos_direct
    (Fraction.Order.Field.div_pos_direct
      (Fraction.Order.Field.div_pos_direct
        (Fraction.Order.Field.div_pos_direct sampled.apartTail.2.positive (by decide)) (by decide))
      (by decide)) upperPositive
  exact ⟨⟨radiusSq, rfl⟩, denominator, ⟨lower, rfl, lowerPositive⟩⟩

namespace MixedPayment

variable {retained : SpatialNeighborhood prepared polynomial sampled value start cap}

/-- Read the same source-box quadrance bound. -/
@[expose] def radiusSq (payment : MixedPayment retained) : Fraction.Rational := payment.1.val

/-- Read the same original point-independent residual request. -/
@[expose] def denominator (payment : MixedPayment retained) := payment.2.1

/-- Read the cached positive quadrance for the original full mixed sampler. -/
@[expose] def lower (payment : MixedPayment retained) : Fraction.Rational := payment.2.2.val

/-- The common mixed bound is strictly positive. -/
theorem lower_positive (payment : MixedPayment retained) : 0 < payment.lower := payment.2.2.property.2

end MixedPayment

/-- The actual query point, its once-constructed cleared polynomial and its original saved Y output. -/
@[expose] def MixedInputs
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit) : Type :=
  (point : {x : Canonical // x = query.input.sample 0}) ×
  (_polynomial : {H : CoefficientPolynomial // H = curve.clearedPolynomial coefficients rows point.val}) ×
    {output : GeometricApproximation // output = query.geometric}

namespace MixedInputs

variable {query : Coordinates.QueryAt budget mesh coordinates
  ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}

/-- Read the exact point of this original saved face query. -/
@[expose] def point (inputs : MixedInputs (rows := rows) query) : Canonical := inputs.1.val

/-- Read the same H polynomial built once from the original saved rows at this query point. -/
@[expose] def cleared (inputs : MixedInputs (rows := rows) query) : CoefficientPolynomial := inputs.2.1.val

/-- Read the same original query's Y output. -/
@[expose] def output (inputs : MixedInputs (rows := rows) query) : GeometricApproximation := inputs.2.2.val

end MixedInputs

variable {retained : SpatialNeighborhood prepared polynomial sampled value start cap}
  {query : Coordinates.QueryAt budget mesh coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit}

/-- The original uniform Y tail, its once-prepared name and the apartness of that exact name. -/
@[expose] def MixedDenominator (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained) : Type 1 :=
  (tail : {saved : GeometricApproximation.ApartTail inputs.output //
    saved.1 = payment.denominator.selection.stage ∧ saved.2.lowerSq = payment.denominator.lower}) ×
  (name : {saved : CoherentNamed // saved = tail.val.value}) ×
    {apart : Named.Apart name.val.name // apart.certificate.lowerSq = tail.val.2.lowerSq / 8}

/-- The same H_x program, its uniform tail and its once-prepared original name and apartness. -/
@[expose] def MixedNumerator (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained) : Type 1 :=
  (program : {saved : GeometricApproximation //
    saved = Evaluation.Geometric.polynomialEval inputs.cleared inputs.output}) ×
  (tail : {saved : GeometricApproximation.ApartTail program.val //
    saved.1 = payment.denominator.selection.stage ∧ saved.2.lowerSq = sampled.apartTail.2.lowerSq / 4}) ×
  (name : {saved : CoherentNamed // saved = tail.val.value}) ×
    {apart : Named.Apart name.val.name // apart.certificate.lowerSq = tail.val.2.lowerSq / 8}

/-- The original ordered mixed name, its common Y power and the operational comparison to that same H_x name. -/
@[expose] def MixedNames (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained)
    (denominator : MixedDenominator inputs payment) (numerator : MixedNumerator inputs payment) : Type 1 :=
  (coefficient : {name : CoherentNamed // name = curve.coefficientCombination
    (fun index => CoherentNamed.Coherence.exact (coefficients index))
    (CoherentNamed.Coherence.exact inputs.point) denominator.2.1.val denominator.2.2.val}) ×
  (factor : {name : CoherentNamed // name = Power.namedPower denominator.2.1.val (degree.value - 1)}) ×
    NamedEquivalent (CoherentNamed.mul coefficient.val factor.val).name numerator.2.2.1.val.name

/-- Actual mixed/factor streams, their paid original tails and one saved coefficient observation. -/
@[expose] def MixedCoefficient (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained)
    (denominator : MixedDenominator inputs payment) (numerator : MixedNumerator inputs payment) : Type 1 :=
  (names : MixedNames inputs payment denominator numerator) ×
  (streams : CoefficientStreams names.1.val names.2.1.val numerator.2.2.1.val) ×
  (tails : CoefficientTails streams numerator.2.2.2.val) ×
    {reading : Canonical // reading = streams.first.val.sample tails.2.val.1 ∧
      payment.lower ≤ normSq reading ∧ tails.2.val.2.lowerSq = payment.lower}

set_option genInjectivity false in
/-- The same query's exact H_x, original Y/H names and paid full mixed coefficient sampler.

Each group retains a distinct cache stage of the same construction. These
are exact existing-owner views, without an alternative surface, root,
coefficient basis or pointwise identification of independent quotients.
-/
structure MixedAt
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (payment : MixedPayment retained) : Type 1 where
  /-- The retained x, H_x and Y cache group for this query. -/
  inputs : MixedInputs (rows := rows) query
  /-- The original uniform Y tail and its saved division name. -/
  denominator : MixedDenominator inputs payment
  /-- The uniform H_x tail and its saved nonvanishing name. -/
  numerator : MixedNumerator inputs payment
  /-- The retained coefficient comparison, canonical streams and observation cache. -/
  preparation : MixedCoefficient inputs payment denominator numerator

/-- Prepare only the original uniform Y tail and its actual once-bound name. -/
private def prepareMixedDenominator (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained) :
    MixedDenominator inputs payment := by
  let tail := payment.denominator.apartTail query inputs.output inputs.2.2.property
  let name := tail.value
  let apart := tail.apart
  exact ⟨⟨tail,
    payment.denominator.apartTail_floor query inputs.output inputs.2.2.property,
    payment.denominator.apartTail_lowerSq query inputs.output inputs.2.2.property⟩,
    ⟨name, rfl⟩, ⟨apart, tail.apart_lowerSq⟩⟩

/-- The retained H_x program reads the same saved-row sum at every stage of the same query. -/
private theorem numerator_sample (inputs : MixedInputs (rows := rows) query) (stage : Nat) :
    (Evaluation.Geometric.polynomialEval inputs.cleared inputs.output).sample stage =
      sumFin (fun denominator : Fin (degree.value - 1) =>
        (rows.val denominator).eval (query.input.sample stage) *
          query.geometric.sample stage ^ (degree.value - 1 - (denominator.val + 1))) := by
  have pointEq : inputs.point = query.input.sample stage := inputs.1.property.trans
    ((query.input_sample 0).trans (query.input_sample stage).symm)
  have outputEq := congrArg (fun stream : GeometricApproximation => stream.sample stage) inputs.2.2.property
  exact (Evaluation.Geometric.polynomialEval_sample inputs.cleared inputs.output stage).trans
    ((congrArg (fun H : CoefficientPolynomial => H.eval (inputs.output.sample stage))
      inputs.2.1.property).trans ((rows.cleared_eval_saved inputs.point (inputs.output.sample stage)).trans
        (congrArg₂ (fun point sheet : Canonical => sumFin
          (fun denominator : Fin (degree.value - 1) => (rows.val denominator).eval point *
            sheet ^ (degree.value - 1 - (denominator.val + 1)))) pointEq outputEq)))

/-- Certify that same H_x program at the common paid stage using the actual saved square. -/
private def prepareMixedNumerator (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained)
    (polynomial_eq : polynomial = prepared.polynomial)
    (inside : retained.neighborhood.box.Contains (query.input.sample 0)) : MixedNumerator inputs payment := by
  let program := Evaluation.Geometric.polynomialEval inputs.cleared inputs.output
  let lower := sampled.apartTail.2.lowerSq / 4
  have positive : 0 < lower := Fraction.Order.Field.div_pos_direct sampled.apartTail.2.positive (by decide)
  have bounded : ∀ index, lower ≤ normSq (program.sample (max payment.denominator.selection.stage index)) := by
    intro index
    let stage := max payment.denominator.selection.stage index
    have later := payment.denominator.selection.lower.trans
      (Data.Nat.Order.le_max_left payment.denominator.selection.stage index)
    have inputEq : query.input.sample stage = query.input.sample 0 :=
      (query.input_sample stage).trans (query.input_sample 0).symm
    have pointInside : retained.neighborhood.box.Contains (query.input.sample stage) :=
      Eq.mpr (congrArg retained.neighborhood.box.Contains inputEq) inside
    have lowerBound := retained.numerator_lower_on_box polynomial_eq query stage later pointInside
    exact lowerBound.trans_eq (congrArg normSq (numerator_sample inputs stage)).symm
  let tail := GeometricApproximation.ApartTail.ofLower program payment.denominator.selection.stage lower
    positive bounded
  let name := tail.value
  let apart := tail.apart
  exact ⟨⟨program, rfl⟩, ⟨tail, rfl, rfl⟩, ⟨name, rfl⟩, ⟨apart, tail.apart_lowerSq⟩⟩

/-- Compose original clearing with the actual same-input polynomial program and its saved nonvanishing name. -/
private def prepareMixedNames (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained)
    (denominator : MixedDenominator inputs payment) (numerator : MixedNumerator inputs payment) :
    MixedNames inputs payment denominator numerator := by
  let coefficient := curve.coefficientCombination (fun index => CoherentNamed.Coherence.exact (coefficients index))
    (CoherentNamed.Coherence.exact inputs.point) denominator.2.1.val denominator.2.2.val
  let factor := Power.namedPower denominator.2.1.val (degree.value - 1)
  let cleared := curve.coefficientCombination_mul_power_equivalent_polynomial coefficients rows inputs.point
    denominator.2.1.val denominator.2.2.val inputs.cleared inputs.2.1.property
  let ySame := (GeometricApproximation.ApartTail.equivalent denominator.1.val).transport rfl
    (congrArg CoherentNamed.name denominator.2.1.property).symm
  let horner := Evaluation.Geometric.polynomialEval_equivalent inputs.cleared denominator.2.1.val
    inputs.output ySame.symm
  let hSame := (GeometricApproximation.ApartTail.equivalent numerator.2.1.val).transport
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed)
      numerator.1.property) (congrArg CoherentNamed.name numerator.2.2.1.property).symm
  exact ⟨⟨coefficient, rfl⟩, ⟨factor, rfl⟩, cleared.trans (horner.trans hSame)⟩

/-- The same prepared Y name keeps its original query's exact source-box bound. -/
private theorem denominator_centerBound (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained)
    (denominator : MixedDenominator inputs payment) :
    denominator.2.1.val.name.process.centerBound = payment.radiusSq := by
  have inputBound : inputs.output.centerBound = payment.radiusSq :=
    (congrArg GeometricApproximation.centerBound inputs.2.2.property).trans
      ((congrArg GeometricApproximation.centerBound query.geometric_eq).trans payment.1.property.symm)
  exact (congrArg (fun name : CoherentNamed => name.name.process.centerBound)
    denominator.2.1.property).trans (denominator.1.val.value_centerBound.trans inputBound)

/-- Pay the original full coefficient sampler and retain its original comparison floor and first reading. -/
private def prepareMixedCoefficient (inputs : MixedInputs (rows := rows) query) (payment : MixedPayment retained)
    (denominator : MixedDenominator inputs payment) (numerator : MixedNumerator inputs payment) :
    MixedCoefficient inputs payment denominator numerator := by
  let names := prepareMixedNames inputs payment denominator numerator
  let first := GeometricApproximation.ofNamed names.1.val.name
  let second := GeometricApproximation.ofNamed names.2.1.val.name
  let product := first.mul second
  let reference := GeometricApproximation.ofNamed numerator.2.2.1.val.name
  let streams : CoefficientStreams names.1.val names.2.1.val numerator.2.2.1.val :=
    ⟨⟨first, rfl⟩, ⟨second, rfl⟩, ⟨product, rfl⟩, ⟨reference, rfl⟩⟩
  let tails := prepareCoefficientTails names.1.val names.2.1.val numerator.2.2.1.val
    numerator.2.2.2.val names.2.2 streams
  have factorBound : second.centerBound = 2 * (1 + payment.radiusSq ^ (degree.value - 1)) := by
    change 2 * (1 + names.2.1.val.name.process.centerBound) = _
    exact congrArg (fun bound : Fraction.Rational => 2 * (1 + bound))
      ((congrArg (fun name : CoherentNamed => name.name.process.centerBound) names.2.1.property).trans
        ((Power.namedPower_centerBound denominator.2.1.val (degree.value - 1)).trans
          (congrArg (fun bound : Fraction.Rational => bound ^ (degree.value - 1))
            (denominator_centerBound inputs payment denominator))))
  have numeratorBound : numerator.2.2.2.val.certificate.lowerSq = sampled.apartTail.2.lowerSq / 4 / 8 :=
    numerator.2.2.2.property.trans
      (congrArg (fun bound : Fraction.Rational => bound / 8) numerator.2.1.property.2)
  have lowerEq : tails.2.val.2.lowerSq = payment.lower :=
    tails.2.property.2.trans
      ((congrArg₂ (fun lower upper : Fraction.Rational => lower / (1 + upper))
        (tails.1.property.trans (congrArg (fun bound : Fraction.Rational => bound / 4) numeratorBound))
        factorBound).trans payment.2.2.property.1.symm)
  let reading := first.sample tails.2.val.1
  have readingLower : payment.lower ≤ normSq reading := by
    have bounded := (first.tail tails.2.val.1).sample_lower tails.2.val.2 0
    have atFloor : max tails.2.val.1 0 = tails.2.val.1 :=
      (Data.Nat.Order.max_eq_natMax _ _).trans (Data.Nat.Order.max_zero _)
    exact lowerEq.symm.trans_le (bounded.trans_eq (congrArg (fun index => normSq (first.sample index)) atFloor))
  exact ⟨names, streams, tails, ⟨reading, rfl, readingLower, lowerEq⟩⟩

/-- Prepare the same query's full original mixed coefficient on the saved positive-area square.

The supplied row cache is read to construct H_x once. The query's original
Y program is read once; the already paid region request certifies its own
tail. The H_x tail uses the same saved square and numerator payment, then
original named clearing pays one actual mixed-sampler comparison before
one coefficient reading. The comparison floor may depend on this query.
-/
def prepareMixed (mesh : Mesh budget) (coordinates : Coordinates mesh)
    (rows : curve.RowPolynomials coefficients) (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    {value : Value prepared polynomial sampled}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (retained : SpatialNeighborhood prepared polynomial sampled value start cap)
    (payment : MixedPayment retained) (polynomial_eq : polynomial = prepared.polynomial)
    (inside : retained.neighborhood.box.Contains (query.input.sample 0)) : MixedAt (rows := rows) query payment := by
  let point := query.input.sample 0
  let H := curve.clearedPolynomial coefficients rows point
  let output := query.geometric
  let inputs : MixedInputs (rows := rows) query := ⟨⟨point, rfl⟩, ⟨H, rfl⟩, ⟨output, rfl⟩⟩
  let denominator := prepareMixedDenominator inputs payment
  let numerator := prepareMixedNumerator inputs payment polynomial_eq inside
  let coefficient := prepareMixedCoefficient inputs payment denominator numerator
  exact ⟨inputs, denominator, numerator, coefficient⟩

namespace MixedCoefficient

variable {inputs : MixedInputs (rows := rows) query} {payment : MixedPayment retained}
  {denominator : MixedDenominator inputs payment} {numerator : MixedNumerator inputs payment}

/-- Read the same two original arithmetic names and their retained clearing comparison. -/
@[expose] def names (coefficient : MixedCoefficient inputs payment denominator numerator) := coefficient.1

/-- Read the same original canonical samplers without preparing names or streams again. -/
@[expose] def streams (coefficient : MixedCoefficient inputs payment denominator numerator) := coefficient.2.1

/-- Read the same product comparison and its original left-factor tail. -/
@[expose] def tails (coefficient : MixedCoefficient inputs payment denominator numerator) := coefficient.2.2.1

/-- Read the same single coefficient observation saved after the comparison payment. -/
@[expose] def reading (coefficient : MixedCoefficient inputs payment denominator numerator) : Canonical :=
  coefficient.2.2.2.val

end MixedCoefficient

namespace MixedAt

variable {payment : MixedPayment retained}

/-- Read the same actual full mixed name, with every original coefficient and denominator occurrence. -/
@[expose] def coefficient (mixed : MixedAt (rows := rows) query payment) : CoherentNamed :=
  mixed.preparation.names.1.val

/-- Read the same paid coefficient tail without repeating its operational comparison. -/
@[expose] def tail (mixed : MixedAt (rows := rows) query payment) := mixed.preparation.tails.2.val

/-- Read the same single coefficient observation made after its original comparison floor. -/
@[expose] def reading (mixed : MixedAt (rows := rows) query payment) : Canonical := mixed.preparation.reading

/-- Every later canonical sample of the original full mixed name satisfies the same positive quadrance bound. -/
theorem sampled_lower (mixed : MixedAt (rows := rows) query payment) (index : Nat) :
    payment.lower ≤ normSq ((Name.Sampling.approximation mixed.coefficient.name).sample
      (max mixed.tail.1 index)) := by
  have lower := (mixed.preparation.streams.first.val.tail mixed.tail.1).sample_lower mixed.tail.2 index
  have same := CoefficientStreams.first_sample mixed.preparation.streams (max mixed.tail.1 index)
  exact mixed.preparation.2.2.2.property.2.2.symm.trans_le (lower.trans_eq (congrArg normSq same))

/-- The single stored original mixed reading meets that same cached uniform positive floor. -/
theorem reading_lower (mixed : MixedAt (rows := rows) query payment) : payment.lower ≤ normSq mixed.reading :=
  mixed.preparation.2.2.2.property.2.1

end MixedAt

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation.SpatialNeighborhood
