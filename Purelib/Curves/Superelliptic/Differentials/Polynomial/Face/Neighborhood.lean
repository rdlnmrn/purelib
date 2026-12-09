module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.Value
public import Purelib.Geometry.Rational.Affine.Triangle.Interior.Box
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Bridge
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Product
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Apart.Sampling
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Faces.Coordinates
import Purelib.Geometry.Rational.Box.Gaussian.Corners
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Nat.Order

open Purelib.Geometry.Rational.Affine

/-!
# A quantitative mixed value and positive box at the same actual face

The original ordered mixed coefficient sum and same Y power retain their
own names. Their canonical sample product is paid against the same stored
nonvanishing H name; original factor separation gives an explicit positive
lower bound on the mixed sum's original canonical tail. The physical sheet
selects its actual mesh face, in which one proper square is constructed.
A spatially uniform coefficient-density estimate is not assumed or claimed.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {polynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared polynomial current}

set_option genInjectivity false in
/-- Actual canonical mixed/factor/reference streams and their same-index sample product. -/
structure CoefficientStreams (coefficient factor reference : CoherentNamed) : Type where
  /-- The canonical geometric stream for the full mixed coefficient name. -/
  first : {value : GeometricApproximation // value = GeometricApproximation.ofNamed coefficient.name}
  /-- The canonical geometric stream for the common sheet-power factor name. -/
  second : {value : GeometricApproximation // value = GeometricApproximation.ofNamed factor.name}
  /-- The same-index sample product of the coefficient and factor streams. -/
  product : {value : GeometricApproximation // value = first.val.mul second.val}
  /-- The canonical geometric stream for the nonvanishing reference name. -/
  referenceStream : {value : GeometricApproximation // value = GeometricApproximation.ofNamed reference.name}

namespace CoefficientStreams

variable {coefficient factor reference : CoherentNamed}

/-- The retained sample-product stream multiplies the same original operand readings at one index. -/
private theorem product_sample (streams : CoefficientStreams coefficient factor reference) (index : Nat) :
    streams.product.val.sample index = streams.first.val.sample index * streams.second.val.sample index :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) streams.product.property).trans
    (GeometricApproximation.mul_sample streams.first.val streams.second.val index)

/-- The stored canonical coefficient stream reads the identical original mixed name. -/
theorem first_sample (streams : CoefficientStreams coefficient factor reference) (index : Nat) :
    streams.first.val.sample index = (Name.Sampling.approximation coefficient.name).sample index :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) streams.first.property).trans
    (GeometricApproximation.ofNamed_sample coefficient.name index)

/-- The stored canonical factor stream reads the identical original common sheet power. -/
private theorem second_sample (streams : CoefficientStreams coefficient factor reference) (index : Nat) :
    streams.second.val.sample index = (Name.Sampling.approximation factor.name).sample index :=
  (congrArg (fun stream : GeometricApproximation => stream.sample index) streams.second.property).trans
    (GeometricApproximation.ofNamed_sample factor.name index)

end CoefficientStreams

/-- The original paid product tail and the same original coefficient tail with its exact factor lower bound. -/
@[expose] def CoefficientTails {coefficient factor reference : CoherentNamed}
    (streams : CoefficientStreams coefficient factor reference) (referenceApart : Named.Apart reference.name) : Type :=
  (product : {tail : GeometricApproximation.ApartTail streams.product.val //
    tail.2.lowerSq = referenceApart.certificate.lowerSq / 4}) ×
    {first : GeometricApproximation.ApartTail streams.first.val //
      first.1 = product.val.1 ∧ first.2.lowerSq = product.val.2.lowerSq / (1 + streams.second.val.centerBound)}

set_option genInjectivity false in
/-- Retain the original full mixed sum, its same common sheet power, actual streams, paid tails and one saved reading.

The coefficient is the unchanged ordered sum. No termwise norm sum replaces
its norm, so all cross terms remain part of the actual coefficient sampler.
-/
structure CoefficientPreparation (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (value : Value prepared polynomial sampled) : Type 1 where
  /-- The full ordered mixed coefficient name with its exact readback. -/
  coefficientData : {name : CoherentNamed //
    name = curve.coefficientCombination (fun index => CoherentNamed.Coherence.exact (coefficients index))
      (CoherentNamed.Coherence.exact prepared.point) value.denominator.value value.denominator.apart}
  /-- The common denominator sheet-power name with its exact readback. -/
  factorData : {name : CoherentNamed // name = Power.namedPower value.denominator.value (degree.value - 1)}
  /-- The retained original canonical coefficient, factor, product and reference streams. -/
  streams : CoefficientStreams coefficientData.val factorData.val value.numerator.value
  /-- The paid original product and coefficient apartness tails. -/
  tails : CoefficientTails streams value.numerator.apart
  /-- The single coefficient reading observed at the paid tail floor with its lower bound. -/
  readingData : {reading : Canonical // reading = streams.first.val.sample tails.2.val.1 ∧
    tails.2.val.2.lowerSq ≤ normSq reading}

/-- Pay the same actual coefficient/factor sample product against its supplied nonvanishing reference name.

Both operand names, the reference, original operational comparison and
canonical streams are actual retained values. The one product comparison
and original factor separation determine the coefficient tail without
replacing either operand or identifying independent quotient readings.
-/
def prepareCoefficientTails (coefficient factor reference : CoherentNamed)
    (referenceApart : Named.Apart reference.name)
    (comparison : NamedEquivalent (CoherentNamed.mul coefficient factor).name reference.name)
    (streams : CoefficientStreams coefficient factor reference) : CoefficientTails streams referenceApart := by
  let canonical := Sequence.Arithmetic.Product.sampledProductApproximation coefficient.name factor.name
  have samples : ∀ index, canonical.sample index = streams.product.val.sample index := by
    intro index
    exact (Sequence.Arithmetic.Product.sampledProductApproximation_sample coefficient.name factor.name
      index).trans ((congrArg₂ (fun first second : Canonical => first * second)
        (streams.first_sample index).symm (streams.second_sample index).symm).trans
          (streams.product_sample index).symm)
  let pointwise := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq canonical streams.product.val.toApproximation samples)
  let bridge := (Bridge.coherentMul_toNamed coefficient factor).trans pointwise
  let referenceBridge := (GeometricApproximation.ofNamed_equivalent reference.name).transport
    (congrArg (fun stream : GeometricApproximation => stream.toApproximation.toNamed)
      streams.referenceStream.property).symm rfl
  let identity := bridge.symm.trans (comparison.trans referenceBridge.symm)
  let equivalent := GeometricApproximation.equivalent_of_named streams.product.val streams.referenceStream.val identity
  have referenceLower : ∀ index, referenceApart.certificate.lowerSq ≤
      normSq (streams.referenceStream.val.sample index) := by
    intro index
    have same := (congrArg (fun stream : GeometricApproximation => stream.sample index)
      streams.referenceStream.property).trans (GeometricApproximation.ofNamed_sample reference.name index)
    exact (Name.Apart.Sampling.sampled_lower reference referenceApart index).trans_eq
      (congrArg normSq same).symm
  let referencePossible := streams.referenceStream.val.possibleApart referenceApart.certificate.lowerSq
    referenceApart.certificate.positive referenceLower
  let productTail := GeometricApproximation.ApartTail.ofEquivalent streams.product.val streams.referenceStream.val
    referencePossible equivalent
  let firstTail := GeometricApproximation.ApartTail.leftFactor streams.first.val streams.second.val streams.product.val
    streams.product_sample productTail
  exact ⟨⟨productTail,
    GeometricApproximation.ApartTail.ofEquivalent_lowerSq streams.product.val streams.referenceStream.val
      referencePossible equivalent⟩, ⟨firstTail,
    GeometricApproximation.ApartTail.leftFactor_floor streams.first.val streams.second.val streams.product.val
      streams.product_sample productTail,
    GeometricApproximation.ApartTail.leftFactor_lowerSq streams.first.val streams.second.val streams.product.val
      streams.product_sample productTail⟩⟩

/-- Construct an explicit positive all-later bound on the same original full mixed coefficient sampler.

The original sum and common Y power are built once from the retained
point and Y name. Only their original canonical samplers are wrapped;
one paid product comparison and original factor separation determine the
actual coefficient floor before its one retained reading is observed.
-/
def prepareCoefficient (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (value : Value prepared polynomial sampled) : CoefficientPreparation prepared polynomial sampled value := by
  let coefficient := curve.coefficientCombination (fun index => CoherentNamed.Coherence.exact (coefficients index))
    (CoherentNamed.Coherence.exact prepared.point) value.denominator.value value.denominator.apart
  let factor := Power.namedPower value.denominator.value (degree.value - 1)
  let first := GeometricApproximation.ofNamed coefficient.name
  let second := GeometricApproximation.ofNamed factor.name
  let product := first.mul second
  let reference := GeometricApproximation.ofNamed value.numerator.value.name
  let streams : CoefficientStreams coefficient factor value.numerator.value :=
    ⟨⟨first, rfl⟩, ⟨second, rfl⟩, ⟨product, rfl⟩, ⟨reference, rfl⟩⟩
  let tails := prepareCoefficientTails coefficient factor value.numerator.value value.numerator.apart
    value.comparison streams
  let reading := first.sample tails.2.val.1
  have lower : tails.2.val.2.lowerSq ≤ normSq reading := by
    have bounded := (first.tail tails.2.val.1).sample_lower tails.2.val.2 0
    have atFloor : max tails.2.val.1 0 = tails.2.val.1 :=
      (Data.Nat.Order.max_eq_natMax _ _).trans (Data.Nat.Order.max_zero _)
    exact bounded.trans_eq (congrArg (fun index => normSq (first.sample index)) atFloor)
  exact ⟨⟨coefficient, rfl⟩, ⟨factor, rfl⟩, streams, tails, ⟨reading, rfl, lower⟩⟩

namespace CoefficientPreparation

variable {value : Value prepared polynomial sampled}

/-- Read the identical original full mixed coefficient name. -/
@[expose] def coefficient (retained : CoefficientPreparation prepared polynomial sampled value) : CoherentNamed :=
  retained.coefficientData.val

/-- Read the actual common finite floor for the original coefficient sampler's positive lower bound. -/
@[expose] def floor (retained : CoefficientPreparation prepared polynomial sampled value) : Nat :=
  retained.tails.2.val.1

/-- Read the computed positive lower quadrance on the original coefficient's canonical tail. -/
@[expose] def lower (retained : CoefficientPreparation prepared polynomial sampled value) : Fraction.Rational :=
  retained.tails.2.val.2.lowerSq

/-- The lower quadrance is the same H-name lower quadrance divided by the product and original factor bounds. -/
theorem lower_eq (retained : CoefficientPreparation prepared polynomial sampled value) :
    retained.lower = value.numerator.apart.certificate.lowerSq / 4 / (1 + retained.streams.second.val.centerBound) :=
  retained.tails.2.property.2.trans (congrArg
    (fun bound => bound / (1 + retained.streams.second.val.centerBound)) retained.tails.1.property)

/-- The actual retained coefficient lower quadrance is strictly positive. -/
theorem lower_positive (retained : CoefficientPreparation prepared polynomial sampled value) : 0 < retained.lower :=
  retained.tails.2.val.2.positive

/-- Read the same single coefficient reading observed after its tail payment. -/
@[expose] def reading (retained : CoefficientPreparation prepared polynomial sampled value) : Canonical :=
  retained.readingData.val

/-- The stored coefficient reading meets that identical original tail's positive lower bound. -/
theorem reading_lower (retained : CoefficientPreparation prepared polynomial sampled value) :
    retained.lower ≤ normSq retained.reading := retained.readingData.property.2

/-- Every later actual canonical reading of the same full mixed name meets the computed positive floor. -/
theorem sampled_lower (retained : CoefficientPreparation prepared polynomial sampled value) (index : Nat)
    (later : retained.floor ≤ index) : retained.lower ≤
      normSq ((Name.Sampling.approximation retained.coefficient.name).sample index) := by
  have bounded := (retained.streams.first.val.tail retained.floor).sample_lower retained.tails.2.val.2 index
  have atIndex : max retained.floor index = index :=
    (Data.Nat.Order.max_eq_natMax _ _).trans (Nat.max_eq_right later)
  exact (bounded.trans_eq (congrArg (fun stage => normSq (retained.streams.first.val.sample stage)) atIndex)).trans_eq
    (congrArg normSq (retained.streams.first_sample index))

end CoefficientPreparation

/-- The quantitative original mixed value and one positive-area square inside its actual selected physical-sheet face.

The original arithmetic and geometric parents remain distinct. The square
carries strict face containment, not a caller-supplied density assertion.
The scalar cap is a radius request and can later be paid by a uniform
coefficient-variation bound without changing the retained face or sheet.
-/
@[expose] def Neighborhood (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (value : Value prepared polynomial sampled) (cap : Fraction.Rational) : Type 1 :=
  CoefficientPreparation prepared polynomial sampled value ×
  (indexData : {index : Fin mesh.triangles.length //
    index = Coordinates.encode mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩}) ×
  ((triangleData : {triangle : OrientedTriangle mesh.vertices.count //
    triangle = mesh.triangulation.faces indexData.val}) ×
    Triangle.Interior.BoxPreparation (mesh.vertices.coordinate triangleData.val.first)
      (mesh.vertices.coordinate triangleData.val.second) (mesh.vertices.coordinate triangleData.val.third)
      prepared.point cap)

/-- Retain the same mixed coefficient's positive canonical tail and a proper square inside its actual source face.

All face lookup uses the original arithmetic encoder at the selected sheet.
The original same-point query readback identifies the saved probe with that
face's strict simplex point; no sheet-zero face is substituted for it.
-/
def prepareNeighborhood (prepared : FaceEvaluation rows nonzero budget mesh coordinates)
    (polynomial : CoefficientPolynomial) (sampled : Sampling prepared polynomial current)
    (value : Value prepared polynomial sampled) (cap : Fraction.Rational) (capPositive : 0 < cap) :
    Neighborhood prepared polynomial sampled value cap := by
  let coefficient := prepareCoefficient prepared polynomial sampled value
  let position : Coordinates.FaceIndex coordinates :=
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
  let index := Coordinates.encode mesh coordinates position
  let triangle := mesh.triangulation.faces index
  let first := mesh.vertices.coordinate triangle.first
  let second := mesh.vertices.coordinate triangle.second
  let third := mesh.vertices.coordinate triangle.third
  have orientation : 0 < Affine.Triangle.determinant first second third := by
    have area := mesh.triangle_positive index
    have multiplied := Fraction.Order.Arithmetic.mul_pos_direct area
      (by decide : (0 : Fraction.Rational) < 2)
    have scalar : mesh.vertices.triangleArea triangle * 2 = Affine.Triangle.determinant first second third := by
      change (_ / 2) * 2 = _
      exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
    exact multiplied.trans_eq scalar
  let query := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  let inner := Triangle.Interior.clock prepared.evaluation.parameter
  have inputPoint : prepared.point = Faces.point mesh.vertices (coordinates.leaf mesh position.1).2
      sampled.physicalSheet 0 (1 / 2) inner :=
    (prepared.input_sample sampled.physicalSheet 0).symm.trans (query.input_sample 0)
  have facePoint := congrArg (fun face : OrientedTriangle mesh.vertices.count =>
    Affine.Triangle.point (mesh.vertices.coordinate face.first) (mesh.vertices.coordinate face.second)
      (mesh.vertices.coordinate face.third) (1 / 2) inner) (Coordinates.face_encode mesh coordinates position)
  have pointEq : Affine.line (Triangle.Interior.origin first second third)
      (Triangle.Interior.direction second third) prepared.evaluation.parameter = prepared.point :=
    (Triangle.Interior.point_eq first second third prepared.evaluation.parameter).trans
      (inputPoint.trans facePoint.symm).symm
  have unit := prepared.evaluation.parameter_bounds
  have sides := Triangle.Interior.strict first second third orientation ⟨unit.1, unit.2.le⟩
  have strict : 0 < Affine.Triangle.determinant first second prepared.point ∧
      0 < Affine.Triangle.determinant second third prepared.point ∧
      0 < Affine.Triangle.determinant third first prepared.point :=
    ⟨sides.1.trans_eq (congrArg (Affine.Triangle.determinant first second) pointEq),
      sides.2.1.trans_eq (congrArg (Affine.Triangle.determinant second third) pointEq),
      sides.2.2.trans_eq (congrArg (Affine.Triangle.determinant third first) pointEq)⟩
  let square := Triangle.Interior.prepareBox first second third prepared.point cap capPositive orientation strict
  exact ⟨coefficient, ⟨index, rfl⟩, ⟨⟨triangle, rfl⟩, square⟩⟩

namespace Neighborhood

variable {value : Value prepared polynomial sampled} {cap : Fraction.Rational}

/-- The quantitative full mixed coefficient preparation at the saved face point. -/
@[expose] def coefficient (neighborhood : Neighborhood prepared polynomial sampled value cap) :=
  neighborhood.1

/-- The encoded physical-sheet face index in the original mesh. -/
@[expose] def indexData (neighborhood : Neighborhood prepared polynomial sampled value cap) :=
  neighborhood.2.1

/-- The retained mesh face triangle at the encoded physical-sheet index. -/
@[expose] def triangleData (neighborhood : Neighborhood prepared polynomial sampled value cap) :=
  neighborhood.2.2.1

/-- The rational-square preparation inside the retained physical-sheet face. -/
@[expose] def square (neighborhood : Neighborhood prepared polynomial sampled value cap) :=
  neighborhood.2.2.2

/-- Read the same original actual physical-sheet face index. -/
@[expose] def faceIndex (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    Fin mesh.triangles.length := neighborhood.indexData.val

/-- The selected face index is the original encoder at the original selected physical sheet. -/
theorem faceIndex_eq (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    neighborhood.faceIndex = Coordinates.encode mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ := neighborhood.indexData.property

/-- Read the same actual retained face from the original mesh vector. -/
@[expose] def triangle (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    OrientedTriangle mesh.vertices.count := neighborhood.triangleData.val

/-- The retained triangle is the actual saved mesh face at its unchanged physical-sheet index. -/
theorem triangle_eq (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    neighborhood.triangle = mesh.triangulation.faces neighborhood.faceIndex := neighborhood.triangleData.property

/-- Read the actual retained original rational square. -/
@[expose] def box (neighborhood : Neighborhood prepared polynomial sampled value cap) : Box := neighborhood.square.box

/-- The original retained square has strictly positive side lengths. -/
theorem proper (neighborhood : Neighborhood prepared polynomial sampled value cap) : neighborhood.box.Proper :=
  neighborhood.square.proper

/-- The identical saved face point belongs to the original retained square. -/
theorem point_inside (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    neighborhood.box.Contains prepared.point := neighborhood.square.center_inside

/-- Every point of the retained square belongs to the same actual selected physical-sheet face. -/
theorem contains (neighborhood : Neighborhood prepared polynomial sampled value cap) {point : Canonical}
    (inside : neighborhood.box.Contains point) :
    Affine.Triangle.Contains (mesh.vertices.coordinate neighborhood.triangle.first)
      (mesh.vertices.coordinate neighborhood.triangle.second) (mesh.vertices.coordinate neighborhood.triangle.third)
      point := neighborhood.square.contains inside

/-- Every retained-square point remains in the same original proper leaf of the saved inverse bank. -/
theorem inside_leaf (neighborhood : Neighborhood prepared polynomial sampled value cap) {point : Canonical}
    (inside : neighborhood.box.Contains point) :
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val.Contains point := by
  let position : Coordinates.FaceIndex coordinates :=
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
  have triangleEq := neighborhood.triangle_eq.trans
    ((congrArg mesh.triangulation.faces neighborhood.faceIndex_eq).trans
      (Coordinates.face_encode mesh coordinates position))
  obtain ⟨outer, inner, outerUnit, innerUnit, same⟩ := neighborhood.contains inside
  have pointEq := congrArg (fun face : OrientedTriangle mesh.vertices.count =>
    Affine.Triangle.point (mesh.vertices.coordinate face.first) (mesh.vertices.coordinate face.second)
      (mesh.vertices.coordinate face.third) outer inner) triangleEq
  have included := Faces.point_inside mesh.vertices (coordinates.leaf mesh position.1).2
    sampled.physicalSheet 0 outerUnit innerUnit
  exact (pointEq.symm.trans same) ▸ included

/-- The actual retained square refines the same original leaf, with no new geometric membership search. -/
theorem refines_leaf (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    neighborhood.box.Refines (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val := by
  have lower := neighborhood.inside_leaf (Box.Gaussian.Corners.lowerLeft_inside neighborhood.box)
  have upper := neighborhood.inside_leaf (Box.Gaussian.Corners.upperRight_inside neighborhood.box)
  exact ⟨lower.1, upper.2.1, lower.2.2.1, upper.2.2.2⟩

/-- The same original rational square has strictly positive exact area. -/
theorem area_positive (neighborhood : Neighborhood prepared polynomial sampled value cap) :
    0 < Box.Content.boxContent neighborhood.box := neighborhood.square.area_positive

end Neighborhood

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation
