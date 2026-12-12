module

public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.Protected
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint
import Purelib.Algebra.FiniteSum.Fin

/-! # Paid triangles on the protected ordinary probe footprints -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (preparePositiveTriangle)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Mesh.Coordinates (ProbeQueries QueryAt firstRow)
open Mesh.Coordinates.QueryAt (BoundaryPreparation)
open FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive (LeafTriangle)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {cap : Rational}

section

variable (rows : curve.RowPolynomials coefficients)
  (probes : ProbeQueries mesh coordinates curve.differentialDimension) (probe : Fin curve.differentialDimension)
  (sheet : Fin degree.value) (footprint : probes.Footprint cap probe sheet)
  {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
  {anchor : QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩ outer inner outerUnit innerUnit}
  {current start : Nat} (retained : BoundaryPreparation anchor current start)
  {tolerance : Rational} (payment : retained.RefinementBudget tolerance)
  (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)

/-- Prepare the original positive triangle from a fixed probe footprint and the same paid whole-leaf model.

The supplied center and mixed reading are the saved observations at
the original query and stage. The boundary primitive pays their error,
and restriction to the original footprint keeps its exact polynomial.
The triangle builder uses those retained values directly.
-/
public def prepareProtectedProbeTriangle
    (index : Nat) (mixed : rows.BoundaryPrimitive retained index) (indexLater : payment.refinement.stage ≤ index)
    (stage : Nat) (later : payment.clock.stage ≤ stage)
    (within : footprint.2.val.Refines retained.aligned.domain.2.val)
    (point reading : Canonical) (pointRead : point = (probes.get probe sheet).input.sample 0)
    (readingRead : reading = rows.ordinaryProbeReciprocalReading probes probe sheet stage)
    (epsilon lower : Rational) (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1)
    (centerPaid : bounds.2.2.val * tolerance ≤ epsilon ^ 2 / 2)
    (readingLower : lower ≤ normSq reading) (energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4) :
    LeafTriangle mixed.primitive footprint.2.val point footprint.1.val epsilon reading := by
  let query := probes.get probe sheet
  have included : retained.aligned.domain.2.val.Contains (query.input.sample 0) :=
    within.contains footprint.2.property.2.2.1
  have valuesRead := congrArg₂ (fun base value => normSq (mixed.polynomial.eval base - value)) pointRead readingRead
  have close : normSq (mixed.polynomial.eval point - reading) ≤ epsilon ^ 2 / 2 :=
    valuesRead.trans_le ((BoundaryPrimitive.mixed_reading_error_le retained payment bounds query included index mixed
      indexLater stage later).trans centerPaid)
  have boxRead := footprint.2.property.1.trans (congrArg
    (fun base => Box.Square.Centered.Affine.centeredSquare base footprint.1.val footprint.1.property.2.1.le)
    pointRead.symm)
  let restricted := mixed.primitive.onBox footprint.2.val
  let triangle := preparePositiveTriangle restricted point footprint.1.val footprint.1.property.2.1
    boxRead reading lower epsilon epsilonPositive epsilonUnit close readingLower energyPaid
  exact ⟨⟨restricted, mixed.primitive.onBox_value footprint.2.val, within⟩, triangle⟩

end

/-- Closed statement that a prepared protected triangle retains the literal box restriction of its primitive. -/
@[expose] public def PrepareProtectedProbeTrianglePrimitiveStatement : Prop :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
    {cap : Rational} (rows : curve.RowPolynomials coefficients)
    (probes : ProbeQueries mesh coordinates curve.differentialDimension) (probe : Fin curve.differentialDimension)
    (sheet : Fin degree.value) (footprint : probes.Footprint cap probe sheet)
    {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {anchor : QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩ outer inner outerUnit innerUnit}
    {current start : Nat} (retained : BoundaryPreparation anchor current start)
    {tolerance : Rational} (payment : retained.RefinementBudget tolerance)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    (index : Nat) (mixed : rows.BoundaryPrimitive retained index) (indexLater : payment.refinement.stage ≤ index)
    (stage : Nat) (later : payment.clock.stage ≤ stage)
    (within : footprint.2.val.Refines retained.aligned.domain.2.val)
    (point reading : Canonical) (pointRead : point = (probes.get probe sheet).input.sample 0)
    (readingRead : reading = rows.ordinaryProbeReciprocalReading probes probe sheet stage)
    (epsilon lower : Rational) (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1)
    (centerPaid : bounds.2.2.val * tolerance ≤ epsilon ^ 2 / 2)
    (readingLower : lower ≤ normSq reading) (energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4),
    (prepareProtectedProbeTriangle rows probes probe sheet footprint retained payment bounds
      index mixed indexLater stage later within point reading pointRead readingRead epsilon lower
      epsilonPositive epsilonUnit centerPaid readingLower energyPaid).1.val =
      mixed.primitive.onBox footprint.2.val

/-- The prepared protected triangle retains the literal box restriction of its supplied primitive. -/
public theorem prepareProtectedProbeTriangle_primitive : PrepareProtectedProbeTrianglePrimitiveStatement := by
  intro _degree _DegreeShape _curve _coefficients _baseAmbient _cell _clearance _budget _mesh _coordinates _cap
    _rows _probes _probe _sheet _footprint _outer _inner _outerUnit _innerUnit _anchor _current _start _retained
    _tolerance _payment _bounds _index _mixed _indexLater _stage _later _within _point _reading _pointRead
    _readingRead _epsilon _lower _epsilonPositive _epsilonUnit _centerPaid _readingLower _energyPaid
  rfl

variable {probes : ProbeQueries mesh coordinates curve.differentialDimension}
  {probe : Fin curve.differentialDimension} {sheet : Fin degree.value}

/-- The original native descendants recover the entire positive area of a fixed probe triangle.

Every point in the retained probe square stays in the actual first leaf.
The general saved triangle clipping law then sums the original signed
weights over the same ordered descendant leaves.
-/
public theorem protectedProbeTriangle_descendant_area (footprint : probes.Footprint cap probe sheet)
    {polynomial : CoefficientPolynomial} {whole : Box} {primitive : DensePrimitive polynomial whole}
    {point reading : Canonical} (pointRead : point = (probes.get probe sheet).input.sample 0)
    {epsilon : Rational} (triangle : LeafTriangle primitive footprint.2.val point footprint.1.val epsilon reading)
    (epsilonPositive : 0 < epsilon) {fineBudget : Region.Budget cell clearance degree}
    (fine : Mesh fineBudget) (extra : Nat) (depthRead : fineBudget.depth = budget.depth + extra)
    (clipped : triangle.2.DescendantFootprint mesh fine extra depthRead
      (Fin.cast coordinates.count_eq (firstRow mesh coordinates))) :
    sumFin clipped.weight = triangle.2.step ^ 2 / 2 ∧ 0 < sumFin clipped.weight := by
  have boxRead := footprint.2.property.1.trans (congrArg
    (fun base => Box.Square.Centered.Affine.centeredSquare base footprint.1.val footprint.1.property.2.1.le)
    pointRead.symm)
  exact triangle.2.descendantFootprint_area mesh fine extra depthRead _ clipped footprint.1.property.2.1
    epsilonPositive boxRead (fun _ inside => footprint.inside_leaf inside)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
