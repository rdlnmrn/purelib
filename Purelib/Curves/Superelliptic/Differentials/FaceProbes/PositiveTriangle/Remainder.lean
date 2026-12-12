module

public import Purelib.Curves.Superelliptic.Differentials.FaceProbes.PositiveTriangle
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Remainder

/-! # The original protected triangle's literal local Taylor remainder -/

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

set_option cleanup.letToHave false in
/-- Closed statement that the protected triangle reads the literal local Horner coefficient of its primitive. -/
@[expose] public def PrepareProtectedProbeTriangleRemainderBoundEqStatement : Prop :=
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
    let triangle := prepareProtectedProbeTriangle rows probes probe sheet footprint retained payment bounds
      index mixed indexLater stage later within point reading pointRead readingRead epsilon lower
      epsilonPositive epsilonUnit centerPaid readingLower energyPaid
    triangle.1.val.remainderBound =
      Dense.Gaussian.Bounds.Box.Taylor.denseTaylorRemainderBound mixed.primitive.value footprint.2.val

set_option cleanup.letToHave false in
/-- The original protected triangle reads the literal local Horner coefficient of its supplied saved primitive.

The scalar law applies to the original supplied mixed value and to the
same target footprint, keeping the existing restriction unmodified.
-/
public theorem prepareProtectedProbeTriangle_remainderBound_eq :
    PrepareProtectedProbeTriangleRemainderBoundEqStatement := by
  intro degree DegreeShape curve coefficients baseAmbient cell clearance budget mesh coordinates cap
    rows probes probe sheet footprint outer inner outerUnit innerUnit anchor current start retained
    tolerance payment bounds index mixed indexLater stage later within point reading pointRead
    readingRead epsilon lower epsilonPositive epsilonUnit centerPaid readingLower energyPaid _triangle
  exact congrArg DensePrimitive.remainderBound (prepareProtectedProbeTriangle_primitive rows probes probe sheet
    footprint retained payment bounds index mixed indexLater stage later within point reading pointRead
    readingRead epsilon lower epsilonPositive epsilonUnit centerPaid readingLower energyPaid)

set_option cleanup.letToHave false in
/-- Closed statement that the protected triangle carries the uniform Horner ceiling of its local primitive. -/
@[expose] public def PrepareProtectedProbeTriangleRemainderBoundLeStatement : Prop :=
  ∀ {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
    {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
    {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
    {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
    {cap : Rational} (rows : curve.RowPolynomials coefficients)
    (_bounded : ∀ coordinate, normSq (coefficients coordinate) ≤ 2)
    (probes : ProbeQueries mesh coordinates curve.differentialDimension) (probe : Fin curve.differentialDimension)
    (sheet : Fin degree.value) (footprint : probes.Footprint cap probe sheet)
    {outer inner : Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    {anchor : QueryAt budget mesh coordinates ⟨firstRow mesh coordinates, sheet, 0⟩ outer inner outerUnit innerUnit}
    {current start : Nat} (retained : BoundaryPreparation anchor current start)
    {tolerance : Rational} (payment : retained.RefinementBudget tolerance)
    (bounds : rows.PrimitivePayment retained.aligned.domain.2.val retained.region.bound)
    (index : Nat) (indexLater : payment.refinement.stage ≤ index)
    (stage : Nat) (later : payment.clock.stage ≤ stage)
    (within : footprint.2.val.Refines retained.aligned.domain.2.val)
    (point reading : Canonical) (pointRead : point = (probes.get probe sheet).input.sample 0)
    (readingRead : reading = rows.ordinaryProbeReciprocalReading probes probe sheet stage)
    (epsilon lower : Rational) (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1)
    (centerPaid : bounds.2.2.val * tolerance ≤ epsilon ^ 2 / 2)
    (readingLower : lower ≤ normSq reading) (energyPaid : epsilon * (2 * normSq reading + 3) < lower / 4),
    let mixed := rows.prepareBoundaryPrimitive retained index
    let triangle := prepareProtectedProbeTriangle rows probes probe sheet footprint retained payment bounds
      index mixed indexLater stage later within point reading pointRead readingRead epsilon lower
      epsilonPositive epsilonUnit centerPaid readingLower energyPaid
    triangle.1.val.remainderBound ≤ boundaryPrimitiveRemainderBound retained index footprint.2.val

set_option cleanup.letToHave false in
/-- The actual original protected triangle carries the uniform Horner ceiling of its original local primitive.

The same retained Model index and footprint determine the ceiling for
every normalized coefficient vector. The original triangle factory
keeps the literal antiderivative and recomputes its existing box bound.
-/
public theorem prepareProtectedProbeTriangle_remainderBound_le :
    PrepareProtectedProbeTriangleRemainderBoundLeStatement := by
  intro degree DegreeShape curve coefficients baseAmbient cell clearance budget mesh coordinates cap
    rows bounded probes probe sheet footprint outer inner outerUnit innerUnit anchor current start retained
    tolerance payment bounds index indexLater stage later within point reading pointRead readingRead
    epsilon lower epsilonPositive epsilonUnit centerPaid readingLower energyPaid mixed _triangle
  have primitiveEq := prepareProtectedProbeTriangle_primitive rows probes probe sheet footprint retained payment bounds
    index mixed indexLater stage later within point reading pointRead readingRead epsilon lower epsilonPositive
    epsilonUnit centerPaid readingLower energyPaid
  exact (congrArg DensePrimitive.remainderBound primitiveEq).trans_le
    (prepareBoundaryPrimitive_remainderBound_le rows bounded retained index footprint.2.val)

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
