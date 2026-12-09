module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.InverseModel
public import Purelib.RootIsolation.Power.MeshCoords.InverseModel.Alignment
public import Purelib.Riemann.Normalization.InverseRootComparison.Power
public import Purelib.Riemann.Normalization.InverseModelOverlap
public import Purelib.RootIsolation.Power.MeshCoords.Variation
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Data.Gaussian.Field

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Same-sheet alignment of retained reciprocal-power models

An original temporal payment precedes the same Y anchor observation. The
saved polynomial slope then pays one smaller square using that identical
selection. The original model is restricted without changing its value
or residual caches. Initial alignment concerns the actual same-bank Y
readings, not a root chosen from a small power residual.
-/

public section

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Geometry.Rational
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Rational.Geometric
open Purelib.RootIsolation.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
open Region.Budget.Mesh.Coordinates
open Purelib.Riemann.Normalization
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector NonzeroGaussianVector)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {budget : Region.Budget cell clearance degree} {mesh : Mesh budget} {coordinates : Coordinates mesh}
  {rows : curve.RowPolynomials coefficients} {nonzero : NonzeroGaussianVector coefficients}
  {prepared : FaceEvaluation rows nonzero budget mesh coordinates} {polynomial : CoefficientPolynomial}
  {current : Nat} {sampled : Sampling prepared polynomial current}
  {value : Value prepared polynomial sampled} {cap : Fraction.Rational}

/-- The original energy specialization uses the same actual bank and Y lower payment. -/
@[expose] def AlignmentScalars (_neighborhood : Neighborhood prepared polynomial sampled value cap)
    (start : Nat) : Type :=
  QueryAt.AlignmentScalars coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ value.denominator.preparation start

namespace AlignmentScalars

variable {neighborhood : Neighborhood prepared polynomial sampled value cap} {start : Nat}

/-- Read the actual retained inverse degree. -/
@[expose] def inverse (scalars : AlignmentScalars neighborhood start) : Canonical := scalars.inverseData.val

/-- Read the same finite mismatch table. -/
@[expose] def mismatch (scalars : AlignmentScalars neighborhood start) : CoefficientPolynomial :=
  scalars.mismatchData.val

/-- Read the original finite Taylor coefficient once. -/
@[expose] def coefficient (scalars : AlignmentScalars neighborhood start) : Fraction.Rational :=
  scalars.coefficientData.val

/-- Read the common unit and Taylor mismatch allowance. -/
@[expose] def allowance (scalars : AlignmentScalars neighborhood start) : Fraction.Rational :=
  scalars.allowanceData.val

/-- Read the same original inverse certificate's margin. -/
@[expose] def margin (scalars : AlignmentScalars neighborhood start) : Fraction.Rational := scalars.marginData.val

/-- Read the requested same-Y quadrance difference. -/
@[expose] def tolerance (scalars : AlignmentScalars neighborhood start) : Fraction.Rational :=
  scalars.toleranceData.val

/-- Read the original finite temporal request, with its actual stopping stage. -/
@[expose] def selection (scalars : AlignmentScalars neighborhood start) :
    Search.Selection 1 start (scalars.tolerance * scalars.margin / 64) :=
  QueryAt.AlignmentScalars.selection scalars

/-- The mismatch allowance is strictly positive. -/
theorem allowance_positive (scalars : AlignmentScalars neighborhood start) : 0 < scalars.allowance :=
  scalars.allowanceData.property.2

/-- The same allowance pays both the unit box and original Taylor ratio. -/
theorem allowance_bounds (scalars : AlignmentScalars neighborhood start) :
    scalars.allowance ≤ 1 ∧ scalars.allowance ≤ 1 / (8 * scalars.coefficient) := by
  rw [show scalars.allowance = min 1 (1 / (8 * scalars.coefficient)) from scalars.allowanceData.property.1]
  exact ⟨Basic.min_le_left _ _, Basic.min_le_right _ _⟩

end AlignmentScalars

/-- The original energy domain specializes the same retained seed and spatial payment. -/
@[expose] def AlignmentDomain {neighborhood : Neighborhood prepared polynomial sampled value cap} {start : Nat}
    (scalars : AlignmentScalars neighborhood start)
    (seed : InversePreparation neighborhood scalars.selection.stage)
    (variation : QueryAt.VariationPayment seed.scalars.slopeData.val scalars.margin scalars.tolerance start
      neighborhood.square.radius) : Type :=
  QueryAt.AlignmentDomain prepared.point neighborhood.box neighborhood.square.radius scalars seed variation

/-- The original energy preparation retains the same five actual aligned fields. -/
@[expose] def AlignedInversePreparation (neighborhood : Neighborhood prepared polynomial sampled value cap)
    (start : Nat) : Type :=
  QueryAt.AlignedInversePreparation (slopeBox :=
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val) coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩
    prepared.point neighborhood.box neighborhood.square.radius value.denominator.preparation start

/-- Retain the original energy alignment search, same seed and one shared restriction branch in their original order. -/
def prepareAlignedInverseModel (neighborhood : Neighborhood prepared polynomial sampled value cap)
    (start : Nat) : AlignedInversePreparation neighborhood start := by
  let scalars := QueryAt.prepareAlignmentScalars coordinates
    ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ value.denominator.preparation start
  let seed := prepareInverseModel neighborhood scalars.selection.stage
  exact QueryAt.AlignedInversePreparation.ofSeed scalars seed neighborhood.square.radius_bounds.1

namespace AlignedInversePreparation

variable {neighborhood : Neighborhood prepared polynomial sampled value cap} {start : Nat}

/-- Read the original retained finite alignment payments. -/
@[expose] def scalars (retained : AlignedInversePreparation neighborhood start) : AlignmentScalars neighborhood start :=
  QueryAt.AlignedInversePreparation.scalars retained

/-- Read the same original once-observed seed and its actual anchor and inverse. -/
@[expose] def seed (retained : AlignedInversePreparation neighborhood start) :
    InversePreparation neighborhood retained.scalars.selection.stage :=
  QueryAt.AlignedInversePreparation.seed retained

/-- Read the same original spatial payment holding its already-completed temporal selection. -/
@[expose] def variation (retained : AlignedInversePreparation neighborhood start) :
    QueryAt.VariationPayment retained.seed.scalars.slopeData.val retained.scalars.margin
      retained.scalars.tolerance start neighborhood.square.radius := retained.variationData.val

/-- Read the actual smaller square with its original seed-domain containment. -/
@[expose] def domain (retained : AlignedInversePreparation neighborhood start) :
    AlignmentDomain retained.scalars retained.seed retained.variation :=
  QueryAt.AlignedInversePreparation.domain retained

/-- Read the same restricted original Model without reconstructing its wrapper or polynomial fields. -/
@[expose] def model (retained : AlignedInversePreparation neighborhood start) :
    InverseRootPolynomial.Model curve.polynomial retained.domain.2.val degree :=
  QueryAt.AlignedInversePreparation.model retained

/-- Restriction keeps the original actual seed polynomial exactly. -/
theorem model_value (retained : AlignedInversePreparation neighborhood start) :
    retained.model.value = retained.seed.model.value :=
  QueryAt.AlignedInversePreparation.model_value retained

/-- The original same-energy-query alignment is the actual-query bound at its unchanged center and bank. -/
theorem initial_mismatch (retained : AlignedInversePreparation neighborhood start)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0)) (stage : Nat)
    (later : retained.scalars.selection.stage ≤ stage) :
    normSq (1 - query.geometric.sample stage * retained.model.value.eval (query.input.sample 0)) ≤
      retained.scalars.allowance / 4 := by
  let center := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  exact QueryAt.AlignedInversePreparation.initial_mismatch retained center
    (prepared.input_sample sampled.physicalSheet 0).symm value.denominator.program_eq
    (fun _point included => neighborhood.inside_leaf included) query inside stage later

/-- The original energy floor specializes the same retained numerical root-noise request. -/
@[expose] def RefinementPayment (retained : AlignedInversePreparation neighborhood start) : Type :=
  QueryAt.AlignedInversePreparation.RefinementPayment clearance.bound retained

/-- Pay the unchanged original energy floor using the shared finite root-noise request constructor. -/
def prepareRefinementPayment (retained : AlignedInversePreparation neighborhood start) :
    RefinementPayment retained :=
  QueryAt.AlignedInversePreparation.prepareRefinementPayment clearance.bound clearance.positive retained

/-- The original energy error theorem specializes the same actual-query refinement bound and original cell floor. -/
theorem refine_reading_error (retained : AlignedInversePreparation neighborhood start)
    (payment : RefinementPayment retained)
    {outer inner : Fraction.Rational} {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : Coordinates.QueryAt budget mesh coordinates
      ⟨Coordinates.firstRow mesh coordinates, sampled.physicalSheet, 0⟩ outer inner outerUnit innerUnit)
    (inside : retained.domain.2.val.Contains (query.input.sample 0))
    (stage : Nat) (later : payment.2.stage ≤ stage) (index : Nat) :
    normSq ((retained.model.refinePower retained.scalars.inverse
        retained.scalars.inverseData.property index).value.eval
      (query.input.sample 0) - (query.geometric.sample stage)⁻¹) ≤
      (quarterRadius (retained.scalars.allowance / 4) index +
        64 * normSq retained.scalars.inverse * (quarterRadius 1 stage / clearance.bound)) /
          normSq (query.geometric.sample stage) := by
  let center := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  let region : Clearance.Box.Region.RegionClearance curve.polynomial neighborhood.box :=
    ⟨clearance.bound, clearance.positive, fun point included =>
      clearance.lower point (budget.leaf_contains
        (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.property
          (neighborhood.inside_leaf included))⟩
  exact QueryAt.AlignedInversePreparation.refine_reading_error retained center
    (prepared.input_sample sampled.physicalSheet 0).symm value.denominator.program_eq
    (fun _point included => neighborhood.inside_leaf included) region payment query inside stage later index

end AlignedInversePreparation

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation
