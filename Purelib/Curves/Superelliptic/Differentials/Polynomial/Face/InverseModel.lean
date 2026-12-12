module

public import Purelib.Curves.Superelliptic.Differentials.Polynomial.Face.Neighborhood
public import Purelib.Roots.Power.MeshCoords.InverseModel
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Geometry.Rational.Box.Square.Centered
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian

/-!
# Reciprocal-power seeds on the same selected physical face

The original selected Y output and its already paid positive tail supply
one later Gaussian anchor. A smaller square in the retained physical face
pays its inverse-power residual with the original polynomial's box slope.
The result is the original finite Model, retaining the actual anchor,
reciprocal and numerical ceiling. Root-branch alignment is separate.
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
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh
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

/-- The original energy specialization retains the same scalar cache and default search schedule. -/
@[expose] def InverseScalars (_neighborhood : Neighborhood prepared polynomial sampled value cap)
    (start : Nat) : Type :=
  Coordinates.QueryAt.InverseScalars curve.polynomial degree
    (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val value.denominator.preparation start

/-- The original energy specialization retains its same centered source box and seedRadius payment. -/
@[expose] def InverseDomain (neighborhood : Neighborhood prepared polynomial sampled value cap)
    {start : Nat} (scalars : InverseScalars neighborhood start) : Type :=
  Coordinates.QueryAt.InverseDomain prepared.point neighborhood.box neighborhood.square.radius scalars

/-- The original five-field preparation specializes the same actual-query inverse producer. -/
@[expose] def InversePreparation (neighborhood : Neighborhood prepared polynomial sampled value cap)
    (start : Nat) : Type :=
  Coordinates.QueryAt.InversePreparation (polynomial := curve.polynomial) (degree := degree)
    (slopeBox := (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val)
    prepared.point neighborhood.box neighborhood.square.radius value.denominator.preparation start

/-- Prepare the original energy seed using its actual saved query, old domain and old leaf slope.

The original square, radius, polynomial slope, selected Y output and
ValuePreparation are passed as values. The shared original branch retains
the same max/start search, one anchor, reciprocal and Model.ofSeedPower.
No unit-square slope or boundary-domain construction replaces the old data.
-/
def prepareInverseModel (neighborhood : Neighborhood prepared polynomial sampled value cap)
    (start : Nat) : InversePreparation neighborhood start := by
  let query := Coordinates.Evaluations.get prepared.queries sampled.physicalSheet
  let slopeBox := (coordinates.leaf mesh (Coordinates.firstRow mesh coordinates)).1.val
  let slope := Dense.Gaussian.Bounds.Box.denseLipschitzBound curve.polynomial slopeBox
  have centerEq : prepared.point = query.input.sample 0 :=
    (prepared.input_sample sampled.physicalSheet 0).symm
  exact Coordinates.QueryAt.prepareInverseModel query prepared.point centerEq value.denominator.program
    value.denominator.program_eq prepared.curveValue prepared.curveValue_eq value.denominator.preparation
    neighborhood.box neighborhood.square.radius neighborhood.square.radius_bounds.1 neighborhood.square.2.property.1
    slopeBox slope rfl (Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos _ _)
    (fun _point inside => neighborhood.inside_leaf inside) start

namespace InversePreparation

variable {neighborhood : Neighborhood prepared polynomial sampled value cap} {start : Nat}

/-- Read the same retained slope, ceiling, denominator power and finite request. -/
@[expose] def scalars (retained : InversePreparation neighborhood start) : InverseScalars neighborhood start :=
  Coordinates.QueryAt.InversePreparation.scalars retained

/-- Read the same smaller square and its original physical-face containment. -/
@[expose] def domain (retained : InversePreparation neighborhood start) : InverseDomain neighborhood retained.scalars :=
  Coordinates.QueryAt.InversePreparation.domain retained

/-- Read the actual once-observed anchor of the original selected Y program. -/
@[expose] def anchor (retained : InversePreparation neighborhood start) : Canonical := retained.anchorData.val

/-- Read the same once-computed reciprocal of the actual saved anchor. -/
@[expose] def inverse (retained : InversePreparation neighborhood start) : Canonical := retained.inverseData.val

/-- Read the original finite Model prepared from that retained reciprocal and ceiling. -/
@[expose] def model (retained : InversePreparation neighborhood start) :
    InverseRootPolynomial.Model curve.polynomial retained.domain.2.val degree := retained.modelData.val

/-- The saved anchor is the exact reading at the same original paid stage. -/
theorem anchor_eq (retained : InversePreparation neighborhood start) :
    retained.anchor = value.denominator.program.sample retained.scalars.request.stage :=
  retained.anchorData.property.1

/-- The saved anchor meets the same selected output tail's positive quadrance floor. -/
theorem anchor_lower (retained : InversePreparation neighborhood start) :
    value.denominator.preparation.lower ≤ normSq retained.anchor := retained.anchorData.property.2

/-- The retained reciprocal belongs to that same actual anchor. -/
theorem inverse_eq (retained : InversePreparation neighborhood start) : retained.inverse = retained.anchor⁻¹ :=
  retained.inverseData.property

/-- The original Model stores exactly the retained reciprocal's constant polynomial. -/
theorem model_value (retained : InversePreparation neighborhood start) :
    retained.model.value = Dense.Basic.DensePolynomial.constant retained.inverse := retained.modelData.property.1

/-- The original Model stores exactly the retained paid numerical ceiling. -/
theorem model_bound (retained : InversePreparation neighborhood start) :
    retained.model.bound = retained.scalars.ceilingData.val := retained.modelData.property.2

/-- The paid seed observation is cofinal with the actual requested starting stage. -/
theorem stage_ge (retained : InversePreparation neighborhood start) :
    start ≤ retained.scalars.request.stage :=
  (Data.Nat.Order.le_max_left start value.denominator.preparation.request.stage).trans
    retained.scalars.request.lower

/-- The initial constant polynomial is aligned exactly with its same original Y anchor.

This identity names the retained actual anchor. It is stronger than a
small power residual, while propagation to nearby later Y readings
remains a separate finite comparison claim.
-/
theorem anchor_alignment (retained : InversePreparation neighborhood start) (point : Canonical) :
    retained.model.value.eval point * retained.anchor = 1 := by
  have positive : 0 < normSq retained.anchor :=
    value.denominator.preparation.lower_positive.trans_le retained.anchor_lower
  have nonzero : retained.anchor ≠ 0 := by
    intro zero
    have impossible := positive.trans_eq ((congrArg normSq zero).trans Gaussian.Norm.Basic.normSq_zero)
    exact (lt_irrefl 0 impossible).elim
  rw [retained.model_value, Dense.Basic.DensePolynomial.eval_constant]
  exact (congrArg (fun inverse : Canonical => inverse * retained.anchor) retained.inverse_eq).trans
    (Gaussian.Basic.Canonical.inv_mul_cancel retained.anchor nonzero)

end InversePreparation

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.FaceEvaluation
