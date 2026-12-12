module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Leaves
import Purelib.Data.Vector.Dependent

-- The actual leaf bank reads its original nested dependent maps and preparation body.
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Leaves

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Read the exact original primitive of one materialized leaf and physical sheet -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Region.Budget
open Region.Budget.Mesh

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {baseBudget fineBudget : Region.Budget cell clearance degree} {mesh : Mesh fineBudget}
  {coordinates : Coordinates mesh} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {box : Box} {lower upper : Fraction.Rational}
  {source : InverseSource baseBudget savedPolynomial box lower upper}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {paid : InverseSource.InverseRadius source constants ceiling} {current start : Nat}

set_option cleanup.letToHave false in
/-- The materialized entry is the original prepared boundary primitive at the saved leaf Model index. -/
public theorem prepareLeafPrimitives_get (rows : curve.RowPolynomials coefficients)
    (models : Coordinates.QueryAt.LeafModels coordinates paid current start) (index : Nat)
    (row : Fin coordinates.count) (sheet : Fin degree.value) :
    (((rows.prepareLeafPrimitives models index).get row).get sheet) =
      rows.prepareBoundaryPrimitive ((models.get row).get sheet).2.val index := by
  unfold prepareLeafPrimitives
  erw [DependentVector.map_get, DependentVector.map_get]
  rfl

end Purelib.Curves.Superelliptic.Curve.RowPolynomials
