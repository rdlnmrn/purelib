module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.CutRequest
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Stage-independent ordinary contact rates from a retained unit request -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_nonneg quarterRadius_pos quarterRadius_mul)
open Purelib.Data.Rat.Fraction.Order.Arithmetic (mul_le_mul_of_nonneg_right_direct)
open Purelib.Data.Rat.Fraction.Order.Field (div_pos_direct le_div_iff_pos)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates

variable {exteriors : Exteriors refined} {sewing : exteriors.Sewing}
  {coordinates : Coordinates refined} {retained : Exteriors.Sewing.Coordinates sewing coordinates}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {models : LeafModels coordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension}

namespace OrdinarySeamRequest

variable {rows : curve.RowPolynomials coefficients}
  {internal : coordinates.InternalContacts} {exterior : Exteriors.Sewing.Contacts sewing coordinates retained}

/-- The reciprocal of the original tolerance that paid all ordinary seams at target one. -/
@[expose] public def scale (unit : OrdinarySeamRequest rows models internal exterior 1) : Rational :=
  1 / unit.val

/-- The fixed ordinary rate is positive because the original reciprocal tolerance is positive. -/
public theorem scale_positive (unit : OrdinarySeamRequest rows models internal exterior 1) : 0 < unit.scale :=
  div_pos_direct (by decide) unit.property.1

/-- The exact quarter-decaying reciprocal tolerance pays all original ordinary seams.

The unit request fixes a common scale before the model stage is chosen.
The staged request retains every original internal and exterior factor
and uses the literal reciprocal tolerance of the staged ordinary bank.
-/
@[expose] public def atQuarter (unit : OrdinarySeamRequest rows models internal exterior 1) (stage : Nat) :
    OrdinarySeamRequest rows models internal exterior (quarterRadius unit.scale stage) := by
  have positive : 0 < quarterRadius 1 stage := quarterRadius_pos (by decide) stage
  have pay (factor : Rational) (bounded : factor * unit.val ≤ 1) :
      factor * quarterRadius 1 stage ≤ quarterRadius unit.scale stage := by
    have common : factor ≤ unit.scale := (le_div_iff_pos unit.property.1).mpr bounded
    have swap : unit.scale * quarterRadius 1 stage = quarterRadius 1 stage * unit.scale :=
      Rat.Fraction.Field.mul_comm _ _
    have scaled := (quarterRadius_mul 1 unit.scale stage).trans
      (congrArg (fun value => quarterRadius value stage) (Rat.Fraction.Field.one_mul unit.scale))
    exact (mul_le_mul_of_nonneg_right_direct common positive.le).trans_eq (swap.trans scaled)
  exact ⟨quarterRadius 1 stage, positive, fun cell index sheet => pay _ (unit.property.2.1 cell index sheet),
    fun index sheet => pay _ (unit.property.2.2 index sheet)⟩

end OrdinarySeamRequest

end PuncturedFaces.CellMeshes.Refinement.Coordinates
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
