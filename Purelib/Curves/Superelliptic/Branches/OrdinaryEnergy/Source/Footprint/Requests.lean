module

public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy.Triangle.Footprint.OrdinaryLoss
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment
import Purelib.Data.Nat.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Pre-mesh ordinary payments for the original affine footprint -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate (DensePrimitive)
open Purelib.Geometry.Rational (Box)
open Purelib.Integration.InverseModel
open Purelib.Curves.Hyperelliptic.Readings.PrimitiveTriangleEnergy (PreparedTriangle)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {coefficients : GaussianVector curve.differentialDimension}

namespace InverseSources

namespace EnergyPayments

open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle
  (DescendantPayment)

variable {polynomial : CoefficientPolynomial} {box whole leaf : Box} {primitive : DensePrimitive polynomial box}
  {center reading : Canonical} {radius epsilon bound : Rational}

/-- Pay each original regular cell with its share of the same saved affine footprint floor.

The actual pre-mesh descendant payment supplies its absolute spatial
floor. Every original ordinary source uses that floor or the supplied
larger one, with its own existing derivative and value ceilings.
-/
public def ofAffineFootprint (rows : curve.RowPolynomials coefficients)
    (sources : InverseSources cells savedPolynomial constants ceiling)
    (saved : PreparedTriangle primitive center radius epsilon reading)
    (radiusPositive : 0 < radius) (epsilonPositive : 0 < epsilon)
    (readingPositive : 0 < normSq reading)
    (descendants : DescendantPayment polynomial whole leaf reading epsilon bound) (coarseDepth floor : Nat) :
    EnergyPayments rows sources (saved.affineLossRequest faces.regulars.length)
      (max floor (descendants.depth coarseDepth)) :=
  let count := faces.regulars.length
  build rows sources (saved.affineLossRequest count)
    (saved.affineLossRequest_positive radiusPositive epsilonPositive readingPositive count)
    (max floor (descendants.depth coarseDepth))

/-- The actual ordinary family maximum retains the saved descendant depth.

An original selected cell supplies a bounded occurrence in the source
bank, so its search stage is part of the actual paid maximum.
-/
public theorem footprint_depth_le {rows : curve.RowPolynomials coefficients}
    {sources : InverseSources cells savedPolynomial constants ceiling} {requested : Rational}
    {descendants : DescendantPayment polynomial whole leaf reading epsilon bound} {coarseDepth floor : Nat}
    (paid : EnergyPayments rows sources requested (max floor (descendants.depth coarseDepth)))
    (selected : Fin faces.regulars.length) : descendants.depth coarseDepth ≤ paid.depth := by
  let depth := descendants.depth coarseDepth
  have original : depth ≤ max floor depth :=
    (Data.Nat.Order.le_max_right floor depth).trans_eq (Data.Nat.Order.max_eq_natMax floor depth).symm
  exact original.trans (((paid.1.get selected).2.2.2.lower).trans (paid.cell_depth_le selected))

end EnergyPayments
end InverseSources
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
