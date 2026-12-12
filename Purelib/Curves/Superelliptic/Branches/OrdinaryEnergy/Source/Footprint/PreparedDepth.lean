module

import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source.Footprint.Requests
public import Purelib.Curves.Superelliptic.Branches.OrdinaryEnergy.Source
public import Purelib.Curves.Superelliptic.Differentials.FacePrimitives.Energy.Leaf.DescendantPayment

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # The descendant spatial clock on the actual selected fine mesh -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes

open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Integration.InverseModel
open Purelib.Roots
open Curve.RowPolynomials.FaceEvaluation.AlignedInversePreparation.CanonicalPrimitive.LeafTriangle (DescendantPayment)

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank}
  {frames : Power.Grid.FrameBank bank.grid degree} {edges : Power.Grid.EdgeBank frames}
  {cells : faces.CellMeshes edges} {chosenDepth : Nat}
  {polynomial : CoefficientPolynomial} {whole leaf : Box} {reading : Canonical}
  {epsilon bound : Rational} {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : InverseSources cells savedPolynomial constants ceiling}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

namespace InverseSources.EnergyPayments

/-- The actual fine native mesh at the retained source realizes the selected descendant spatial clock. -/
public theorem footprint_stage_le {requested : Rational} {coarseDepth floor extra : Nat}
    {descendants : DescendantPayment polynomial whole leaf reading epsilon bound}
    (paid : EnergyPayments rows sources requested (max floor (descendants.depth coarseDepth)))
    (fine : Refinement cells chosenDepth) (ready : paid.depth ≤ chosenDepth)
    (selected : Fin faces.regulars.length)
    (depthRead : ((cells.get selected).budget.withDepthFloor (cells.get selected).comparison.floor
      |>.withDepthFloor chosenDepth).depth = coarseDepth + extra) : descendants.1.stage ≤ extra := by
  have paidDepth := paid.footprint_depth_le (descendants := descendants) selected
  have meshDepth := (paidDepth.trans ready).trans_eq (fine.depth_eq selected).symm
  exact descendants.ready depthRead meshDepth

end InverseSources.EnergyPayments

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes
