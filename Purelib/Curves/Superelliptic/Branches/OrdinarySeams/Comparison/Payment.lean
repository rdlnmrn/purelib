module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Payment
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Exterior contact coefficient payments and original selected query observations. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.Roots.Power.Frame.Preparation
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank}
  {frames : Roots.Power.Grid.FrameBank bank.grid degree}
  {edges : Roots.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {sewing : exteriors.Sewing} {leafCoordinates : PuncturedFaces.CellMeshes.Refinement.Coordinates refined}
  {retained : PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Coordinates sewing leafCoordinates}
  {current start : Nat} {tolerance : Fraction.Rational}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

namespace ContactAt

variable {candidateIndex : Fin sewing.candidates.length}

variable {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}

variable (contact : ContactAt sewing leafCoordinates retained candidateIndex)

/-- The shared coefficient payment at this actual signed contact and its two original saved Models. -/
@[expose] def CoefficientPayment (rows : curve.RowPolynomials coefficients)
    (paid : Refinement.Coordinates.LeafRefinements models tolerance) (sheet : Fin degree.value) : Type :=
  let first := (contact.firstModel models sheet).2.val
  let last := (contact.lastModel models sheet).2.val
  let payment := contact.leafPayments paid sheet
  let firstPaid := payment.1
  let lastPaid := payment.2
  rows.SeamCoefficientPayment first.aligned.domain.2.val first.region.bound last.region.bound
    firstPaid.lower lastPaid.lower tolerance

/-- Prepare the complete saved-row bound from this contact's two actual shared Model payments. -/
def prepareCoefficientPayment (rows : curve.RowPolynomials coefficients)
    (paid : Refinement.Coordinates.LeafRefinements models tolerance)
    (sheet : Fin degree.value) (positive : 0 < tolerance) : contact.CoefficientPayment rows paid sheet :=
  let first := (contact.firstModel models sheet).2.val
  let last := (contact.lastModel models sheet).2.val
  let payment := contact.leafPayments paid sheet
  let firstPaid := payment.1
  let lastPaid := payment.2
  rows.prepareSeamCoefficientPayment first.aligned.domain.2.val first.region.bound last.region.bound
    firstPaid.lower lastPaid.lower tolerance first.region.positive firstPaid.1.property.2 lastPaid.1.property.2 positive

/-- The selected observations of exactly the two actual paid query streams. -/
@[expose] def Observation {paid : Refinement.Coordinates.LeafRefinements models tolerance} {sheet : Fin degree.value}
    (coefficient : contact.CoefficientPayment rows paid sheet)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1} (actual : contact.QueryPair sheet time unit) : Type :=
  SeamCoefficientPayment.Observation coefficient
    actual.firstQuery.geometric actual.lastQuery.geometric
    (contact.leafPayments paid sheet).1.clock.stage (contact.leafPayments paid sheet).2.clock.stage

/-- Retain a comparison above the two saved floors and the selected Y readings from that comparison. -/
def prepareObservation {paid : Refinement.Coordinates.LeafRefinements models tolerance} {sheet : Fin degree.value}
    (coefficient : contact.CoefficientPayment rows paid sheet)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1} (actual : contact.QueryPair sheet time unit) :
    contact.Observation coefficient actual :=
  let payment := contact.leafPayments paid sheet
  SeamCoefficientPayment.prepareObservation coefficient actual.outputs_equivalent
    payment.1.clock.stage payment.2.clock.stage

end ContactAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
