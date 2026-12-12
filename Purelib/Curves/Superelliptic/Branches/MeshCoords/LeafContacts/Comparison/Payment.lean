module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Primitive
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Roots.Power.MeshCoords.Sides

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Whole-side contact queries and their retained coefficient comparison payments. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots
open Purelib.Roots.Power.Frame.Preparation.Region.Budget
open Purelib.Geometry.Rational

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells chosenDepth}
  {coordinates : PuncturedFaces.CellMeshes.Refinement.Coordinates refined}
  {savedPolynomial : Geometry.ClearPath.GaussianPolynomial}
  {constants : InverseRootComparison.Power.MismatchConstants degree}
  {ceiling : {value : Fraction.Rational // value = InverseRootPolynomial.Power.threshold degree ∧ 0 < value}}
  {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
  {current start : Nat} {coefficients : GaussianVector curve.differentialDimension}

namespace PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

/-- Prepare both actual original point queries from the retained same-cell seam and inverse banks. -/
def preparePoint (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    (coordinates : Coordinates refined) (contacts : coordinates.InternalContacts)
    (face : Fin faces.regulars.length) (index : Fin (contacts.get face).geometry.pairs.length)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    ((contacts.get face).get index).2.QueriesAt sheet time unit :=
  let original := cells.get face
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  let prepared := ((contacts.get face).get index).2
  prepared.prepareQueries budget (refined.mesh face) (refined.moves face) (coordinates.get face) sheet time unit

variable (contacts : coordinates.InternalContacts) (face : Fin faces.regulars.length)
  (index : Fin (contacts.get face).geometry.pairs.length) {rows : curve.RowPolynomials coefficients}
  {models : LeafModels coordinates sources current start} {tolerance : Fraction.Rational}

/-- The earlier occurrence's actual signed starting point. -/
@[expose] def origin : Canonical :=
  let seam := ((contacts.get face).get index).2.seam
  (Mesh.EdgeBank.signedKey seam.first.1 seam.first.2.val).1

/-- The whole signed side direction of the earlier original occurrence. -/
@[expose] def direction : Canonical :=
  let seam := ((contacts.get face).get index).2.seam
  (Mesh.EdgeBank.signedKey seam.first.1 seam.first.2.val).2 - contacts.origin face index

/-- The actual first query reads the original signed affine clock. -/
theorem point_read (sheet : Fin degree.value) {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : ((contacts.get face).get index).2.QueriesAt sheet time unit) :
    actual.firstQuery.input.sample 0 = Affine.line (contacts.origin face index) (contacts.direction face index) time :=
  let prepared := ((contacts.get face).get index).2
  (Mesh.Coordinates.QueryAt.side_point _ (refined.mesh face) (refined.moves face) (coordinates.get face)
    prepared.firstLocation.1 prepared.firstLocation.2.val prepared.seam.first.1
    prepared.firstLocation.2.property.symm prepared.seam.first.2.val sheet time unit actual.firstQuery 0).trans
      (prepared.seam.first.1.signedPoint_eq prepared.seam.first.2.val time)

/-- The shared coefficient payment at this actual signed contact and its two original saved Models. -/
@[expose] def CoefficientPayment (rows : curve.RowPolynomials coefficients)
    (paid : LeafRefinements models tolerance) (sheet : Fin degree.value) : Type :=
  let first := (contacts.firstModel face index models sheet).2.val
  let last := (contacts.lastModel face index models sheet).2.val
  let firstPaid := contacts.firstPayment face index paid sheet
  let lastPaid := contacts.lastPayment face index paid sheet
  rows.SeamCoefficientPayment first.aligned.domain.2.val first.region.bound last.region.bound
    firstPaid.lower lastPaid.lower tolerance

/-- Prepare the complete saved-row bound from this contact's two actual shared Model payments. -/
def prepareCoefficientPayment (rows : curve.RowPolynomials coefficients) (paid : LeafRefinements models tolerance)
    (sheet : Fin degree.value) (positive : 0 < tolerance) : contacts.CoefficientPayment face index rows paid sheet :=
  let first := (contacts.firstModel face index models sheet).2.val
  let last := (contacts.lastModel face index models sheet).2.val
  let firstPaid := contacts.firstPayment face index paid sheet
  let lastPaid := contacts.lastPayment face index paid sheet
  rows.prepareSeamCoefficientPayment first.aligned.domain.2.val first.region.bound last.region.bound
    firstPaid.lower lastPaid.lower tolerance first.region.positive firstPaid.1.property.2 lastPaid.1.property.2 positive

/-- The selected observations of exactly the two actual paid query streams. -/
@[expose] def Observation {paid : LeafRefinements models tolerance} {sheet : Fin degree.value}
    (coefficient : contacts.CoefficientPayment face index rows paid sheet)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : ((contacts.get face).get index).2.QueriesAt sheet time unit) : Type :=
  SeamCoefficientPayment.Observation coefficient
    actual.firstQuery.geometric actual.lastQuery.geometric
    (contacts.firstPayment face index paid sheet).clock.stage (contacts.lastPayment face index paid sheet).clock.stage

/-- Retain a comparison above the two saved floors and the selected Y readings from that comparison. -/
def prepareObservation {paid : LeafRefinements models tolerance} {sheet : Fin degree.value}
    (coefficient : contacts.CoefficientPayment face index rows paid sheet)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : ((contacts.get face).get index).2.QueriesAt sheet time unit) :
    contacts.Observation face index coefficient actual :=
  SeamCoefficientPayment.prepareObservation coefficient actual.outputs_equivalent
    (contacts.firstPayment face index paid sheet).clock.stage (contacts.lastPayment face index paid sheet).clock.stage

end PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
