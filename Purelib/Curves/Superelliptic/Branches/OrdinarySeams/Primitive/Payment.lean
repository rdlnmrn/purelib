module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.InverseModel
import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Data.Vector.Dependent

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Roots

/-!
# Retained exterior contact primitives and coefficient payments

Actual signed point queries and independent comparison receipts use the
original saved contact and the two Model payments. The coefficient bounds
and primitive readbacks preserve their original contact indices.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Dense.Gaussian
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Roots.Power.Frame.Preparation
open Purelib.Roots.Power.Frame.Preparation.Region.Budget

variable {chosenDepth : Nat} {degree : Nat.Positive.RootDegree}
  {DegreeShape : CoefficientPolynomial → Type} {curve : Curve degree.value DegreeShape}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
  {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
  {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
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

/-- The first actual signed endpoint of the same original retained canonical contact. -/
@[expose] def origin (contact : ContactAt sewing leafCoordinates retained candidateIndex) : Canonical :=
  (Mesh.EdgeBank.signedKey contact.seam.first.1 contact.seam.first.2.val).1

/-- The full affine direction in the original first-endpoint orientation. -/
@[expose] def direction (contact : ContactAt sewing leafCoordinates retained candidateIndex) : Canonical :=
  (Mesh.EdgeBank.signedKey contact.seam.first.1 contact.seam.first.2.val).2 - contact.origin

/-- The actual first returned query reads the original signed whole-edge affine clock. -/
theorem point_read (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (sheet : Fin degree.value) {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : contact.QueryPair sheet time unit) :
    actual.firstQuery.input.sample 0 = Affine.line contact.origin contact.direction time :=
  (Mesh.Coordinates.QueryAt.side_point _ (refined.mesh (sewing.candidateAt candidateIndex).first.face)
    (refined.moves (sewing.candidateAt candidateIndex).first.face)
    (leafCoordinates.get (sewing.candidateAt candidateIndex).first.face) contact.firstLocation.1
    contact.firstLocation.2.val contact.seam.first.1 contact.firstLocation.2.property.symm
    contact.seam.first.2.val sheet time unit actual.firstQuery 0).trans
      (contact.seam.first.1.signedPoint_eq contact.seam.first.2.val time)

/-- Prepare the actual two original point queries and paired comparisons from both retained inverse banks.

Each original signed sample tuple is materialized once for this clock and
passed as a value to original prepareQueries. This constructs no Model or
primitive and does not replace either returned geometric output.
-/
def preparePoint (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    (exteriors : Exteriors refined) (sewing : exteriors.Sewing)
    (leafCoordinates : Refinement.Coordinates refined) (retained : Coordinates sewing leafCoordinates)
    (index : Fin sewing.candidates.length) (contact : ContactAt sewing leafCoordinates retained index)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) :
    contact.QueryPair sheet time unit :=
  let candidate := sewing.candidateAt index
  let firstOriginal := cells.get candidate.first.face
  let lastOriginal := cells.get candidate.last.face
  let firstBudget := firstOriginal.budget.withDepthFloor firstOriginal.comparison.floor |>.withDepthFloor chosenDepth
  let lastBudget := lastOriginal.budget.withDepthFloor lastOriginal.comparison.floor |>.withDepthFloor chosenDepth
  let firstMesh := refined.mesh candidate.first.face
  let lastMesh := refined.mesh candidate.last.face
  let firstMoves := refined.moves candidate.first.face
  let lastMoves := refined.moves candidate.last.face
  let firstSamples := Mesh.EdgeBank.Entry.signedSamples firstBudget firstMesh firstMoves
    contact.seam.first.1 contact.seam.first.2.property.1 contact.firstInverse
    contact.seam.first.2.val sheet time unit
  let lastSamples := Mesh.EdgeBank.Entry.signedSamples lastBudget lastMesh lastMoves
    contact.seam.last.1 contact.seam.last.2.property.1 contact.lastInverse contact.seam.last.2.val
    (contact.seam.lastSheet sheet) (1 - time) (Mesh.EdgeBank.Entry.orientedTime_inside true unit)
  ContactAt.prepareQueries cells refined exteriors sewing leafCoordinates retained index contact sheet time unit
    firstSamples lastSamples

end ContactAt

namespace Contacts.Refinements

variable {contacts : Contacts sewing leafCoordinates retained}
  {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {paid : Refinements contacts models tolerance}

/-- The exact complete mixed primitive bank returned by original preparePrimitives at its saved global index. -/
@[expose] def Primitives (rows : curve.RowPolynomials coefficients)
    (paid : Refinements contacts models tolerance) :=
  Refinement.Coordinates.LeafPrimitives rows models paid.index

namespace Primitives

/-- Read the actual first endpoint's same fixed full-row polynomial and DensePrimitive. -/
@[expose] def first (primitives : Primitives rows paid) (index : Fin contacts.count) (sheet : Fin degree.value) :
    rows.BoundaryPrimitive ((contacts.get index).firstModel models sheet).2.val paid.index :=
  let position := (contacts.get index).firstModelPosition sheet
  ((primitives.get (sewing.candidateAt (Fin.cast contacts.count_eq index)).first.face).get position.1).get
    position.2.1

/-- Read the independent second endpoint's same fixed full-row polynomial and DensePrimitive. -/
@[expose] def last (primitives : Primitives rows paid) (index : Fin contacts.count) (sheet : Fin degree.value) :
    rows.BoundaryPrimitive ((contacts.get index).lastModel models sheet).2.val paid.index :=
  let position := (contacts.get index).lastModelPosition sheet
  ((primitives.get (sewing.candidateAt (Fin.cast contacts.count_eq index)).last.face).get position.1).get
    position.2.1

end Primitives

/-- One contact's retained reciprocal disk, complete saved-row bound and independent-stream request.

The first saved Model box contains the whole original edge. Both reciprocal
ceilings and the two actual paid Y floors are read from their independent
owners. These three numerical values precede all point-query callbacks.
-/
@[expose] def CoefficientPayment (rows : curve.RowPolynomials coefficients)
    (paid : Refinements contacts models tolerance) (index : Fin contacts.count) (sheet : Fin degree.value) : Type :=
  rows.SeamCoefficientPayment ((contacts.get index).firstModel models sheet).2.val.aligned.domain.2.val
    ((contacts.get index).firstModel models sheet).2.val.region.bound
    ((contacts.get index).lastModel models sheet).2.val.region.bound
    (paid.get index sheet).1.lower (paid.get index sheet).2.lower tolerance

/-- Prepare the uniform full-row bound and point-comparison request from the same retained contact payments. -/
def prepareCoefficientPayment (rows : curve.RowPolynomials coefficients)
    (paid : Refinements contacts models tolerance) (positive : 0 < tolerance)
    (index : Fin contacts.count) (sheet : Fin degree.value) : CoefficientPayment rows paid index sheet :=
  let contact := contacts.get index
  let first := (contact.firstModel models sheet).2.val
  let last := (contact.lastModel models sheet).2.val
  let payment := paid.get index sheet
  rows.prepareSeamCoefficientPayment first.aligned.domain.2.val first.region.bound last.region.bound
    payment.1.lower payment.2.lower tolerance first.region.positive payment.1.1.property.2 payment.2.1.property.2
    positive

/-- The retained full-row scalar payment at every actual canonical contact and incoming sheet. -/
@[expose] def CoefficientPayments (rows : curve.RowPolynomials coefficients)
    (paid : Refinements contacts models tolerance) :=
  DependentVector fun index : Fin contacts.count =>
    DependentVector fun sheet : Fin degree.value => CoefficientPayment rows paid index sheet

/-- Complete all original full-row bounds once before the pointwise seam queries are supplied. -/
def prepareCoefficientPayments (actualDegree : Nat.Positive.RootDegree)
    {curve : Curve actualDegree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank}
    {frames : Power.Grid.FrameBank bank.grid actualDegree}
    {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth} {exteriors : Refinement.Exteriors refined}
    {constants : InverseRootComparison.Power.MismatchConstants actualDegree}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}}
    {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates}
    {contacts : Contacts sewing leafCoordinates retained}
    {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
    {coefficients : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coefficients)
    (paid : Refinements contacts models tolerance) (positive : 0 < tolerance) : CoefficientPayments rows paid :=
  let count := contacts.count
  let sheets := actualDegree.value
  DependentVector.ofFn (size := count) fun index =>
    DependentVector.ofFn (size := sheets) fun sheet => prepareCoefficientPayment rows paid positive index sheet

namespace CoefficientPayment

variable {index : Fin contacts.count} {sheet : Fin degree.value}

/-- Read the same retained reciprocal-disk ceiling. -/
@[expose] def radius (coefficient : CoefficientPayment rows paid index sheet) : Fraction.Rational :=
  coefficient.1.val

/-- Read the complete original saved-row coefficient bound. -/
@[expose] def bound (coefficient : CoefficientPayment rows paid index sheet) : Fraction.Rational :=
  coefficient.2.1.val

/-- Read the same positive independent-stream comparison request. -/
@[expose] def eta (coefficient : CoefficientPayment rows paid index sheet) : Fraction.Rational :=
  coefficient.2.2.val

/-- The actual stored request is positive from its original two paid root floors. -/
theorem eta_positive (coefficient : CoefficientPayment rows paid index sheet) : 0 < coefficient.eta :=
  coefficient.2.2.property.2

/-- One actual saved Comparison and both original selected Y readings on the supplied query pair. -/
@[expose] def Observation (coefficient : CoefficientPayment rows paid index sheet)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : (contacts.get index).QueryPair sheet time unit) : Type :=
  Curve.RowPolynomials.SeamCoefficientPayment.Observation coefficient
    actual.firstQuery.geometric actual.lastQuery.geometric
    (paid.get index sheet).1.clock.stage (paid.get index sheet).2.clock.stage

/-- Choose one comparison above both saved floors and retain its two actual independent observations once. -/
def prepareObservation (coefficient : CoefficientPayment rows paid index sheet)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : (contacts.get index).QueryPair sheet time unit) : coefficient.Observation actual :=
  let payment := paid.get index sheet
  Curve.RowPolynomials.SeamCoefficientPayment.prepareObservation coefficient actual.outputs_equivalent
    payment.1.clock.stage payment.2.clock.stage

end CoefficientPayment

end Contacts.Refinements

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
