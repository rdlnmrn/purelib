module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives
public import Purelib.Roots.Power.MeshCoords.InverseModel.Payment
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Roots.Power.Frame.Preparation.Region.Budget.Mesh

/-!
# Fixed whole-leaf Models and complete mixed primitives at retained canonical contacts

Original matching values determine each contact endpoint's leaf/sheet.
One finite payment is retained at every contact and incoming sheet. Their
single saved maximum precedes one complete mixed primitive per Model;
pointwise query comparisons subsequently read those same fixed values.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Vector (DependentVector)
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

/-- The first endpoint's actual original leaf, recovered sheet and native triangle half.

Only the saved Entry and original matching backward maps determine this
position. The seam's other endpoint is never assigned the same numeric
sheet by an equality of geometric labels.
-/
@[expose] def firstModelPosition (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (sheet : Fin degree.value) :=
  Mesh.Coordinates.sidePosition (refined.moves (sewing.candidateAt candidateIndex).first.face)
    (leafCoordinates.get (sewing.candidateAt candidateIndex).first.face) contact.firstLocation.1
    contact.firstLocation.2.val contact.seam.first.1 contact.seam.first.2.val sheet

/-- The second endpoint's independent retained position after the original seam sheet transport. -/
@[expose] def lastModelPosition (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (sheet : Fin degree.value) :=
  Mesh.Coordinates.sidePosition (refined.moves (sewing.candidateAt candidateIndex).last.face)
    (leafCoordinates.get (sewing.candidateAt candidateIndex).last.face) contact.lastLocation.1
    contact.lastLocation.2.val contact.seam.last.1 contact.seam.last.2.val (contact.seam.lastSheet sheet)

/-- Read the first endpoint's same original whole-leaf Model and its saved anchor query. -/
@[expose] def firstModel (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start) (sheet : Fin degree.value) :=
  let position := contact.firstModelPosition sheet
  ((models.get (sewing.candidateAt candidateIndex).first.face).get position.1).get position.2.1

/-- Read the second endpoint's same independent whole-leaf Model and its saved anchor query. -/
@[expose] def lastModel (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start) (sheet : Fin degree.value) :=
  let position := contact.lastModelPosition sheet
  ((models.get (sewing.candidateAt candidateIndex).last.face).get position.1).get position.2.1

/-- Both original uniform reciprocal payments for the actual two fixed endpoint Models. -/
@[expose] def RefinementPayments (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (sheet : Fin degree.value) (tolerance : Fraction.Rational) : Type :=
  Coordinates.QueryAt.BoundaryPreparation.RefinementBudget (contact.firstModel models sheet).2.val tolerance ×
    Coordinates.QueryAt.BoundaryPreparation.RefinementBudget (contact.lastModel models sheet).2.val tolerance

/-- Pay both fixed Models once, before any pointwise comparison or primitive refinement.

The stored Model values are read by the actual signed leaf/sheet keys.
Neither Model, query, coordinate bank nor mixed polynomial is constructed.
These are the original RefinementBudget searches with their exact floors.
-/
def prepareRefinements (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (sheet : Fin degree.value) (tolerance : Fraction.Rational) (positive : 0 < tolerance) :
    RefinementPayments contact models sheet tolerance :=
  let firstModel := (contact.firstModel models sheet).2.val
  let lastModel := (contact.lastModel models sheet).2.val
  let first := Coordinates.QueryAt.BoundaryPreparation.prepareRefinementBudget firstModel tolerance positive
  let last := Coordinates.QueryAt.BoundaryPreparation.prepareRefinementBudget lastModel tolerance positive
  ⟨first, last⟩

namespace RefinementPayments

/-- Read the maximum of the two original saved Model-index requirements. -/
@[expose] def index {contact : ContactAt sewing leafCoordinates retained candidateIndex}
    {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start} {sheet : Fin degree.value}
    (paid : RefinementPayments contact models sheet tolerance) : Nat :=
  max paid.1.refinement.stage paid.2.refinement.stage

/-- The first saved requirement is bounded by the same pair maximum. -/
theorem first_le_index {contact : ContactAt sewing leafCoordinates retained candidateIndex}
    {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start} {sheet : Fin degree.value}
    (paid : RefinementPayments contact models sheet tolerance) : paid.1.refinement.stage ≤ paid.index :=
  Nat.Order.le_max_left _ _

/-- The second independently saved requirement is bounded by the pair maximum. -/
theorem last_le_index {contact : ContactAt sewing leafCoordinates retained candidateIndex}
    {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start} {sheet : Fin degree.value}
    (paid : RefinementPayments contact models sheet tolerance) : paid.2.refinement.stage ≤ paid.index :=
  Nat.Order.le_max_right _ _

end RefinementPayments

/-- The original actual paired point-query type at this retained canonical contact. -/
@[expose] def QueryPair (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  Mesh.EdgeBank.Seam.QueriesAt
    ((cells.get (sewing.candidateAt candidateIndex).first.face).budget.withDepthFloor
      (cells.get (sewing.candidateAt candidateIndex).first.face).comparison.floor |>.withDepthFloor chosenDepth)
    (refined.mesh (sewing.candidateAt candidateIndex).first.face)
    (refined.moves (sewing.candidateAt candidateIndex).first.face)
    ((cells.get (sewing.candidateAt candidateIndex).last.face).budget.withDepthFloor
      (cells.get (sewing.candidateAt candidateIndex).last.face).comparison.floor |>.withDepthFloor chosenDepth)
    (refined.mesh (sewing.candidateAt candidateIndex).last.face)
    (refined.moves (sewing.candidateAt candidateIndex).last.face)
    (sewing.candidateAt candidateIndex).first.key contact.seam
    (leafCoordinates.get (sewing.candidateAt candidateIndex).first.face)
    (leafCoordinates.get (sewing.candidateAt candidateIndex).last.face)
    contact.firstLocation contact.lastLocation sheet time unit

/-- Every first query on the whole original signed side lies in its same saved shared Model domain. -/
theorem first_inside (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (ordered : sources.depth ≤ chosenDepth) (sheet : Fin degree.value)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : contact.QueryPair sheet time unit) :
    (contact.firstModel models sheet).2.val.aligned.domain.2.val.Contains (actual.firstQuery.input.sample 0) := by
  let cell := (sewing.candidateAt candidateIndex).first.face
  let saved := sources.get cell
  let selected := contact.firstModel models sheet
  have budget_eq :
      ((cells.get cell).budget.withDepthFloor (cells.get cell).comparison.floor |>.withDepthFloor chosenDepth) =
        saved.1.val.withDepthFloor chosenDepth :=
    congrArg (fun value => value.withDepthFloor chosenDepth) saved.1.property.symm
  exact Coordinates.QueryAt.whole_leaf_inside saved.2.2 selected.2.val
    (selected.2.property.trans_eq selected.2.val.radius_eq) budget_eq
    ((sources.selection_le_depth cell).trans ordered) (actual.firstQuery.input.sample 0)
    (actual.firstQuery.input_inside 0)

/-- Every second query on the opposite clock lies in its own independently saved shared Model domain. -/
theorem last_inside (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (ordered : sources.depth ≤ chosenDepth) (sheet : Fin degree.value)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : contact.QueryPair sheet time unit) :
    (contact.lastModel models sheet).2.val.aligned.domain.2.val.Contains (actual.lastQuery.input.sample 0) := by
  let cell := (sewing.candidateAt candidateIndex).last.face
  let saved := sources.get cell
  let selected := contact.lastModel models sheet
  have budget_eq :
      ((cells.get cell).budget.withDepthFloor (cells.get cell).comparison.floor |>.withDepthFloor chosenDepth) =
        saved.1.val.withDepthFloor chosenDepth :=
    congrArg (fun value => value.withDepthFloor chosenDepth) saved.1.property.symm
  exact Coordinates.QueryAt.whole_leaf_inside saved.2.2 selected.2.val
    (selected.2.property.trans_eq selected.2.val.radius_eq) budget_eq
    ((sources.selection_le_depth cell).trans ordered) (actual.lastQuery.input.sample 0)
    (actual.lastQuery.input_inside 0)

end ContactAt

namespace Contacts

/-- The same original contact/sheet payment bank and its one retained global maximum.

The maximum may overpay nonincident leaves. Every actual first and last
requirement, including both ends of a self-contact, is retained without
requiring an incidence filter or assigning new numerical face owners.
-/
@[expose] def Refinements (contacts : Contacts sewing leafCoordinates retained)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (tolerance : Fraction.Rational) :=
  (entries : DependentVector fun index : Fin contacts.count =>
    DependentVector fun sheet : Fin degree.value =>
      ContactAt.RefinementPayments (contacts.get index) models sheet tolerance) ×
    {index : Nat // index = entries.maximum (fun _index row =>
      row.maximum (fun _sheet payment => payment.index))}

/-- Prepare each actual contact/sheet payment once and fold its original selected stages once.

The saved contact count and supplied degree are bound before callbacks.
All Model reads consume the original completed model bank. The maximum
is materialized before any complete mixed primitive is constructed.
-/
def prepareRefinements (actualDegree : Nat.Positive.RootDegree)
    {curve : Curve actualDegree.value DegreeShape} {neighborhoods : Neighborhoods curve}
    {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
    {faces : PuncturedFaces bank}
    {frames : Roots.Power.Grid.FrameBank bank.grid actualDegree}
    {edges : Roots.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
    {refined : Refinement cells chosenDepth} {exteriors : Refinement.Exteriors refined}
    {constants : InverseRootComparison.Power.MismatchConstants actualDegree}
    {ceiling : {value : Fraction.Rational //
      value = InverseRootPolynomial.Power.threshold actualDegree ∧ 0 < value}}
    {sources : PuncturedFaces.CellMeshes.InverseSources cells savedPolynomial constants ceiling}
    {sewing : exteriors.Sewing} {leafCoordinates : Refinement.Coordinates refined}
    {retained : Coordinates sewing leafCoordinates}
    (contacts : Contacts sewing leafCoordinates retained)
    (models : Refinement.Coordinates.LeafModels leafCoordinates sources current start)
    (tolerance : Fraction.Rational) (positive : 0 < tolerance) : Refinements contacts models tolerance :=
  let count := contacts.count
  let sheets := actualDegree.value
  let entries : DependentVector fun index : Fin contacts.count =>
      DependentVector fun sheet : Fin actualDegree.value =>
        ContactAt.RefinementPayments (contacts.get index) models sheet tolerance :=
    DependentVector.ofFn (size := count) fun index =>
      let contact := contacts.get index
      DependentVector.ofFn (size := sheets) fun sheet =>
        contact.prepareRefinements models sheet tolerance positive
  let index := entries.maximum (fun _index row => row.maximum (fun _sheet payment => payment.index))
  ⟨entries, index, rfl⟩

namespace Refinements

variable {contacts : Contacts sewing leafCoordinates retained}
  {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}

/-- Read the one already folded global original Model-refinement index. -/
@[expose] def index (paid : Refinements contacts models tolerance) : Nat := paid.2.val

/-- Read a same actual contact and incoming sheet's two saved finite payments. -/
@[expose] def get (paid : Refinements contacts models tolerance)
    (index : Fin contacts.count) (sheet : Fin degree.value) :
    ContactAt.RefinementPayments (contacts.get index) models sheet tolerance :=
  (paid.1.get index).get sheet

/-- Both actual endpoint requirements are bounded by the same saved global maximum. -/
theorem pair_le_index (paid : Refinements contacts models tolerance)
    (index : Fin contacts.count) (sheet : Fin degree.value) :
    (paid.get index sheet).index ≤ paid.index :=
  (DependentVector.get_le_maximum (fun _sheet payment => payment.index) (paid.1.get index) sheet).trans
    ((DependentVector.get_le_maximum (fun _index row =>
      row.maximum (fun _sheet payment => payment.index)) paid.1 index).trans_eq paid.2.property.symm)

/-- The same global maximum pays the first endpoint of every actual retained contact. -/
theorem first_le_index (paid : Refinements contacts models tolerance)
    (index : Fin contacts.count) (sheet : Fin degree.value) :
    (paid.get index sheet).1.refinement.stage ≤ paid.index :=
  (paid.get index sheet).first_le_index.trans (paid.pair_le_index index sheet)

/-- The same global maximum also pays every independently retained second endpoint. -/
theorem last_le_index (paid : Refinements contacts models tolerance)
    (index : Fin contacts.count) (sheet : Fin degree.value) :
    (paid.get index sheet).2.refinement.stage ≤ paid.index :=
  (paid.get index sheet).last_le_index.trans (paid.pair_le_index index sheet)

/-- Refine each actual shared Model once and retain one full mixed polynomial and DensePrimitive.

The actual complete saved coefficient rows and one already computed
maximum are value arguments. Every original cell/leaf/sheet entry is
materialized once; all incident sides subsequently read that same value.
-/
def preparePrimitives {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) (models : Refinement.Coordinates.LeafModels leafCoordinates
      sources current start) (paid : Refinements contacts models tolerance) :=
  Refinement.Coordinates.prepareLeafPrimitives rows models paid.index

/-- The first fixed global refinement pays its actual query at the saved primitive index. -/
theorem first_inverse_error_le (paid : Refinements contacts models tolerance)
    (ordered : sources.depth ≤ chosenDepth) (index : Fin contacts.count) (sheet : Fin degree.value)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : (contacts.get index).QueryPair sheet time unit) (stage : Nat)
    (later : (paid.get index sheet).1.clock.stage ≤ stage) :
    normSq ((((contacts.get index).firstModel models sheet).2.val.aligned.model.refinePower
      ((contacts.get index).firstModel models sheet).2.val.aligned.scalars.inverse
      ((contacts.get index).firstModel models sheet).2.val.aligned.scalars.inverseData.property paid.index).value.eval
        (actual.firstQuery.input.sample 0) - (actual.firstQuery.geometric.sample stage)⁻¹) ≤ tolerance :=
  (paid.get index sheet).1.inverse_error_le_of_ge actual.firstQuery
    ((contacts.get index).first_inside models ordered sheet actual) stage later paid.index
    (paid.first_le_index index sheet)

/-- The second fixed global refinement pays its own independently staged query at the same global primitive index. -/
theorem last_inverse_error_le (paid : Refinements contacts models tolerance)
    (ordered : sources.depth ≤ chosenDepth) (index : Fin contacts.count) (sheet : Fin degree.value)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : (contacts.get index).QueryPair sheet time unit) (stage : Nat)
    (later : (paid.get index sheet).2.clock.stage ≤ stage) :
    normSq ((((contacts.get index).lastModel models sheet).2.val.aligned.model.refinePower
      ((contacts.get index).lastModel models sheet).2.val.aligned.scalars.inverse
      ((contacts.get index).lastModel models sheet).2.val.aligned.scalars.inverseData.property paid.index).value.eval
        (actual.lastQuery.input.sample 0) - (actual.lastQuery.geometric.sample stage)⁻¹) ≤ tolerance :=
  (paid.get index sheet).2.inverse_error_le_of_ge actual.lastQuery
    ((contacts.get index).last_inside models ordered sheet actual) stage later paid.index
    (paid.last_le_index index sheet)

end Refinements

end Contacts

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
