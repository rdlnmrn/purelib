module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.InverseModel
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Exterior signed contacts use the same common bank of the actual ordinary Models. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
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

/-- Read the two original single-Model payments at an actual exterior contact's transported positions. -/
@[expose] def leafPayments (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (paid : Refinement.Coordinates.LeafRefinements models tolerance) (sheet : Fin degree.value) :
    contact.RefinementPayments models sheet tolerance :=
  let candidate := sewing.candidateAt candidateIndex
  ⟨paid.get candidate.first.face (contact.firstModelPosition sheet),
    paid.get candidate.last.face (contact.lastModelPosition sheet)⟩

/-- Read this exterior contact's first original primitive at a supplied common Model stage. -/
@[expose] def firstLeafPrimitive (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    {stage : Nat} (primitives : Refinement.Coordinates.LeafPrimitives rows models stage) (sheet : Fin degree.value) :
    rows.BoundaryPrimitive (contact.firstModel models sheet).2.val stage :=
  let position := contact.firstModelPosition sheet
  ((primitives.get (sewing.candidateAt candidateIndex).first.face).get position.1).get position.2.1

/-- Read the actual opposite-sheet primitive at the same supplied common Model stage. -/
@[expose] def lastLeafPrimitive (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    {stage : Nat} (primitives : Refinement.Coordinates.LeafPrimitives rows models stage) (sheet : Fin degree.value) :
    rows.BoundaryPrimitive (contact.lastModel models sheet).2.val stage :=
  let position := contact.lastModelPosition sheet
  ((primitives.get (sewing.candidateAt candidateIndex).last.face).get position.1).get position.2.1

/-- The actual exterior queries meet their original paid reciprocal tolerance at the common Model stage.

The first and last readings retain their independent saved observation
floors. The complete primitives use the same stage as the internal contacts.
-/
theorem leaf_inverse_errors_le (contact : ContactAt sewing leafCoordinates retained candidateIndex)
    (paid : Refinement.Coordinates.LeafRefinements models tolerance)
    (primitives : Refinement.Coordinates.LeafPrimitives rows models paid.stage)
    (ordered : sources.depth ≤ chosenDepth) (sheet : Fin degree.value)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1} (actual : contact.QueryPair sheet time unit)
    (firstClock lastClock : Nat) (firstLater : (contact.leafPayments paid sheet).1.clock.stage ≤ firstClock)
    (lastLater : (contact.leafPayments paid sheet).2.clock.stage ≤ lastClock) :
    normSq ((contact.firstLeafPrimitive primitives sheet).model.value.eval (actual.firstQuery.input.sample 0) -
      (actual.firstQuery.geometric.sample firstClock)⁻¹) ≤ tolerance ∧
    normSq ((contact.lastLeafPrimitive primitives sheet).model.value.eval (actual.lastQuery.input.sample 0) -
      (actual.lastQuery.geometric.sample lastClock)⁻¹) ≤ tolerance :=
  let candidate := sewing.candidateAt candidateIndex
  ⟨paid.inverse_error_le primitives candidate.first.face (contact.firstModelPosition sheet) actual.firstQuery
      (contact.first_inside models ordered sheet actual) firstClock firstLater,
    paid.inverse_error_le primitives candidate.last.face (contact.lastModelPosition sheet) actual.lastQuery
      (contact.last_inside models ordered sheet actual) lastClock lastLater⟩

end ContactAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
