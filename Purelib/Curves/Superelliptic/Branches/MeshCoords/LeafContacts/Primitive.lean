module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts
public import Purelib.Curves.Superelliptic.Branches.OrdinaryPrimitives.Payment
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Original internal signed contacts read both shared whole-leaf primitives at one fixed stage. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Roots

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

variable (contacts : coordinates.InternalContacts) (face : Fin faces.regulars.length)
  (index : Fin (contacts.get face).geometry.pairs.length) {rows : curve.RowPolynomials coefficients}
  {models : LeafModels coordinates sources current start} {stage : Nat}

/-- Read the earlier retained Model's original complete polynomial and primitive at the common stage. -/
@[expose] def firstPrimitive (primitives : LeafPrimitives rows models stage) (sheet : Fin degree.value) :
    rows.BoundaryPrimitive (contacts.firstModel face index models sheet).2.val stage :=
  let position := ((contacts.get face).get index).2.firstPosition sheet
  ((primitives.get face).get position.1).get position.2.1

/-- Read the later retained Model's original primitive at the actual transported sheet and common stage. -/
@[expose] def lastPrimitive (primitives : LeafPrimitives rows models stage) (sheet : Fin degree.value) :
    rows.BoundaryPrimitive (contacts.lastModel face index models sheet).2.val stage :=
  let position := ((contacts.get face).get index).2.lastPosition sheet
  ((primitives.get face).get position.1).get position.2.1

variable {tolerance : Fraction.Rational}

/-- Read the first original leaf and sheet's saved reciprocal payment from the common bank. -/
@[expose] def firstPayment (paid : LeafRefinements models tolerance) (sheet : Fin degree.value) :=
  paid.get face (((contacts.get face).get index).2.firstPosition sheet)

/-- Read the second original leaf's saved payment at its actual transported sheet. -/
@[expose] def lastPayment (paid : LeafRefinements models tolerance) (sheet : Fin degree.value) :=
  paid.get face (((contacts.get face).get index).2.lastPosition sheet)

/-- The two actual internal queries meet their paid reciprocal errors from the same common primitive stage.

The original opposite clocks and transported sheet determine both queries.
Each observation retains its own floor from the saved payment of its Model.
-/
theorem inverse_errors_le (paid : LeafRefinements models tolerance)
    (primitives : LeafPrimitives rows models paid.stage) (ordered : sources.depth ≤ chosenDepth)
    (sheet : Fin degree.value) {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (queries : ((contacts.get face).get index).2.QueriesAt sheet time unit) (firstClock lastClock : Nat)
    (firstLater : (contacts.firstPayment face index paid sheet).clock.stage ≤ firstClock)
    (lastLater : (contacts.lastPayment face index paid sheet).clock.stage ≤ lastClock) :
    normSq ((contacts.firstPrimitive face index primitives sheet).model.value.eval
        (queries.firstQuery.input.sample 0) -
      (queries.firstQuery.geometric.sample firstClock)⁻¹) ≤ tolerance ∧
    normSq ((contacts.lastPrimitive face index primitives sheet).model.value.eval
        (queries.lastQuery.input.sample 0) -
      (queries.lastQuery.geometric.sample lastClock)⁻¹) ≤ tolerance :=
  let contact := ((contacts.get face).get index).2
  let inside := contacts.inside face index models ordered sheet queries
  ⟨paid.inverse_error_le primitives face (contact.firstPosition sheet) queries.firstQuery
      inside.1 firstClock firstLater,
    paid.inverse_error_le primitives face (contact.lastPosition sheet) queries.lastQuery
      inside.2 lastClock lastLater⟩

end PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
