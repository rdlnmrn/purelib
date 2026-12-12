module

import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Offset
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Oriented primitive anchors at actual ordinary exterior signed contacts. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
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

variable {stage : Nat}

/-- Both actual common-stage primitive start values at the retained exterior contact. -/
@[expose] def Offset (primitives : Refinement.Coordinates.LeafPrimitives rows models stage)
    (sheet : Fin degree.value) : Type :=
  MixedPrimitive.SeamOffset (contact.firstLeafPrimitive primitives sheet)
    (contact.lastLeafPrimitive primitives sheet) contact.origin

/-- Cache the actual oriented start difference using the two saved exterior primitives. -/
def prepareOffset (primitives : Refinement.Coordinates.LeafPrimitives rows models stage)
    (sheet : Fin degree.value) : contact.Offset primitives sheet :=
  MixedPrimitive.prepareSeamOffset (contact.firstLeafPrimitive primitives sheet)
    (contact.lastLeafPrimitive primitives sheet) contact.origin

/-- The retained exterior anchor controls the same fixed primitives along the entire signed side.

The original exterior increment law compares the same saved polynomial
values from the common primitive stage, with the signed start at clock zero.
-/
theorem offset_drift_le {paid : Refinement.Coordinates.LeafRefinements models tolerance}
    {primitives : Refinement.Coordinates.LeafPrimitives rows models paid.stage} (ordered : sources.depth ≤ chosenDepth)
    {sheet : Fin degree.value} (offset : contact.Offset primitives sheet)
    (coefficient : contact.CoefficientPayment rows paid sheet) (positive : 0 < tolerance)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    normSq ((contact.firstLeafPrimitive primitives sheet).primitive.value.eval
        (Affine.line contact.origin contact.direction time) -
      (offset.2.2.val + (contact.lastLeafPrimitive primitives sheet).primitive.value.eval
        (Affine.line contact.origin contact.direction time))) ≤
      24 * SeamCoefficientPayment.bound coefficient * tolerance * normSq contact.direction * time ^ 2 :=
  MixedPrimitive.SeamOffset.drift_le offset contact.direction
    (24 * SeamCoefficientPayment.bound coefficient * tolerance * normSq contact.direction)
    time (contact.increment_gap_le primitives ordered coefficient positive (first := time) (last := 0) unit (by decide))

end ContactAt

namespace Contacts

variable (contacts : Contacts sewing leafCoordinates retained)
  {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {stage : Nat}

/-- One oriented start difference at every original exterior contact and incoming sheet.

The original contact index and sheet transport determine both endpoint
primitive reads, including each distinct contact of the same two leaves.
-/
@[expose] def LeafOffsets (primitives : Refinement.Coordinates.LeafPrimitives rows models stage) : Type 2 :=
  DependentVector fun index : Fin contacts.count =>
    DependentVector fun sheet : Fin degree.value => (contacts.get index).Offset primitives sheet

/-- Materialize the ordered exterior anchor bank from the actual common-stage primitive bank. -/
def prepareLeafOffsets (primitives : Refinement.Coordinates.LeafPrimitives rows models stage) :
    contacts.LeafOffsets primitives :=
  let count := contacts.count
  let sheets := degree.value
  DependentVector.ofFn (size := count) fun index =>
    let original := contacts.get index
    DependentVector.ofFn (size := sheets) fun sheet => original.prepareOffset primitives sheet

end Contacts

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
