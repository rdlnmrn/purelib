module

import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison
public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison.Payment
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Offset
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Oriented primitive anchors at actual ordinary internal signed contacts. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Curve.RowPolynomials
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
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

variable (contacts : coordinates.InternalContacts) (face : Fin faces.regulars.length)
  (index : Fin (contacts.get face).geometry.pairs.length) {rows : curve.RowPolynomials coefficients}
  {models : LeafModels coordinates sources current start} {tolerance : Fraction.Rational}

variable {stage : Nat}

/-- Both actual common-stage primitive start values at the retained same-cell contact. -/
@[expose] def Offset (primitives : LeafPrimitives rows models stage) (sheet : Fin degree.value) : Type :=
  MixedPrimitive.SeamOffset (contacts.firstPrimitive face index primitives sheet)
    (contacts.lastPrimitive face index primitives sheet) (contacts.origin face index)

/-- Cache the actual oriented start difference using the two saved same-cell primitives. -/
def prepareOffset (primitives : LeafPrimitives rows models stage) (sheet : Fin degree.value) :
    contacts.Offset face index primitives sheet :=
  MixedPrimitive.prepareSeamOffset (contacts.firstPrimitive face index primitives sheet)
    (contacts.lastPrimitive face index primitives sheet) (contacts.origin face index)

/-- The retained internal anchor controls the same fixed primitives along the entire signed side.

The original internal increment law compares the same saved polynomial
values from the common primitive stage, with the signed start at clock zero.
-/
theorem offset_drift_le {paid : LeafRefinements models tolerance}
    {primitives : LeafPrimitives rows models paid.stage} (ordered : sources.depth ≤ chosenDepth)
    {sheet : Fin degree.value} (offset : contacts.Offset face index primitives sheet)
    (coefficient : contacts.CoefficientPayment face index rows paid sheet) (positive : 0 < tolerance)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    normSq ((contacts.firstPrimitive face index primitives sheet).primitive.value.eval
        (Affine.line (contacts.origin face index) (contacts.direction face index) time) -
      (offset.2.2.val + (contacts.lastPrimitive face index primitives sheet).primitive.value.eval
        (Affine.line (contacts.origin face index) (contacts.direction face index) time))) ≤
      24 * SeamCoefficientPayment.bound coefficient * tolerance * normSq (contacts.direction face index) * time ^ 2 :=
  MixedPrimitive.SeamOffset.drift_le offset (contacts.direction face index)
    (24 * SeamCoefficientPayment.bound coefficient * tolerance * normSq (contacts.direction face index))
    time (contacts.increment_gap_le face index primitives ordered coefficient positive
      (first := time) (last := 0) unit (by decide))

/-- One oriented start difference at every original cell, internal side pair and incoming sheet.

The indices preserve the stored cell, pair and sheet order. Each entry
reads the original primitive selected by that contact's sheet transport.
-/
@[expose] def Offsets (primitives : LeafPrimitives rows models stage) : Type 3 :=
  DependentVector fun cell : Fin faces.regulars.length =>
    DependentVector fun pair : Fin (contacts.get cell).geometry.pairs.length =>
      DependentVector fun sheet : Fin degree.value => contacts.Offset cell pair primitives sheet

/-- Materialize the ordered internal anchor bank from the actual common-stage primitive bank. -/
def prepareOffsets (primitives : LeafPrimitives rows models stage) : contacts.Offsets primitives :=
  let count := faces.regulars.length
  let sheets := degree.value
  DependentVector.ofFn (size := count) fun cell =>
    let pairs := (contacts.get cell).geometry.pairs.length
    DependentVector.ofFn (size := pairs) fun pair =>
      DependentVector.ofFn (size := sheets) fun sheet => contacts.prepareOffset cell pair primitives sheet

end PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
