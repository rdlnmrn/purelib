module

public import Purelib.Curves.Superelliptic.Branches.MeshCoords.LeafContacts.Comparison.Payment
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! Complete saved-row coefficient and increment bounds at the paid ordinary primitive stage. -/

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

variable (contacts : coordinates.InternalContacts) (face : Fin faces.regulars.length)
  (index : Fin (contacts.get face).geometry.pairs.length) {rows : curve.RowPolynomials coefficients}
  {models : LeafModels coordinates sources current start} {tolerance : Fraction.Rational}

/-- The two actual whole-row polynomials obey the paid coefficient gap at an original signed query point.

The shared primitive stage and both independent observation floors come
from the saved Model payments. The bound uses the actual retained Y pair.
-/
theorem coefficient_gap_le {paid : LeafRefinements models tolerance}
    (primitives : LeafPrimitives rows models paid.stage) (ordered : sources.depth ≤ chosenDepth)
    {sheet : Fin degree.value} (coefficient : contacts.CoefficientPayment face index rows paid sheet)
    (positive : 0 < tolerance)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : ((contacts.get face).get index).2.QueriesAt sheet time unit)
    (observed : contacts.Observation face index coefficient actual) :
    normSq ((contacts.firstPrimitive face index primitives sheet).polynomial.eval (actual.firstQuery.input.sample 0) -
      (contacts.lastPrimitive face index primitives sheet).polynomial.eval (actual.firstQuery.input.sample 0)) ≤
      12 * SeamCoefficientPayment.bound coefficient * tolerance := by
  let first := contacts.firstPrimitive face index primitives sheet
  let last := contacts.lastPrimitive face index primitives sheet
  let lastModel := (contacts.lastModel face index models sheet).2.val
  let firstPaid := contacts.firstPayment face index paid sheet
  let lastPaid := contacts.lastPayment face index paid sheet
  have domains := contacts.inside face index models ordered sheet actual
  have firstLower :=
    (firstPaid.reading_lower actual.firstQuery domains.1 observed.1.leftIndex observed.1.left_ge).trans_eq
      (congrArg normSq observed.2.1.property).symm
  have lastLower :=
    (lastPaid.reading_lower actual.lastQuery domains.2 observed.1.rightIndex observed.1.right_ge).trans_eq
      (congrArg normSq observed.2.2.property).symm
  have errors := contacts.inverse_errors_le face index paid primitives ordered sheet actual
    observed.1.leftIndex observed.1.rightIndex observed.1.left_ge observed.1.right_ge
  have firstError := (congrArg (fun root : Canonical =>
    normSq (first.model.value.eval (actual.firstQuery.input.sample 0) - root⁻¹))
      observed.2.1.property).trans_le errors.1
  have lastError := (congrArg₂ (fun point (root : Canonical) =>
    normSq (last.model.value.eval point - root⁻¹)) actual.input_point_eq observed.2.2.property).trans_le errors.2
  have lastInside := (congrArg lastModel.aligned.domain.2.val.Contains actual.input_point_eq).mpr domains.2
  have firstBound := (first.model_normSq_le domains.1).trans
    (SeamCoefficientPayment.first_le_radius coefficient)
  have lastBound := (last.model_normSq_le lastInside).trans
    (SeamCoefficientPayment.last_le_radius coefficient)
  exact MixedPrimitive.seam_coefficient_gap_le first last coefficient observed positive
    (actual.firstQuery.input.sample 0) domains.1 firstPaid.1.property.2 lastPaid.1.property.2 firstLower lastLower
    firstBound lastBound firstError lastError

/-- The same fixed full-row primitives obey the increment bound along the whole actual signed side.

Each point of the side uses its original paired query and independently
paid observation. The fixed full-row coefficient bound pays the original
finite segment increment theorem at both requested clocks.
-/
theorem increment_gap_le {paid : LeafRefinements models tolerance}
    (primitives : LeafPrimitives rows models paid.stage) (ordered : sources.depth ≤ chosenDepth)
    {sheet : Fin degree.value} (coefficient : contacts.CoefficientPayment face index rows paid sheet)
    (positive : 0 < tolerance)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq (((contacts.firstPrimitive face index primitives sheet).primitive.value.eval
          (Affine.line (contacts.origin face index) (contacts.direction face index) first) -
        (contacts.firstPrimitive face index primitives sheet).primitive.value.eval
          (Affine.line (contacts.origin face index) (contacts.direction face index) last)) -
      ((contacts.lastPrimitive face index primitives sheet).primitive.value.eval
          (Affine.line (contacts.origin face index) (contacts.direction face index) first) -
        (contacts.lastPrimitive face index primitives sheet).primitive.value.eval
          (Affine.line (contacts.origin face index) (contacts.direction face index) last))) ≤
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq (contacts.direction face index) * (first - last) ^ 2 := by
  let firstPrimitive := contacts.firstPrimitive face index primitives sheet
  let lastPrimitive := contacts.lastPrimitive face index primitives sheet
  let firstModel := (contacts.firstModel face index models sheet).2.val
  let lastModel := (contacts.lastModel face index models sheet).2.val
  refine MixedPrimitive.seam_increment_gap_le firstPrimitive lastPrimitive
    (contacts.origin face index) (contacts.direction face index) (SeamCoefficientPayment.bound coefficient)
    tolerance ?_ firstUnit lastUnit
  intro parameter parameterUnit
  let actual := preparePoint cells refined coordinates contacts face index sheet parameter parameterUnit
  let observed := contacts.prepareObservation face index coefficient actual
  have pointRead := contacts.point_read face index sheet actual
  have domains := contacts.inside face index models ordered sheet actual
  have firstInside := (congrArg firstModel.aligned.domain.2.val.Contains pointRead).mp domains.1
  have lastInside := (congrArg lastModel.aligned.domain.2.val.Contains (actual.input_point_eq.symm.trans pointRead)).mp
    domains.2
  have original := contacts.coefficient_gap_le face index primitives ordered coefficient positive actual observed
  have bound := (congrArg (fun point : Canonical => normSq (firstPrimitive.polynomial.eval point -
    lastPrimitive.polynomial.eval point)) pointRead).symm.trans_le original
  exact ⟨firstInside, lastInside, bound⟩

end PuncturedFaces.CellMeshes.Refinement.Coordinates.InternalContacts

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
