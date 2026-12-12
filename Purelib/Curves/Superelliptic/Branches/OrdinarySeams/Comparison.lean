module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Comparison.Payment
public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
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

/-- The two actual whole-row polynomials obey the paid coefficient gap at an original signed query point.

The shared primitive stage and both independent observation floors come
from the saved Model payments. The bound uses the actual retained Y pair.
-/
theorem coefficient_gap_le {paid : Refinement.Coordinates.LeafRefinements models tolerance}
    (primitives : Refinement.Coordinates.LeafPrimitives rows models paid.stage) (ordered : sources.depth ≤ chosenDepth)
    {sheet : Fin degree.value} (coefficient : contact.CoefficientPayment rows paid sheet)
    (positive : 0 < tolerance)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1} (actual : contact.QueryPair sheet time unit)
    (observed : contact.Observation coefficient actual) :
    normSq ((contact.firstLeafPrimitive primitives sheet).polynomial.eval (actual.firstQuery.input.sample 0) -
      (contact.lastLeafPrimitive primitives sheet).polynomial.eval (actual.firstQuery.input.sample 0)) ≤
      12 * SeamCoefficientPayment.bound coefficient * tolerance := by
  let first := contact.firstLeafPrimitive primitives sheet
  let last := contact.lastLeafPrimitive primitives sheet
  let lastModel := (contact.lastModel models sheet).2.val
  let payment := contact.leafPayments paid sheet
  let firstPaid := payment.1
  let lastPaid := payment.2
  have domains := And.intro (contact.first_inside models ordered sheet actual)
    (contact.last_inside models ordered sheet actual)
  have firstLower :=
    (firstPaid.reading_lower actual.firstQuery domains.1 observed.1.leftIndex observed.1.left_ge).trans_eq
      (congrArg normSq observed.2.1.property).symm
  have lastLower :=
    (lastPaid.reading_lower actual.lastQuery domains.2 observed.1.rightIndex observed.1.right_ge).trans_eq
      (congrArg normSq observed.2.2.property).symm
  have errors := contact.leaf_inverse_errors_le paid primitives ordered sheet actual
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
theorem increment_gap_le {paid : Refinement.Coordinates.LeafRefinements models tolerance}
    (primitives : Refinement.Coordinates.LeafPrimitives rows models paid.stage) (ordered : sources.depth ≤ chosenDepth)
    {sheet : Fin degree.value} (coefficient : contact.CoefficientPayment rows paid sheet)
    (positive : 0 < tolerance)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq (((contact.firstLeafPrimitive primitives sheet).primitive.value.eval
          (Affine.line contact.origin contact.direction first) -
        (contact.firstLeafPrimitive primitives sheet).primitive.value.eval
          (Affine.line contact.origin contact.direction last)) -
      ((contact.lastLeafPrimitive primitives sheet).primitive.value.eval
          (Affine.line contact.origin contact.direction first) -
        (contact.lastLeafPrimitive primitives sheet).primitive.value.eval
          (Affine.line contact.origin contact.direction last))) ≤
      24 * SeamCoefficientPayment.bound coefficient * tolerance *
        normSq contact.direction * (first - last) ^ 2 := by
  let firstPrimitive := contact.firstLeafPrimitive primitives sheet
  let lastPrimitive := contact.lastLeafPrimitive primitives sheet
  let firstModel := (contact.firstModel models sheet).2.val
  let lastModel := (contact.lastModel models sheet).2.val
  refine MixedPrimitive.seam_increment_gap_le firstPrimitive lastPrimitive
    contact.origin contact.direction (SeamCoefficientPayment.bound coefficient)
    tolerance ?_ firstUnit lastUnit
  intro parameter parameterUnit
  let actual := ContactAt.preparePoint cells refined exteriors sewing leafCoordinates retained
    candidateIndex contact sheet parameter parameterUnit
  let observed := contact.prepareObservation coefficient actual
  have pointRead := contact.point_read sheet actual
  have domains := And.intro (contact.first_inside models ordered sheet actual)
    (contact.last_inside models ordered sheet actual)
  have firstInside := (congrArg firstModel.aligned.domain.2.val.Contains pointRead).mp domains.1
  have lastInside := (congrArg lastModel.aligned.domain.2.val.Contains (actual.input_point_eq.symm.trans pointRead)).mp
    domains.2
  have original := contact.coefficient_gap_le primitives ordered coefficient positive actual observed
  have bound := (congrArg (fun point : Canonical => normSq (firstPrimitive.polynomial.eval point -
    lastPrimitive.polynomial.eval point)) pointRead).symm.trans_le original
  exact ⟨firstInside, lastInside, bound⟩

end ContactAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
