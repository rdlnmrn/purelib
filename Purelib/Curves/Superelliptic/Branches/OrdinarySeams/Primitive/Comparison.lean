module

public import Purelib.Curves.Superelliptic.Branches.OrdinarySeams.Primitive.Payment
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

open Purelib.Roots

/-! Full saved-row coefficient and increment bounds for retained exterior primitives. -/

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

namespace Contacts.Refinements

variable {contacts : Contacts sewing leafCoordinates retained}
  {models : Refinement.Coordinates.LeafModels leafCoordinates sources current start}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {paid : Refinements contacts models tolerance}

namespace Primitives

/-- The same fixed full mixed primitives have a uniform coefficient gap on the whole actual retained contact edge.

The actual supplied query pair keeps both independent output owners. One
saved Comparison chooses independent stages above their original floors.
Whole-leaf containment and the common stored primitive index pay both
Model errors; all original rows and reciprocal powers remain in the gap.
-/
theorem coefficient_gap_le (primitives : Primitives rows paid)
    {index : Fin contacts.count} {sheet : Fin degree.value}
    (coefficient : CoefficientPayment rows paid index sheet)
    (ordered : sources.depth ≤ chosenDepth) (positive : 0 < tolerance)
    {time : Fraction.Rational} {unit : 0 ≤ time ∧ time ≤ 1}
    (actual : (contacts.get index).QueryPair sheet time unit)
    (observed : coefficient.Observation actual) :
    normSq ((primitives.first index sheet).polynomial.eval (actual.firstQuery.input.sample 0) -
      (primitives.last index sheet).polynomial.eval (actual.firstQuery.input.sample 0)) ≤
      12 * coefficient.bound * tolerance := by
  let contact := contacts.get index
  let firstPrepared := (contact.firstModel models sheet).2.val
  let lastPrepared := (contact.lastModel models sheet).2.val
  let payment := paid.get index sheet
  let first := primitives.first index sheet
  let last := primitives.last index sheet
  let point := actual.firstQuery.input.sample 0
  let firstY := observed.2.1.val
  let lastY := observed.2.2.val
  have domains := And.intro (contact.first_inside models ordered sheet actual)
    (contact.last_inside models ordered sheet actual)
  have firstLower : payment.1.lower ≤ normSq firstY :=
    (payment.1.reading_lower actual.firstQuery domains.1 observed.1.leftIndex observed.1.left_ge).trans_eq
      (congrArg normSq observed.2.1.property).symm
  have lastLower : payment.2.lower ≤ normSq lastY :=
    (payment.2.reading_lower actual.lastQuery domains.2 observed.1.rightIndex observed.1.right_ge).trans_eq
      (congrArg normSq observed.2.2.property).symm
  have firstRaw := paid.first_inverse_error_le ordered index sheet actual
    observed.1.leftIndex observed.1.left_ge
  have firstModelRead := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial firstPrepared.aligned.domain.2.val degree =>
      normSq (model.value.eval point - (actual.firstQuery.geometric.sample observed.1.leftIndex)⁻¹))
    first.1.property
  have firstError : normSq (first.model.value.eval point - firstY⁻¹) ≤ tolerance :=
    (congrArg (fun root : Canonical => normSq (first.model.value.eval point - root⁻¹))
      observed.2.1.property).trans_le (firstModelRead.trans_le firstRaw)
  have lastRaw := paid.last_inverse_error_le ordered index sheet actual
    observed.1.rightIndex observed.1.right_ge
  have lastModelRead := congrArg
    (fun model : InverseRootPolynomial.Model curve.polynomial lastPrepared.aligned.domain.2.val degree =>
      normSq (model.value.eval (actual.lastQuery.input.sample 0) -
        (actual.lastQuery.geometric.sample observed.1.rightIndex)⁻¹)) last.1.property
  have lastPointRead := congrArg (fun position : Canonical =>
    normSq (last.model.value.eval position -
      (actual.lastQuery.geometric.sample observed.1.rightIndex)⁻¹)) actual.input_point_eq
  have lastError : normSq (last.model.value.eval point - lastY⁻¹) ≤ tolerance :=
    (congrArg (fun root : Canonical => normSq (last.model.value.eval point - root⁻¹))
      observed.2.2.property).trans_le (lastPointRead.trans_le (lastModelRead.trans_le lastRaw))
  have lastInside := (congrArg lastPrepared.aligned.domain.2.val.Contains actual.input_point_eq).mpr domains.2
  have firstBound := (first.model_normSq_le domains.1).trans
    (Curve.RowPolynomials.SeamCoefficientPayment.first_le_radius coefficient)
  have lastBound := (last.model_normSq_le lastInside).trans
    (Curve.RowPolynomials.SeamCoefficientPayment.last_le_radius coefficient)
  exact Curve.RowPolynomials.MixedPrimitive.seam_coefficient_gap_le first last coefficient observed positive point
    domains.1 payment.1.1.property.2 payment.2.1.property.2 firstLower lastLower firstBound lastBound
    firstError lastError

/-- Fixed original primitive increments obey the paid full-row bound over the entire retained signed contact edge.

Each rational point prepares its actual query pair from the original two
inverse banks, then one Comparison above the saved independent floors.
The selected stages may vary with the point. A uniform scalar bound on
these fixed polynomials is what the original finite segment theorem uses.
-/
theorem increment_gap_le (primitives : Primitives rows paid)
    {index : Fin contacts.count} {sheet : Fin degree.value}
    (coefficient : CoefficientPayment rows paid index sheet)
    (ordered : sources.depth ≤ chosenDepth) (positive : 0 < tolerance)
    {first last : Fraction.Rational} (firstUnit : 0 ≤ first ∧ first ≤ 1) (lastUnit : 0 ≤ last ∧ last ≤ 1) :
    normSq (((primitives.first index sheet).primitive.value.eval
          (Affine.line (contacts.get index).origin (contacts.get index).direction first) -
        (primitives.first index sheet).primitive.value.eval
          (Affine.line (contacts.get index).origin (contacts.get index).direction last)) -
      ((primitives.last index sheet).primitive.value.eval
          (Affine.line (contacts.get index).origin (contacts.get index).direction first) -
        (primitives.last index sheet).primitive.value.eval
          (Affine.line (contacts.get index).origin (contacts.get index).direction last))) ≤
      24 * coefficient.bound * tolerance * normSq (contacts.get index).direction * (first - last) ^ 2 := by
  let contact := contacts.get index
  let firstPrimitive := primitives.first index sheet
  let lastPrimitive := primitives.last index sheet
  have estimate (parameter : Fraction.Rational) (parameterUnit : 0 ≤ parameter ∧ parameter ≤ 1) :
      ((contact.firstModel models sheet).2.val.aligned.domain.2.val.Contains
          (Affine.line contact.origin contact.direction parameter)) ∧
      ((contact.lastModel models sheet).2.val.aligned.domain.2.val.Contains
          (Affine.line contact.origin contact.direction parameter)) ∧
      normSq (firstPrimitive.polynomial.eval (Affine.line contact.origin contact.direction parameter) -
        lastPrimitive.polynomial.eval (Affine.line contact.origin contact.direction parameter)) ≤
          12 * coefficient.bound * tolerance := by
    let actual := ContactAt.preparePoint cells refined exteriors sewing leafCoordinates retained
      (Fin.cast contacts.count_eq index) contact sheet parameter parameterUnit
    let observed := coefficient.prepareObservation actual
    have pointRead := contact.point_read sheet actual
    have lastRead := actual.input_point_eq.symm.trans pointRead
    have firstInside := (congrArg
      (contact.firstModel models sheet).2.val.aligned.domain.2.val.Contains pointRead).mp
        (contact.first_inside models ordered sheet actual)
    have lastInside := (congrArg
      (contact.lastModel models sheet).2.val.aligned.domain.2.val.Contains lastRead).mp
        (contact.last_inside models ordered sheet actual)
    have original := primitives.coefficient_gap_le coefficient ordered positive actual observed
    have bound := (congrArg (fun point : Canonical =>
      normSq (firstPrimitive.polynomial.eval point - lastPrimitive.polynomial.eval point)) pointRead).symm.trans_le
        original
    exact ⟨firstInside, lastInside, bound⟩
  exact Curve.RowPolynomials.MixedPrimitive.seam_increment_gap_le firstPrimitive lastPrimitive
    contact.origin contact.direction coefficient.bound tolerance estimate firstUnit lastUnit

end Primitives

end Contacts.Refinements

end PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
