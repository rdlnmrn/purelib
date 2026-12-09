module

public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
public import Purelib.RootIsolation.Power.MeshCoords.InverseModel.Payment

/-! # Compare retained whole-leaf coefficients at a shared actual query point -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Geometry.Rational
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial
open Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation.Power.Frame.Preparation.Region (Budget)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (Coordinates)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates (QueryAt FaceIndex)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt (BoundaryPreparation)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates.QueryAt.BoundaryPreparation
  (RefinementBudget)
open Purelib.Riemann.Normalization

variable {degree : Nat.Positive.RootDegree} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve degree.value DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients}
  {baseAmbient : Box} {cell : Geometry.Grid.ClearGrid.Cell curve.polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance curve.polynomial cell.box}
  {firstBudget lastBudget : Budget cell clearance degree}
  {firstMesh : Mesh firstBudget} {lastMesh : Mesh lastBudget}
  {firstCoordinates : Coordinates firstMesh} {lastCoordinates : Coordinates lastMesh}
  {firstPosition : FaceIndex firstCoordinates} {lastPosition : FaceIndex lastCoordinates}
  {u v s t : Fraction.Rational}
  {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
  {sUnit : 0 ≤ s ∧ s ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}
  {firstAnchor : QueryAt firstBudget firstMesh firstCoordinates firstPosition u v uUnit vUnit}
  {lastAnchor : QueryAt lastBudget lastMesh lastCoordinates lastPosition s t sUnit tUnit}
  {firstCurrent firstStart lastCurrent lastStart : Nat}
  {first : BoundaryPreparation firstAnchor firstCurrent firstStart}
  {last : BoundaryPreparation lastAnchor lastCurrent lastStart}
  {firstStage lastStage : Nat}
  {firstTolerance lastTolerance tolerance : Fraction.Rational}

set_option cleanup.letToHave false in
/-- The actual whole-leaf mixed coefficients agree within the paid comparison tolerance at a shared point.

Each primitive uses its own saved boundary Model, whole-leaf queries and
stage floors. The supplied root equivalence compares those same output
programs, including when their original sheet labels lie in different meshes.
-/
public theorem coefficient_gap_at (firstMixed : rows.BoundaryPrimitive first firstStage)
    (lastMixed : rows.BoundaryPrimitive last lastStage)
    (firstPaid : RefinementBudget first firstTolerance) (lastPaid : RefinementBudget last lastTolerance)
    (firstRefined : firstPaid.refinement.stage ≤ firstStage) (lastRefined : lastPaid.refinement.stage ≤ lastStage)
    (firstAfforded : firstTolerance ≤ tolerance) (lastAfforded : lastTolerance ≤ tolerance)
    (positive : 0 < tolerance)
    (comparison : rows.SeamCoefficientPayment first.aligned.domain.2.val first.region.bound last.region.bound
      firstPaid.lower lastPaid.lower tolerance)
    {firstHalf lastHalf : Fin 2} {a b c d : Fraction.Rational}
    {aUnit : 0 ≤ a ∧ a ≤ 1} {bUnit : 0 ≤ b ∧ b ≤ 1}
    {cUnit : 0 ≤ c ∧ c ≤ 1} {dUnit : 0 ≤ d ∧ d ≤ 1}
    (firstQuery : QueryAt firstBudget firstMesh firstCoordinates (firstPosition.1, firstPosition.2.1, firstHalf)
      a b aUnit bUnit)
    (lastQuery : QueryAt lastBudget lastMesh lastCoordinates (lastPosition.1, lastPosition.2.1, lastHalf)
      c d cUnit dUnit)
    (samePoint : firstQuery.input.sample 0 = lastQuery.input.sample 0)
    (sameSheet : Equivalent firstQuery.geometric.toApproximation lastQuery.geometric.toApproximation)
    (firstInside : first.aligned.domain.2.val.Contains (firstQuery.input.sample 0))
    (lastInside : last.aligned.domain.2.val.Contains (lastQuery.input.sample 0)) :
    normSq (firstMixed.polynomial.eval (firstQuery.input.sample 0) -
      lastMixed.polynomial.eval (firstQuery.input.sample 0)) ≤ 12 * comparison.bound * tolerance := by
  let observed := comparison.prepareObservation sameSheet firstPaid.clock.stage lastPaid.clock.stage
  let point := firstQuery.input.sample 0
  let lastPoint := lastQuery.input.sample 0
  let firstClock := observed.1.leftIndex
  let lastClock := observed.1.rightIndex
  let firstValue := observed.2.1.val
  let lastValue := observed.2.2.val
  have firstLower : firstPaid.lower ≤ normSq firstValue :=
    (firstPaid.reading_lower firstQuery firstInside firstClock observed.1.left_ge).trans_eq
      (congrArg normSq observed.2.1.property).symm
  have lastLower : lastPaid.lower ≤ normSq lastValue :=
    (lastPaid.reading_lower lastQuery lastInside lastClock observed.1.right_ge).trans_eq
      (congrArg normSq observed.2.2.property).symm
  have firstRaw := firstPaid.inverse_error_le_of_ge firstQuery firstInside firstClock observed.1.left_ge
    firstStage firstRefined
  have lastRaw := lastPaid.inverse_error_le_of_ge lastQuery lastInside lastClock observed.1.right_ge
    lastStage lastRefined
  have firstError : normSq (firstMixed.model.value.eval point - firstValue⁻¹) ≤ tolerance :=
    (congrArg₂ (fun (model : InverseRootPolynomial.Model curve.polynomial first.aligned.domain.2.val degree)
        (root : Canonical) => normSq (model.value.eval point - root⁻¹))
      firstMixed.1.property observed.2.1.property).trans_le (firstRaw.trans firstAfforded)
  have lastError : normSq (lastMixed.model.value.eval point - lastValue⁻¹) ≤ tolerance :=
    (congrArg (fun base => normSq (lastMixed.model.value.eval base - lastValue⁻¹)) samePoint).trans_le
      ((congrArg₂ (fun (model : InverseRootPolynomial.Model curve.polynomial last.aligned.domain.2.val degree)
          (root : Canonical) => normSq (model.value.eval lastPoint - root⁻¹))
        lastMixed.1.property observed.2.2.property).trans_le (lastRaw.trans lastAfforded))
  exact MixedPrimitive.seam_coefficient_gap_le firstMixed lastMixed comparison observed positive point firstInside
    firstPaid.lowerData.property.2 lastPaid.lowerData.property.2 firstLower lastLower
    ((firstMixed.model_normSq_le firstInside).trans comparison.first_le_radius)
    ((lastMixed.model_normSq_le ((congrArg last.aligned.domain.2.val.Contains samePoint).mpr lastInside)).trans
      comparison.last_le_radius) firstError lastError

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive
