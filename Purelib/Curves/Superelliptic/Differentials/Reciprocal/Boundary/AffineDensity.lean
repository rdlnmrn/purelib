module

import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Boundary.Comparison
public import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Seam.Comparison
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.PaidReading

/-! # Positive affine density on a finer retained sheet -/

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
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
  (denseLipschitzBound normSq_eval_sub_eval_le_denseLipschitzBound normSq_of_paid_errors_le)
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
/-- The actual fine coefficient inherits a quarter of the saved positive quadrance on the same sheet.

The original center payment controls the saved coarse mixed polynomial.
Spatial variation stays in that polynomial's own box. The two retained
Models' separately paid stages compare at the actual shared query point.
-/
public theorem normSq_at_same_sheet_of_spatial_gap_le (firstMixed : rows.BoundaryPrimitive first firstStage)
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
    (lastInside : last.aligned.domain.2.val.Contains (lastQuery.input.sample 0))
    (center reading : Canonical) {epsilon lower : Fraction.Rational}
    (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1) (readingLower : lower ≤ normSq reading)
    (paid : epsilon * (2 * normSq reading + 3) < lower / 4)
    (centerError : normSq (firstMixed.polynomial.eval center - reading) ≤ epsilon ^ 2 / 2)
    (spaceError : normSq (firstMixed.polynomial.eval center -
      firstMixed.polynomial.eval (firstQuery.input.sample 0)) ≤ normSq reading / 64)
    (modelBudget : 12 * comparison.bound * tolerance ≤ normSq reading / 64) :
    normSq reading / 4 ≤ normSq (lastMixed.polynomial.eval (lastQuery.input.sample 0)) := by
  have modelError := coefficient_gap_at firstMixed lastMixed firstPaid lastPaid firstRefined lastRefined
    firstAfforded lastAfforded positive comparison firstQuery lastQuery samePoint sameSheet firstInside lastInside
  let point := firstQuery.input.sample 0
  have lowerBound := normSq_of_paid_errors_le reading (firstMixed.polynomial.eval center)
    (firstMixed.polynomial.eval point) (lastMixed.polynomial.eval point) epsilonPositive epsilonUnit readingLower paid
    centerError spaceError (modelError.trans modelBudget)
  exact lowerBound.trans_eq (congrArg (fun point => normSq (lastMixed.polynomial.eval point)) samePoint)

set_option cleanup.letToHave false in
/-- The actual fine coefficient inherits a quarter of the saved positive quadrance on the same sheet.

The original center payment controls the saved coarse mixed polynomial.
Spatial variation stays in that polynomial's own box. The two retained
Models' separately paid stages compare at the actual shared query point.
-/
public theorem normSq_at_same_sheet_le (firstMixed : rows.BoundaryPrimitive first firstStage)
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
    (lastInside : last.aligned.domain.2.val.Contains (lastQuery.input.sample 0))
    (center reading : Canonical) {epsilon lower : Fraction.Rational}
    (centerInside : first.aligned.domain.2.val.Contains center)
    (epsilonPositive : 0 < epsilon) (epsilonUnit : epsilon ≤ 1) (readingLower : lower ≤ normSq reading)
    (paid : epsilon * (2 * normSq reading + 3) < lower / 4)
    (centerError : normSq (firstMixed.polynomial.eval center - reading) ≤ epsilon ^ 2 / 2)
    (spaceError : denseLipschitzBound firstMixed.polynomial first.aligned.domain.2.val *
      normSq (center - firstQuery.input.sample 0) ≤ normSq reading / 64)
    (modelBudget : 12 * comparison.bound * tolerance ≤ normSq reading / 64) :
    normSq reading / 4 ≤ normSq (lastMixed.polynomial.eval (lastQuery.input.sample 0)) := by
  have spatial := (normSq_eval_sub_eval_le_denseLipschitzBound firstMixed.polynomial centerInside firstInside).trans
    spaceError
  exact normSq_at_same_sheet_of_spatial_gap_le firstMixed lastMixed firstPaid lastPaid firstRefined lastRefined
    firstAfforded lastAfforded positive comparison firstQuery lastQuery samePoint sameSheet firstInside lastInside
    center reading epsilonPositive epsilonUnit readingLower paid centerError spatial modelBudget

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BoundaryPrimitive
