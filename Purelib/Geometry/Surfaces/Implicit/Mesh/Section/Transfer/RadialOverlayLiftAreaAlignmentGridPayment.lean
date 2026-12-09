module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaAlignmentGridMeasure
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Transfer.RadialOverlayLiftAreaQuarterCached
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.TargetFace.Orientation
public import Purelib.Data.Fin.Check
import Purelib.Geometry.Plane.Point.RationalMap
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Fin.Balanced
import Purelib.Data.Fin
import Purelib.Data.Rat.Fraction.Order.Basic

/-! # Pay the original child curvature difference on its retained shared radial grid -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.PairedCellGrid.Inspection

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFinBalanced sumFinBalanced_eq sumFin_congr)
open Purelib.Data.Fin (Check divNat modNat)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open FaceLift (ConvexWeights)
open Projection (Placed)

variable {box : Box} {firstInput lastInput : SectionInput box} {equation : Sparse Rational 3}
  {first : Prepared firstInput equation} {last : Prepared lastInput equation} {center : Vector3 Rational}
  {points : Fin 3 → Vector3 Rational}
  {firstTarget : OverlapBoundary.Face first center} {lastTarget : OverlapBoundary.Face last center}
  {firstIndex : Fin first.flat.faceCount} {lastIndex : Fin last.flat.faceCount}
  {firstSpatial lastSpatial firstExtra lastExtra : Nat} {quarter : QuarterPeriod.Quadrature}
  {firstPlaced : Placed firstTarget points} {lastPlaced : Placed lastTarget points}
  {firstCount lastCount : Nat} {firstChildren : Fin firstCount → Fin 3 → Vector3 Rational}
  {lastChildren : Fin lastCount → Fin 3 → Vector3 Rational}
  {firstCoverRows : ∀ child, TargetFaceRows first firstIndex (firstChildren child)}
  {lastCoverRows : ∀ child, TargetFaceRows last lastIndex (lastChildren child)}
  {firstCover : TargetFaceRows.OrientedCoverage firstCoverRows}
  {lastCover : TargetFaceRows.OrientedCoverage lastCoverRows}
  {firstReading : CurvatureReading first firstSpatial firstExtra quarter}
  {lastReading : CurvatureReading last lastSpatial lastExtra quarter}
  {firstMass : firstCover.coverage.RadialMass (firstReading.faces.get firstIndex).2}
  {lastMass : lastCover.coverage.RadialMass (lastReading.faces.get lastIndex).2}
  {firstChild : Fin firstCount} {lastChild : Fin lastCount}
  {firstImage : ∀ corner, firstChildren firstChild corner = firstPlaced.2.targetImage.corner corner}
  {lastImage : ∀ corner, lastChildren lastChild corner = lastPlaced.2.targetImage.corner corner}

/-- Pay the original signed child quarter difference by summing the exact same-leaf geometric allowances.

Both stored area checks must match. The selected branch uses the original
two cached quarter readings and a tag admitted by both original radial
cells. Each native coordinate expression bank is built once for this
child. Each selected leaf shares its two crossings across the motion
and common-frame comparisons. Unselected leaves contribute zero.
-/
public def payQuarterGap (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage)
    (firstMatched : ∀ slot, saved.FirstMatched slot) (lastMatched : ∀ slot, saved.LastMatched slot)
    (localTag : ConvexWeights) :
    {bound : Rational //
      Fraction.abs (lastMass.ownerQuarter lastChild - firstMass.ownerQuarter firstChild) ≤ bound} := by
  let firstRows : TargetFaceRows first firstIndex firstPlaced.2.targetImage.corner :=
    fun corner => firstImage corner ▸ firstCoverRows firstChild corner
  let lastRows : TargetFaceRows last lastIndex lastPlaced.2.targetImage.corner :=
    fun corner => lastImage corner ▸ lastCoverRows lastChild corner
  let firstExpressions := RationalMap.Expressions.ofMap (firstPlaced.2.coordinateMap firstRows)
  let lastExpressions := RationalMap.Expressions.ofMap (lastPlaced.2.coordinateMap lastRows)
  let firstFace := firstReading.faces.get firstIndex
  let lastFace := lastReading.faces.get lastIndex
  have firstOriented : 0 ≤ firstRows.determinant :=
    ((firstCover.oriented firstChild).trans_eq
      (TargetFaceRows.determinant_transport (firstCoverRows firstChild) firstImage).symm).le
  have lastOriented : 0 ≤ lastRows.determinant :=
    ((lastCover.oriented lastChild).trans_eq
      (TargetFaceRows.determinant_transport (lastCoverRows lastChild) lastImage).symm).le
  let paid (left : RadialSlot firstFace.2) (right : RadialSlot lastFace.2)
      (leaf : Fin (saved.grid.get left right).work.leaves.length) :
      {bound : Rational //
        Fraction.abs (saved.lastTerm left right leaf - saved.firstTerm left right leaf) ≤ bound} := by
    by_cases whole : ((saved.grid.get left right).cells.get leaf).whole = true
    · let bound := pairedCachedLeafQuarterGap firstPlaced lastPlaced firstRows lastRows firstExpressions lastExpressions
        firstReading lastReading (divNat left) (modNat left) (divNat right) (modNat right) leaf localTag
        firstOriented lastOriented
      refine ⟨bound.val, ?_⟩
      obtain ⟨firstTerm, lastTerm⟩ := saved.terms_eq_of_whole left right leaf whole
      rw [firstTerm, lastTerm,
        ← firstPlaced.cachedLeafQuarter_eq firstRows firstReading leaf (divNat left) (modNat left),
        ← lastPlaced.cachedLeafQuarter_eq lastRows lastReading leaf (divNat right) (modNat right)]
      exact bound.property
    · refine ⟨0, ?_⟩
      obtain ⟨firstTerm, lastTerm⟩ := saved.terms_eq_zero_of_not_whole left right leaf whole
      rw [firstTerm, lastTerm]
      decide
  let allowance := fun left right leaf => (paid left right leaf).val
  exact ⟨sumFinBalanced (fun left : RadialSlot firstFace.2 =>
      sumFinBalanced (fun right : RadialSlot lastFace.2 =>
        sumFinBalanced (allowance left right))), by
    rw [sumFinBalanced_eq]
    have same : sumFin (fun left : RadialSlot firstFace.2 =>
        sumFinBalanced (fun right : RadialSlot lastFace.2 =>
          sumFinBalanced (allowance left right))) =
        sumFin (fun left : RadialSlot firstFace.2 => sumFin (fun right : RadialSlot lastFace.2 =>
          sumFin (allowance left right))) :=
      sumFin_congr fun left => by
        rw [sumFinBalanced_eq]
        exact sumFin_congr fun right => sumFinBalanced_eq (allowance left right)
    rw [same]
    exact saved.abs_quarterGap_le firstMatched lastMatched allowance
      (fun left right leaf => (paid left right leaf).property)⟩

set_option genInjectivity false in
/-- The comparison of the original native contributions to one common child.

A rejected match retains the exact shared grid, the original failing
cell, and the other side's complete check.
-/
public inductive QuarterPayment
    (firstMass : firstCover.coverage.RadialMass (firstReading.faces.get firstIndex).2)
    (lastMass : lastCover.coverage.RadialMass (lastReading.faces.get lastIndex).2)
    (firstChild : Fin firstCount) (lastChild : Fin lastCount)
    (firstImage : ∀ corner, firstChildren firstChild corner = firstPlaced.2.targetImage.corner corner)
    (lastImage : ∀ corner, lastChildren lastChild corner = lastPlaced.2.targetImage.corner corner) where
  /-- The common grid supplies a checked bound for the two original signed child quarters. -/
  | paid (fee : {bound : Rational //
      Fraction.abs (lastMass.ownerQuarter lastChild - firstMass.ownerQuarter firstChild) ≤ bound})
  /-- One original first cell has an unresolved area alignment. -/
  | first (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage)
      (slot : RadialSlot (firstReading.faces.get firstIndex).2) (failure : ¬ saved.FirstMatched slot)
      (last : Check saved.LastMatched)
  /-- Every first cell aligns, and an original last cell has an unresolved area alignment. -/
  | last (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage)
      (first : ∀ slot, saved.FirstMatched slot)
      (slot : RadialSlot (lastReading.faces.get lastIndex).2) (failure : ¬ saved.LastMatched slot)

/-- Read the certified bound from an accepted comparison without evaluating any original area cells again. -/
public def QuarterPayment.fee
    (outcome : QuarterPayment (firstCover := firstCover) (lastCover := lastCover)
      firstMass lastMass firstChild lastChild firstImage lastImage) :
    Option {bound : Rational //
      Fraction.abs (lastMass.ownerQuarter lastChild - firstMass.ownerQuarter firstChild) ≤ bound} :=
  match outcome with
  | .paid fee => some fee
  | .first .. | .last .. => none

/-- Check both original area alignments once, then consume the same matched grid. -/
private def checkPaymentWith
    (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage)
    (ready : (∀ slot, saved.FirstMatched slot) → (∀ slot, saved.LastMatched slot) →
      {bound : Rational //
        Fraction.abs (lastMass.ownerQuarter lastChild - firstMass.ownerQuarter firstChild) ≤ bound}) :
    QuarterPayment (firstCover := firstCover) (lastCover := lastCover)
      firstMass lastMass firstChild lastChild firstImage lastImage :=
  match saved.verify with
  | (.invalid slot failure, last) => .first saved slot failure last
  | (.valid first, .invalid slot failure) => .last saved first slot failure
  | (.valid first, .valid last) => .paid (ready first last)

/-- Check both alignments of a retained grid and pay exactly its certified signed curvature gap. -/
public def checkQuarterPayment
    (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage)
    (localTag : ConvexWeights) :
    QuarterPayment (firstCover := firstCover) (lastCover := lastCover)
      firstMass lastMass firstChild lastChild firstImage lastImage :=
  checkPaymentWith (firstCover := firstCover) (lastCover := lastCover) saved fun first last =>
    saved.payQuarterGap (firstCover := firstCover) (lastCover := lastCover)
      first last localTag

/-- Read the exact signed cached difference on the verified paired grid.

Each contribution is taken from its original native observation. The
signed differences cancel here within this common child while still
using the shared area refinement of the two original cell partitions.
-/
public def checkObservedQuarterPayment
    (saved : Inspection firstMass lastMass firstChild lastChild firstImage lastImage) :
    QuarterPayment (firstCover := firstCover) (lastCover := lastCover)
      firstMass lastMass firstChild lastChild firstImage lastImage :=
  checkPaymentWith (firstCover := firstCover) (lastCover := lastCover) saved fun first last =>
    let difference :=
      sumFin (fun left : RadialSlot (firstReading.faces.get firstIndex).2 =>
        sumFin (fun right : RadialSlot (lastReading.faces.get lastIndex).2 =>
          sumFin (fun leaf => saved.lastTerm left right leaf - saved.firstTerm left right leaf)))
    ⟨Fraction.abs difference, (congrArg Fraction.abs (saved.quarterGap_eq first last)).le⟩

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.CommonCut.Overlay.PairedCellGrid.Inspection
