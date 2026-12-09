module

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData.Junction
import Purelib.Polynomial.Dense.Gaussian.Basic

/-! # Actual cached gaps of covered original junction attempts

Both actual old domains, primitive/reading banks, physical Points/Entries
and join remain those of the original Attempt. The cache binds one attempt
and one original readGap, then consumes those values with actual coverage.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData.DomainPrimitives.Junction

open Purelib
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Branches
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.InverseModels.BranchCellBank (FaceModels)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Entries.FaceModels (Entry)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods (PeriodDomain)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Riemann.Normalization.ContinuedInverseRoot (ContinuedNeighborhood)
open Purelib.Riemann.Meshes.PuncturedGridFaces (RegularFace)
open Purelib.Riemann.Readings.RectangularPointReadings (PointReadings)
open Purelib.Riemann.Paths.OwnerTraceReadings (OwnerJoin)
open Purelib.RootIsolation.SquareRoot.Grid (RootFrames)

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches : BranchIsolation.Data curve}
variable {higher : 1 < curve.polynomial.natDegree} {bank : BranchCellBank curve branches higher}
variable {frames : RootFrames bank.grid} {leftFace rightFace : RegularFace bank}
variable {leftModels : FaceModels frames leftFace} {rightModels : FaceModels frames rightFace}
variable {start finish : Canonical} {leftCount rightCount : Nat}
variable {leftPatch : ContinuedNeighborhood curve.polynomial leftCount}
variable {rightPatch : ContinuedNeighborhood curve.polynomial rightCount}
variable (leftPoint : ContinuedNeighborhood.Point leftPatch start)
variable (rightPoint : ContinuedNeighborhood.Point rightPatch start) (leftPointInside : leftPatch.box.Contains start)
variable (leftEntry : Entry leftModels start leftPoint.owner) (rightEntry : Entry rightModels start rightPoint.owner)
variable (joined : OwnerJoin leftPoint.owner rightPoint.owner)
variable {leftDomain : PeriodDomain leftModels leftEntry.sheet}
variable {rightDomain : PeriodDomain rightModels rightEntry.sheet} {differential : Differential genus}
variable {leftIndex rightIndex leftSize rightSize : Nat}
variable {numerator : CoefficientPolynomial}
variable (leftData : DomainPrimitives leftDomain differential leftIndex (numerator := numerator))
variable (rightData : DomainPrimitives rightDomain differential rightIndex (numerator := numerator))
variable {leftPoints : Fin leftSize → Canonical} {rightPoints : Fin rightSize → Canonical}
variable (leftReadings : PointReadings leftData.anchors leftData.offsets leftPoints)
variable (rightReadings : PointReadings rightData.anchors rightData.offsets rightPoints)
variable (leftFirst : Fin leftSize) (rightFirst : Fin rightSize)
variable (leftStart : leftPoints leftFirst = start) (rightStart : rightPoints rightFirst = start)

set_option genInjectivity false in
/-- One exact original attempt and gap-reading factory, with success derived on those same cached values. -/
structure CachedGap where
  /-- The whole actual attempt and its original retained inputs. -/
  attempted : Attempt leftPoint rightPoint leftPointInside leftEntry rightEntry joined leftData rightData
    leftReadings rightReadings leftFirst rightFirst leftStart rightStart (finish := finish)
  /-- The complete attempt is its original actual factory. -/
  attempted_eq : attempted = attempt leftPoint rightPoint leftPointInside leftEntry rightEntry joined
    leftData rightData leftReadings rightReadings leftFirst rightFirst leftStart rightStart (finish := finish)
  /-- The same already computed success reading. -/
  reading : Attempt.GapReading attempted
  /-- The stored reading is the original readGap on the same retained attempt. -/
  reading_eq : reading = Attempt.readGap attempted
  /-- The successful old-bank difference without another primitive evaluation. -/
  value : Canonical
  /-- The scalar is the difference of the two original old reading occurrences. -/
  value_eq : value = leftReadings.values leftFirst - rightReadings.values rightFirst
  /-- The scalar belongs to the SAME actual successful preparation, never an uncovered replacement. -/
  prepared : Attempt.PreparedGap attempted value

/-- Execute one original covered attempt and one gap read, preserving both independent old numerical banks. -/
def cacheGap (covered : EndInside leftData rightData leftReadings rightReadings leftFirst rightFirst
    (finish := finish)) :
    CachedGap leftPoint rightPoint leftPointInside leftEntry rightEntry joined leftData rightData
      leftReadings rightReadings leftFirst rightFirst leftStart rightStart (finish := finish) :=
  let attempted := attempt leftPoint rightPoint leftPointInside leftEntry rightEntry joined leftData rightData
    leftReadings rightReadings leftFirst rightFirst leftStart rightStart (finish := finish)
  let reading := Attempt.readGap attempted
  let gap := Attempt.gapOfCovered attempted reading covered
  ⟨attempted, rfl, reading, rfl, gap.val, gap.property.1, gap.property.2⟩

end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData.DomainPrimitives.Junction
