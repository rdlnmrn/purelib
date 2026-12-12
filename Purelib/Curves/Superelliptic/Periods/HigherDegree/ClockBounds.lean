module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ContactClocks
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.SurfaceCuts
import Purelib.Data.Nat.Order

open Purelib.Approximation

open Purelib.Polynomial.Dense.Gaussian
open Purelib.Roots.Continuation

/-! # Dominance lemmas for the higher-degree monotone basis contact clocks -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.ClearSheetContinuation (Subdivision)
open Purelib.Roots
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FixedSlopeSupportRadii FrameAttachment)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates (LeafModels LeafRefinements)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

/-- `basisCapDepthClock` dominates each basis outer-fan cap depth floor. -/
public theorem basisCapDepthClock_ge {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement} {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k) (s : Nat) (j : Fin curve.differentialDimension) :
    (prepareOuterFanRequirements frame collars models (basisRows curve j) (al s) (alPos s)).capDepthFloor ≤
      basisCapDepthClock frame collars models al alPos s := by
  unfold basisCapDepthClock
  apply Nat.le_trans _ (raw_le_makeMonotone _ s)
  exact le_finMaxNat s (fun i =>
    (prepareOuterFanRequirements frame collars models (basisRows curve i) (al s) (alPos s)).capDepthFloor) j

/-- `basisCapSampleClock` dominates the annular stage floor. -/
public theorem basisCapSampleClock_ge_annular {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} (attached : FrameAttachment fineRealized caps)
    {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
    (banks : caps.CornerBanks)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (tol : Nat → Rational) (tolPos : ∀ k, 0 < tol k)
    (ordPaid : ∀ k, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (tol k))
    (capDepth : Nat → Nat) (annularStage s : Nat) :
    annularStage ≤ basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
      tol tolPos ordPaid capDepth annularStage s := by
  unfold basisCapSampleClock
  apply Nat.le_trans _ (raw_le_makeMonotone _ s)
  exact Data.Nat.Order.le_max_left _ _

/-- `basisDiskModelClock` dominates each basis rim disk-model floor. -/
public theorem basisDiskModelClock_ge {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement} {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k) (s : Nat) (j : Fin curve.differentialDimension) :
    (prepareRimRequirements charts saved models (basisRows curve j) (al s) (alPos s)).diskModelFloor ≤
      basisDiskModelClock charts saved frame collars models al alPos s := by
  unfold basisDiskModelClock
  apply Nat.le_trans _ (raw_le_makeMonotone _ s)
  exact le_finMaxNat s (fun i =>
    (prepareRimRequirements charts saved models (basisRows curve i) (al s) (alPos s)).diskModelFloor) j

/-- `basisDiskObsClock` dominates the rim movement floor. -/
public theorem basisDiskObsClock_ge_move {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} (attached : FrameAttachment fineRealized caps)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (diskModel : Nat → Nat) (rimMovementFloor : Nat) (s : Nat) :
    rimMovementFloor ≤ basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
      payments sameOrdinary sameMesh perimeter al alPos diskModel rimMovementFloor s := by
  unfold basisDiskObsClock
  apply Nat.le_trans _ (raw_le_makeMonotone _ s)
  exact Data.Nat.Order.le_max_left _ _

/-- `basisDiskObsClock` dominates each basis rim observation stage. -/
public theorem basisDiskObsClock_ge_rim {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} (attached : FrameAttachment fineRealized caps)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (diskModel : Nat → Nat) (rimMovementFloor : Nat) (s : Nat) (j : Fin curve.differentialDimension) :
    prepareRimObservationStage (sourceFloor := 7) payments sameOrdinary sameMesh perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl (basisRows curve j) (diskModel s) (al s) (alPos s) ≤
      basisDiskObsClock (sourceFloor := 7) charts refRows saved attached
        payments sameOrdinary sameMesh perimeter al alPos diskModel rimMovementFloor s := by
  unfold basisDiskObsClock
  apply Nat.le_trans _ (raw_le_makeMonotone _ s)
  exact (le_finMaxNat s (fun i =>
    prepareRimObservationStage (sourceFloor := 7) payments sameOrdinary sameMesh perimeter
      (Subdivision.dyadicEdges fine.1 .first .last) rfl (basisRows curve i) (diskModel s) (al s) (alPos s)) j).trans
    (Data.Nat.Order.le_max_right _ _)

/-- `basisCapSampleClock` is bounded below by the stage index. -/
public theorem basisCapSampleClock_ge_self {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized} (attached : FrameAttachment fineRealized caps)
    {fineCoords : Coordinates fine.2.val}
    {ordinaryPolynomial : CoefficientPolynomial}
    {constants : InverseRootComparison.Power.MismatchConstants ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceiling : {value : Rational //
      value = InverseRootPolynomial.Power.threshold ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < value}}
    {sources : InverseSources prepared.cells ordinaryPolynomial constants ceiling}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
    (banks : caps.CornerBanks)
    (al : Nat → Rational) (alPos : ∀ k, 0 < al k)
    (tol : Nat → Rational) (tolPos : ∀ k, 0 < tol k)
    (ordPaid : ∀ k, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (tol k))
    (capDepth : Nat → Nat) (annularStage s : Nat) :
    s ≤ basisCapSampleClock radiusBound attached models fineOrdered banks al alPos
      tol tolPos ordPaid capDepth annularStage s := by
  unfold basisCapSampleClock
  exact self_le_makeMonotone _ s

end Purelib.Curves.Superelliptic.Periods.HigherDegree
