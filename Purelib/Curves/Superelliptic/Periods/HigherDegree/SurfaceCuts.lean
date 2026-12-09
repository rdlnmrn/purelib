module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame
public import Purelib.Curves.Superelliptic.Branches.Closure
public import Purelib.Curves.Superelliptic.Branches.Perimeter
public import Purelib.Curves.Superelliptic.Infinity.CapRim.Movement.AngularObservation.Original
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.ClosedCut

/-! # Curve-only cap attachment, disk closure, and rim movement predicate -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FrameAttachment prepareFrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment (preparePerimeter)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
  (prepareClosure)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

/-- Lightweight Stage 2b bundle: attached caps, signed perimeter, and infinity disk closure. -/
@[expose] public def PreparedClosure {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized start requested squareAt}
    {fine : collars.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps collars fine fineRealized) : Type 2 :=
  (attached : FrameAttachment fineRealized caps) ×
  (perimeter : attached.Perimeter) ×
  perimeter.Closure

set_option cleanup.letToHave false in
/-- Prepare cap attachment, signed perimeter, and infinity disk closure on free collar owners. -/
public def prepareSurfaceClosure {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized start requested squareAt}
    {fine : collars.Refinement}
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    (caps : Caps collars fine fineRealized) :
    PreparedClosure fineRealized caps :=
  let attached := prepareFrameAttachment fineRealized caps
  let perimeter := preparePerimeter attached
  let closed := prepareClosure perimeter
  ⟨attached, perimeter, closed⟩

/-- Project an ordinary realization to its framed mesh owner locally for direct reduction. -/
@[expose] public def meshOwnerAt {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    (ordinary : OrdinaryRealization neighborhoods higher) :
    (owner : FrameOwner neighborhoods higher) × BoundaryGrid.Meshes owner.2 :=
  ⟨ordinary.1, ordinary.2.1⟩

/-- Named predicate asserting that `stage` pays capped rim movement and endpoint error bounds. -/
@[expose] public def RimMoveReadyAt {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} {charts : ComponentCoordinates products}
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    {saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7}
    {domains : ChartDomains saved.source}
    {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Box}
    {collars : Collars (domains := domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (sameOrdinary : SameOrdinary saved saved.source domains ⟨prepared, realized⟩)
    (perimeter : attached.Perimeter)
    (heldPayments : SourcePayments.WithChords.{0} saved (Nat.max 7 fine.1) 11)
    (stage : Nat) : Prop :=
  let intervals := Subdivision.dyadicEdges fine.1 .first .last
  let rim := fun disk position =>
    cappedRimParameters (sourceFloor := 7) heldPayments.1 sameOrdinary (congrArg meshOwnerAt sameOrdinary)
      perimeter disk position intervals rfl
  let programs : RimObservationPrograms perimeter := fun disk position =>
    ((rim disk position).2.2.2.1.val, (rim disk position).2.2.2.2.val)
  let scale := nativeRimEndpointErrorScale (sourceFloor := 7) heldPayments.1 sameOrdinary
    perimeter intervals rfl
  let allowance := rimTailAllowance (attached := attached)
  let spatial := fun (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length) =>
    componentRimSpatialCharge sameOrdinary intervals rfl
      perimeter (perimeter.decomposition.components.get component) position
  CappedRimMovementAt perimeter programs spatial allowance stage ∧
  ∀ (component : Fin perimeter.decomposition.components.length)
    (position : Fin (perimeter.componentWordAt component).length),
    quarterRadius (scale component position) stage ≤ (quarterRadius 1 fine.1) ^ 2

end Purelib.Curves.Superelliptic.Periods.HigherDegree
