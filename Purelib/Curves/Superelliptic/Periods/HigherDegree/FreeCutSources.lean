module

public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FreeCutStage
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.FixedSlopeSources
public import Purelib.Curves.Superelliptic.Periods.HigherDegree.RimVal
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Energy.Quadrance
public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.SourceRefinement.Periods.Closure
public import Purelib.Topology.Surface.Boundary.BoundaryContactSources
public import Purelib.Topology.Surface.Cut.BoundaryWord
public import Purelib.Topology.Surface.Sewing.SewingConnected
public import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-! # Packaged chart-source, linear-combination, loss, and stage helpers on the higher-degree closed cut -/

namespace Purelib.Curves.Superelliptic.Periods.HigherDegree

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Boundary.BoundaryCaps.DiskClosure.NativePath (ChartSourceFamily)
open Purelib.Topology.Surface.Cut.BoundaryWord (ClosedCutWord)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (ContactBank)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid (LiftedMeshes)
open BranchGrid.Framed (FixedSlopeFrame)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
  (FixedSlopeSupportRadii FrameAttachment rowTriangles)
open BranchGrid.PuncturedFaces.CellMeshes (InverseSources)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (Coordinates Exteriors)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Coordinates
  (LeafModels LeafRefinements prepareLeafPrimitives)
open Purelib.Curves.Superelliptic.Charts.Infinity
open RootProducts
open RootProducts.ComponentCoordinates
open ReciprocalPreparation
open BoundaryGrid
open BoundaryGrid.SourcePayments

attribute [local irreducible]
  prepareOrdinaryChartSources
  prepareFixedSlopeTablesOnBanks
  prepareFixedSlopeChartSources
  DiskRimPreparation.prepareClosureChartSources

/-- Top-level reflexivity proof for `Subdivision.dyadicEdges`. -/
public theorem dyadicEdges_refl (n : Nat) :
    Subdivision.dyadicEdges n .first .last = Subdivision.dyadicEdges n .first .last := rfl

/-- Top-level positivity witness for `sourceWedgeCommonTarget`. -/
public theorem freeCut_commonTarget_pos (faces contacts pairs : Nat) (target : Rational) (targetPos : 0 < target) :
    0 < (sourceWedgeCommonTarget faces contacts pairs target targetPos).val :=
  (sourceWedgeCommonTarget faces contacts pairs target targetPos).property.1

/-- Index a list along a length equality without exposing a proof subterm in larger `def`s. -/
@[expose] public def freeCutHoleAt {α : Type _} (xs : List α) {n : Nat} (h : n = xs.length) (row : Fin n) : α :=
  xs[(Fin.cast h row).val]'(Fin.cast h row).isLt

set_option cleanup.letToHave false in
/-- Packaged ordinary basis chart-source family on the closed cut. -/
@[expose] public def freeCutOrdSources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {consts : Riemann.Normalization.InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = Riemann.Normalization.InverseRootPolynomial.Power.threshold
        ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
    {sources : InverseSources prepared.cells poly consts ceil}
    (fineOrdered : sources.depth ≤ prepared.cells.depth + fine.1)
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    {uniformTol : Rational} {annularFloor rimMoveFloor : Nat}
    (ordTol : Nat → Rational)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s))
    {capSample capDepth diskObs diskModel : Nat → Nat}
    (cb : ClockBoundsPack uniformTol annularFloor rimMoveFloor ordTol capSample capDepth diskObs diskModel) :
    Fin curve.differentialDimension → ChartSourceFamily attached.1.val.assembly.count :=
  fun j => prepareOrdinaryChartSources ordTol cb.hOrdQuarter ordPaid
    (fun s => prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
      (basisRows curve j) models (ordPaid s).stage) attached.1.val.assembly fineOrdered

set_option cleanup.letToHave false in
/-- Packaged branch-cap basis chart-source family on the closed cut. -/
@[expose] public def freeCutCapSources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized)
    (banks : caps.CornerBanks)
    {uniformTol : Rational} {annularFloor rimMoveFloor : Nat}
    {ordTol : Nat → Rational}
    (capSample capDepth : Nat → Nat)
    {diskObs diskModel : Nat → Nat}
    (cb : ClockBoundsPack uniformTol annularFloor rimMoveFloor ordTol capSample capDepth diskObs diskModel) :
    Fin curve.differentialDimension → (row : Fin caps.counts.count) →
      ChartSourceFamily (rowTriangles fineRealized caps row).length :=
  fun j row => prepareFixedSlopeChartSources frame caps banks radiusBound (basisRows curve j)
    capSample capDepth cb.hCapSampleSelf cb.hCapDepthSelf row

set_option cleanup.letToHave false in
/-- Packaged infinity-disk basis chart-source family on the closed cut. -/
@[expose] public def freeCutDiskSources {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {frame : FixedSlopeFrame saved.source}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    {uniformTol : Rational} {annularFloor rimMoveFloor : Nat}
    {ordTol : Nat → Rational} {capSample capDepth : Nat → Nat}
    (diskObs diskModel : Nat → Nat)
    (cb : ClockBoundsPack uniformTol annularFloor rimMoveFloor ordTol capSample capDepth diskObs diskModel) :
    Fin curve.differentialDimension → (row : Fin perimeter.decomposition.components.length) →
      ChartSourceFamily (closed.1.get row).1.length :=
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
    perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) (dyadicEdges_refl fine.1)
  let rimAt (j : Fin curve.differentialDimension)
      (row : Fin perimeter.decomposition.components.length)
      (pos : Fin (perimeter.componentWordAt row).length) :
      CappedRimParameters (prepareReciprocals charts (basisRows curve j) 3) perimeter row pos (chartAt row) :=
    let orig := refRim row pos
    ⟨orig.1, orig.2.1, transportChildRim refRows (basisRows curve j) orig.2.2⟩
  let diskBankAt (j : Fin curve.differentialDimension) (s : Nat) :=
    (prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (basisRows curve j) 3)
      perimeter closed chartAt (rimAt j) (diskObs s) (diskModel s)).val
  fun j row => DiskRimPreparation.prepareClosureChartSources
    (closed := closed)
    (saved := fun r s => (diskBankAt j s).get r)
    (zero := fun r => (prepareReciprocals charts (basisRows curve j) 3).prepareMixed (chartAt r) 0)
    cb.hDiskObsSelf cb.hDiskModelSelf cb.hDiskObsMono row

set_option cleanup.letToHave false in
/-- Packaged ordinary linear-combination primitive table on the closed cut. -/
@[expose] public def freeCutOrdComb {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {consts : Riemann.Normalization.InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = Riemann.Normalization.InverseRootPolynomial.Power.threshold
        ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
    {sources : InverseSources prepared.cells poly consts ceil}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (ordTol : Nat → Rational)
    (ordPaid : ∀ s, LeafRefinements (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) models (ordTol s)) :
    Nat → GaussianVector curve.differentialDimension → Fin attached.1.val.assembly.count → PrimitiveValues 3 :=
  fun s c => (prepareLeafPrimitives (degree := ⟨sheets, neighborhoods.sheetsPositive⟩)
    (curve.prepareRowPolynomials c) models (ordPaid s).stage).cornerValues attached.1.val.assembly

set_option cleanup.letToHave false in
/-- Packaged branch-cap linear-combination primitive table on the closed cut. -/
@[expose] public def freeCutCapComb {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} (frame : FixedSlopeFrame original)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    (radiusBound : FixedSlopeSupportRadii frame collars)
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized) (banks : caps.CornerBanks)
    (capSample capDepth : Nat → Nat) :
    Nat → GaussianVector curve.differentialDimension →
      (row : Fin caps.counts.count) → Fin (rowTriangles fineRealized caps row).length → PrimitiveValues 3 :=
  fun s c r f => (prepareFixedSlopeTablesOnBanks frame caps banks radiusBound
    (curve.prepareRowPolynomials c) (capSample s) (capDepth s)).primitiveTables.get r f

/-- Read the corner-value table from a `DiskRimPreparation` without unfolding its subtype predicate in larger `def`s. -/
@[expose] public def freeCutDiskRimValues {sheets : Nat} {curve : Curve sheets}
    {prepared : RootProducts curve} {coefficients : GaussianVector curve.differentialDimension}
    {rows : curve.RowPolynomials coefficients} {start : Nat} {charts : ComponentCoordinates prepared}
    {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}
    {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {rim : Fin word.length → BoundaryGrid.ComponentPoint.ChartParameter retained chart}
    {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    Fin disk.1.length → PrimitiveValues 3 :=
  saved.2.2.2.val

attribute [local irreducible] freeCutDiskRimValues

set_option cleanup.letToHave false in
/-- Packaged infinity-disk linear-combination primitive table on the closed cut. -/
@[expose] public def freeCutDiskComb {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {frame : FixedSlopeFrame saved.source}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (diskObs diskModel : Nat → Nat) :
    Nat → GaussianVector curve.differentialDimension →
      (row : Fin perimeter.decomposition.components.length) →
      Fin (closed.1.get row).1.length → PrimitiveValues 3 :=
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
    perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) (dyadicEdges_refl fine.1)
  let rimAt {coeffs : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coeffs)
      (row : Fin perimeter.decomposition.components.length)
      (pos : Fin (perimeter.componentWordAt row).length) :
      CappedRimParameters (prepareReciprocals charts rows 3) perimeter row pos (chartAt row) :=
    let orig := refRim row pos
    ⟨orig.1, orig.2.1, transportChildRim refRows rows orig.2.2⟩
  fun s c r f => freeCutDiskRimValues ((prepareCappedDiskPrimitiveBank charts
    (prepareReciprocals charts (curve.prepareRowPolynomials c) 3)
    perimeter closed chartAt (rimAt (curve.prepareRowPolynomials c)) (diskObs s) (diskModel s)).val.get r) f

set_option cleanup.letToHave false in
/-- Packaged branch-cap energy loss budget per row on the closed cut. -/
@[expose] public def freeCutCapLoss {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {original : BranchGrid neighborhoods higher} {frame : FixedSlopeFrame original}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    (caps : Caps collars fine fineRealized) (ordFloor : Rational) : Fin caps.counts.count → Rational :=
  fun row => branchEnergyReserve ordFloor curve.polynomial.natDegree
    (freeCutHoleAt prepared.faces.holes caps.counts.count_eq row).index

set_option cleanup.letToHave false in
/-- Packaged infinity-disk chord energy loss per component on the closed cut. -/
@[expose] public def freeCutDiskLoss {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    {frame : FixedSlopeFrame saved.source}
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    {collars : Collars (domains := frame.domains) realized 3 1 squareAt}
    {fine : collars.Refinement}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {attached : FrameAttachment fineRealized caps}
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (diskObs diskModel : Nat → Nat) :
    Nat → GaussianVector curve.differentialDimension →
      Fin perimeter.decomposition.components.length → Rational :=
  let chartAt := (attachedComponentBijection payments sameMesh perimeter).val.forward
  let refRim := fun row pos => cappedRimParameters (sourceFloor := 7) payments sameOrdinary sameMesh
    perimeter row pos (Subdivision.dyadicEdges fine.1 .first .last) (dyadicEdges_refl fine.1)
  let rimAt {coeffs : GaussianVector curve.differentialDimension} (rows : curve.RowPolynomials coeffs)
      (row : Fin perimeter.decomposition.components.length)
      (pos : Fin (perimeter.componentWordAt row).length) :
      CappedRimParameters (prepareReciprocals charts rows 3) perimeter row pos (chartAt row) :=
    let orig := refRim row pos
    ⟨orig.1, orig.2.1, transportChildRim refRows rows orig.2.2⟩
  fun s c comp => 2 * uniformDiskSlope charts *
    ((prepareCappedDiskPrimitiveBank charts (prepareReciprocals charts (curve.prepareRowPolynomials c) 3)
      perimeter closed chartAt (rimAt (curve.prepareRowPolynomials c)) (diskObs s) (diskModel s)).val.get
      comp).rimQuadrance

set_option cleanup.letToHave false in
/-- Compute the source-wedge stage directly from the target tolerance, without `ClockBoundsPack` in scope. -/
@[expose] public def freeCutWedgeStageForTarget {sheets : Nat} {curve : Curve sheets}
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree}
    {products : RootProducts curve} (charts : ComponentCoordinates products)
    {refRows : curve.RowPolynomials (referenceCoefficients curve)}
    (saved : BoundaryGrid (prepareReciprocals charts refRows 3) neighborhoods higher 7)
    (frame : FixedSlopeFrame saved.source)
    {prepared : LiftedMeshes frame.domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
    (collars : Collars (domains := frame.domains) realized 3 1 squareAt)
    {fine : collars.Refinement}
    {poly : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    {consts : Riemann.Normalization.InverseRootComparison.Power.MismatchConstants
      ⟨sheets, neighborhoods.sheetsPositive⟩}
    {ceil : {v : Rational //
      v = Riemann.Normalization.InverseRootPolynomial.Power.threshold
        ⟨sheets, neighborhoods.sheetsPositive⟩ ∧ 0 < v}}
    {sources : InverseSources prepared.cells poly consts ceil}
    {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
    {caps : Caps collars fine fineRealized}
    {fineCoords : Coordinates fine.2.val}
    (models : LeafModels (degree := ⟨sheets, neighborhoods.sheetsPositive⟩) fineCoords sources 0 0)
    (attached : FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) (closed : perimeter.Closure)
    (payments : SourcePayments.{0} saved (Nat.max 7 fine.1) 11)
    (sameOrdinary : SameOrdinary saved saved.source frame.domains ⟨prepared, realized⟩)
    (sameMesh :
      let Mesh := fun f : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes f.2
      (⟨⟨saved.source, saved.framed⟩, saved.meshes⟩ : Sigma Mesh) = ⟨⟨saved.source, frame.domains.val⟩, prepared⟩)
    (fineInternal : fineCoords.InternalContacts)
    {fineLocations : Exteriors.Sewing.Coordinates fineRealized.sewn.2 fineCoords}
    (fineContacts : Exteriors.Sewing.Contacts fineRealized.sewn.2 fineCoords fineLocations)
    (banks : caps.CornerBanks)
    {forest : SewingForest closed.2.val.attachment.indexed.triangulation.faces}
    (polygon : SinglePolygon forest)
    (cycles2 : ClosedCutWord.CyclePreparation polygon.patch.cut.vertexLabels polygon.patch.cut.boundary
      polygon.patch.cut.anchor)
    (bank : ContactBank polygon.patch.assembly)
    (first last : Fin curve.differentialDimension) (target : Rational) (targetPos : 0 < target) (floor : Nat) : Nat :=
  freeCutWedgeStage charts saved frame collars models attached perimeter
    payments sameOrdinary sameMesh fineInternal fineContacts banks first last
    (sourceWedgeCommonTarget closed.2.val.attachment.triangles.length
      bank.entries.length cycles2.1.pairing.pairs.length target targetPos).val
    (freeCut_commonTarget_pos closed.2.val.attachment.triangles.length
      bank.entries.length cycles2.1.pairing.pairs.length target targetPos) floor

end Purelib.Curves.Superelliptic.Periods.HigherDegree
