module

import Purelib.Curves.Superelliptic.Infinity.Orbit.Refinement
public import Purelib.Curves.Superelliptic.Infinity.Orbit
import Purelib.Curves.Superelliptic.Branches.Closure.Genus
public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.Curves.Superelliptic.Branches.Closure.Compact
public import Purelib.Curves.Superelliptic.Branches.Grid.Frame.Residual
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Selection
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Incoming
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Geometry.Rational.Box.Basic

/-! # Paid infinity component count of the original capped frame -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Geometry.Rational (Box)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid (Framed LiftedMeshes)
open BranchGrid.Framed (ChartDomains)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars (Caps)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps (FrameAttachment)
open BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- The framed source and the ordinary cell preparation reused at both refinement depths. -/
private abbrev FrameMesh (neighborhoods : Neighborhoods curve) (higher : 1 < curve.polynomial.natDegree) :=
  (frame : (source : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing source) ×
    BoundaryGrid.Meshes frame.2

universe u

/-- Read a result from the same returned action and decomposition of any retained fine prefix table. -/
private abbrev ReadRefinedPrefix (owner : FrameMesh neighborhoods higher)
    (result : (action : Bijection sheets sheets) → action.CompleteDecomposition → Sort u) :=
  ∀ {extra : Nat} {fine : Refinement owner.2.cells (owner.2.cells.depth + extra)}
    {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
    {fineVertices : VertexBank fine} {fineIdentified : fineSewing.Vertices fineVertices}
    {fineMeshes : fineIdentified.Meshes} {fineAssembly : Incidence fineMeshes}
    {fineNeighbors : owner.2.faces.NeighborBank} {fineSides : fineSewing.Sides fineNeighbors}
    {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
    {fineSources : fineBoundary.FrameSources owner.1.2.frame owner.1.2.exterior}
    {fineRegulars : DependentVector (fun row : Fin fineSources.entries.length =>
      {face : Fin owner.2.faces.regulars.length //
        (owner.2.faces.regularAt face).cell = (fineSources.entries[row.val]'row.isLt).1})}
    {fineActions : fineSources.Actions fineRegulars} (prefixes : FrameSources.Prefixes fineActions),
      result prefixes.returned prefixes.components

variable {products : RootProducts curve} {charts : ComponentCoordinates products}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start} {movementStart : Nat}
  {grid : BoundaryGrid retained neighborhoods higher movementStart} {initial requested : Nat}

/-- The count of the original infinity components on any retained fine prefix table. -/
private abbrev RefinedCount (owner : FrameMesh neighborhoods higher) : Prop :=
  ReadRefinedPrefix owner (fun _ components => components.components.length = curve.ramificationDivisor)

/-- The retained paid frame supplies the count for its own actual fine prefix tables. -/
private theorem refinedCount (payments : SourcePayments grid initial requested) :
    RefinedCount (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : FrameMesh neighborhoods higher) :=
  fun prefixes => refined_components_length payments prefixes

/-- The original label membership and native-position coverage of one retained fine return packet. -/
private abbrev ComponentCoverage
    {action : Bijection sheets sheets} (components : Bijection.CompleteDecomposition action)
    (anchor : Fin sheets → Position products.components.decomposition)
    (matched : Bijection components.components.length products.components.components.length) : Prop :=
  ∀ index : Fin components.components.length,
    let packet := components.components[index.val]'index.isLt
    let component := matched.forward index
    packet.2.labels.length = curve.infinityBasePower ∧
      (∀ sheet, sheet ∈ packet.2.labels ↔ (anchor sheet).1 = component) ∧
      (∀ position : Position products.components.decomposition,
        position.1 = component → ∃ localIndex : Fin packet.2.labels.length,
          anchor (packet.2.get localIndex) = position)

/-- Read the exact component bijection and labels on a fine prefix table over the same ordinary frame. -/
private abbrev RefinedComponents (owner : FrameMesh neighborhoods higher)
    (anchor : Fin sheets → Position products.components.decomposition) :=
  ReadRefinedPrefix owner fun _ components =>
    {matched : Bijection components.components.length products.components.components.length //
      ComponentCoverage components anchor matched}

/-- Read the paid component correspondence from the original generic refinement construction. -/
private def refinedComponents (payments : SourcePayments grid initial requested) :
    RefinedComponents (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : FrameMesh neighborhoods higher)
      (anchorPosition payments) :=
  fun prefixes => ⟨refinedComponentBijection payments prefixes, refined_component_attachment payments prefixes⟩

variable {source : BranchGrid neighborhoods higher} {domains : ChartDomains source}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {collarStart : Nat} {collarRequest : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {collars : Collars (domains := domains) realized collarStart collarRequest squareAt}
  {fine : collars.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps collars fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The saved cap perimeter has the exact return map of its original paid ordinary frame.

The same framed mesh transports the original prefix readback to the
physical cap attachment. The equality identifies the actual sheet
bijections, including the map at the final round.
-/
public theorem attached_returned_eq (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) :
    (FrameSources.Prefixes.returned perimeter.prefixes) = FrameSources.Prefixes.returned payments.coarse := by
  let original : FrameMesh neighborhoods higher := ⟨⟨grid.source, grid.framed⟩, grid.meshes⟩
  let chart : FrameMesh neighborhoods higher := ⟨⟨source, domains.val⟩, prepared⟩
  let returned := FrameSources.Prefixes.returned payments.coarse
  let read (owner : FrameMesh neighborhoods higher) :=
    ReadRefinedPrefix owner (fun action _ => action = returned)
  have before : read original :=
    fun prefixes => FrameSources.refinement_returned_eq payments.coarse prefixes
  have after : read chart := @Eq.ndrec _ original read before chart same
  exact after (extra := fine.1) perimeter.prefixes

/-- The actual attached fine perimeter has the count of the original paid infinity charts.

The source agreement identifies the framed grid and its ordinary cell
preparation before reading any prefixes. The count consumes the existing
fine prefix table on the saved cap attachment and the original payments
on the original coarse frame.
-/
public theorem attached_components_length (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) :
    perimeter.decomposition.components.length = curve.ramificationDivisor := by
  let original : FrameMesh neighborhoods higher := ⟨⟨grid.source, grid.framed⟩, grid.meshes⟩
  let chart : FrameMesh neighborhoods higher := ⟨⟨source, domains.val⟩, prepared⟩
  have paid : RefinedCount original := refinedCount payments
  have count : RefinedCount chart :=
    @Eq.ndrec _ original (fun owner => RefinedCount owner) paid chart same
  exact count (extra := fine.1) perimeter.prefixes

/-- Identify every actual attached return component with its original paid infinity chart.

The matched component and the full native label positions come from the
same fine prefixes. The exact framed mesh equality transports the original
reader, preserving labels and both directions of its finite bijection.
-/
public def attachedComponentBijection (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) :
    {matched : Bijection perimeter.decomposition.components.length products.components.components.length //
      ∀ index : Fin perimeter.decomposition.components.length,
        let packet := perimeter.decomposition.components[index.val]'index.isLt
        let component := matched.forward index
        packet.2.labels.length = curve.infinityBasePower ∧
          (∀ sheet, sheet ∈ packet.2.labels ↔ (anchorPosition payments sheet).1 = component) ∧
          (∀ position : Position products.components.decomposition,
            position.1 = component → ∃ localIndex : Fin packet.2.labels.length,
              anchorPosition payments (packet.2.get localIndex) = position)} :=
  let original : FrameMesh neighborhoods higher := ⟨⟨grid.source, grid.framed⟩, grid.meshes⟩
  let chart : FrameMesh neighborhoods higher := ⟨⟨source, domains.val⟩, prepared⟩
  let matched : RefinedComponents chart (anchorPosition payments) :=
    @Eq.ndrec _ original (fun owner => RefinedComponents owner (anchorPosition payments))
      (refinedComponents payments) chart same
  matched (extra := fine.1) perimeter.prefixes

/-- The actual signed source position reads the original chart of its stored attached return packet.

The position is typed by the original fine source and its incoming
physical sheet. Reading that same packet's initial sheet identifies the
paid infinity component without selecting another occurrence.
-/
public theorem attached_source_component (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) {fineSource : Fin attached.2.1.positions.length} {sheet : Fin sheets}
    (located : perimeter.SourcePosition fineSource sheet) :
    (anchorPosition payments (perimeter.decomposition.read located.val)).1 =
      (attachedComponentBijection payments same perimeter).val.forward located.val.1 := by
  let position := located.val
  let packet := perimeter.decomposition.components[position.1.val]'position.1.isLt
  have member : perimeter.decomposition.read position ∈ packet.2.labels := List.getElem_mem position.2.isLt
  exact (((attachedComponentBijection payments same perimeter).property position.1).2.1
    (perimeter.decomposition.read position)).1 member

/-- The paid chart of an original seed is the chart of its actual attached return packet.

The supplied signed occurrence and fine incoming action identify the seed
of the stored packet and round. The original chart correspondence reads
that same seed in the retained paid frame.
-/
public theorem attached_seed_component (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (perimeter : attached.Perimeter) {fineSource : Fin attached.2.1.positions.length} {sheet : Fin sheets}
    (located : perimeter.SourcePosition fineSource sheet) (seed : Fin sheets)
    (incoming : (perimeter.incoming.values fineSource).forward seed = sheet) :
    (anchorPosition payments seed).1 =
      (attachedComponentBijection payments same perimeter).val.forward located.val.1 := by
  let chart (label : Fin sheets) := (anchorPosition payments label).1
  have read := perimeter.sourcePosition_seed seed located incoming
  exact (congrArg chart read.symm).trans (attached_source_component payments same perimeter located)

/-- The same compact closed attachment realizes the original curve's Riemann–Hurwitz count.

The original infinity component bijection supplies the count on this
perimeter directly, across the exact framed ordinary cell owner. The
closed triangulation retains the original branch caps and all its
infinity fans, including the non-coprime families.
-/
public theorem compactClosure_eulerCharacteristic_eq_riemannHurwitz
    {perimeter : attached.Perimeter} (payments : SourcePayments grid initial requested)
    (same :
      let Mesh := fun frame : (base : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing base =>
        BoundaryGrid.Meshes frame.2
      (⟨⟨grid.source, grid.framed⟩, grid.meshes⟩ : Sigma Mesh) = ⟨⟨source, domains.val⟩, prepared⟩)
    (closed : perimeter.Closure) :
    (compactClosure closed).eulerCharacteristic = 2 * (sheets : Int) - (curve.branchProfile.totalDefect : Int) :=
  FrameAttachment.Perimeter.compactClosure_eulerCharacteristic_eq_riemannHurwitz closed
    (attached_components_length payments same perimeter)

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
