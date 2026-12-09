module

public import Purelib.Curves.Superelliptic.Infinity.Orbit
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Incoming
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Data.Fin.Cardinality
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy

/-! # Original infinity components of the retained refined perimeter -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {initial requested extra : Nat}
  {fine : Refinement saved.meshes.cells (saved.meshes.cells.depth + extra)}
  {fineExteriors : Exteriors fine} {fineSewing : fineExteriors.Sewing}
  {fineVertices : VertexBank fine} {fineIdentified : fineSewing.Vertices fineVertices}
  {fineMeshes : fineIdentified.Meshes} {fineAssembly : Incidence fineMeshes}
  {fineNeighbors : saved.meshes.faces.NeighborBank} {fineSides : fineSewing.Sides fineNeighbors}
  {fineBoundary : fineAssembly.BoundaryPreparation fineSides}
  {fineSources : fineBoundary.FrameSources saved.framed.frame saved.framed.exterior}
  {fineRegulars : DependentVector (fun row : Fin fineSources.entries.length =>
    {face : Fin saved.meshes.faces.regulars.length //
      (saved.meshes.faces.regularAt face).cell = (fineSources.entries[row.val]'row.isLt).1})}
  {fineActions : fineSources.Actions fineRegulars}

/-- Match the supplied fine perimeter components with the original infinity chart components.

The fine and paid coarse lists read the same signed grid actions in order.
The comparison consumes the original complete fine packet list and the
actual paid first-table anchor, preserving each packet's original base.
-/
public def refinedComponentBijection (payments : SourcePayments saved initial requested)
    (prefixes : FrameSources.Prefixes fineActions) :
    Bijection prefixes.components.components.length prepared.components.components.length :=
  componentBijection payments (FrameSources.refinement_returned_eq payments.coarse prefixes) prefixes.components

/-- Read the original labels and exact infinity positions of one retained fine return packet.

Its displayed component is the forward image of its actual fine index.
Every original position of that component is reached at a supplied fine
label position, and its other original sheet labels do not occur there.
-/
public theorem refined_component_attachment (payments : SourcePayments saved initial requested)
    (prefixes : FrameSources.Prefixes fineActions) (index : Fin prefixes.components.components.length) :
    let packet := prefixes.components.components[index.val]'index.isLt
    let component := (refinedComponentBijection payments prefixes).forward index
    packet.2.labels.length = curve.infinityBasePower ∧
      (∀ sheet, sheet ∈ packet.2.labels ↔ (anchorPosition payments sheet).1 = component) ∧
      (∀ position : Position prepared.components.decomposition,
        position.1 = component → ∃ localIndex : Fin packet.2.labels.length,
          anchorPosition payments (packet.2.get localIndex) = position) := by
  let same := FrameSources.refinement_returned_eq payments.coarse prefixes
  let packet := prefixes.components.components[index.val]'index.isLt
  have componentRead : (refinedComponentBijection payments prefixes).forward index =
      (anchorPosition payments packet.1).1 :=
    componentBijection_forward payments same prefixes.components index
  change packet.2.labels.length = curve.infinityBasePower ∧ _ ∧ _
  rewrite [componentRead]
  exact return_orbit_attachment payments same packet.2

/-- The retained fine outer return has exactly the original ramification-divisor number of components. -/
public theorem refined_components_length (payments : SourcePayments saved initial requested)
    (prefixes : FrameSources.Prefixes fineActions) :
    prefixes.components.components.length = curve.ramificationDivisor := by
  let components := refinedComponentBijection payments prefixes
  have inverseInjective : Function.Injective components.backward := by
    intro first second same
    exact (components.forward_backward first).symm.trans
      ((congrArg components.forward same).trans (components.forward_backward second))
  have bound := Nat.le_antisymm
    (Cardinality.fin_card_le_of_injective_direct components.forward components.forward_injective)
    (Cardinality.fin_card_le_of_injective_direct components.backward inverseInjective)
  exact bound.trans prepared.components.components_length

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
