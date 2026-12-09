module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Rim.Ray
public import Purelib.Curves.Superelliptic.Infinity.Orbit.Refinement
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Refinement.Incoming
public import Purelib.Data.Fin.Bijection.Decomposition.Positions
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Incoming
import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.Sewing
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-! # Exterior-ray images on the retained original infinity components -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Vector (DependentVector)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement
open Exteriors (Occurrence)
open Exteriors.Sewing.Vertices.Meshes (Incidence)
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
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
  {fineWords : DependentVector (fun row =>
    fineSources.Word (2 ^ (saved.meshes.cells.depth + extra)) rfl row (fineRegulars.get row))}
  {fineNative : DependentVector (fun row => (fineWords.get row).Prefixes)}

variable {fineOccurrences : fineSources.SourceOccurrences}
  {finePrefixes : FrameSources.Prefixes fineActions}

/-- The affine coverage retained at a selected signed fine ray and an original fine return position.

The same fine ray supplies the original position and its dyadic
child. The exact signed word carries the physical sheet read from the
incoming table. The original paid source and the actual chart at the
ray clock both have the component of the selected fine return position.
-/
@[expose] public def ExteriorRayImages (payments : SourcePayments saved initial requested)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (position : Position finePrefixes.components)
    {query : Canonical} (ray : fineOccurrences.ExteriorRay query)
    (intervals : List Subdivision.ParameterEdge) : Type _ :=
  let coarse := FrameSources.refinementCoordinates saved.sources fineSources ray.2.1
  let seed := finePrefixes.components.read position
  let paid := payments.atIncoming payments.incoming seed coarse.1
  (word : Occurrence.Subdivision fineExteriors (saved.occurrences.get coarse.1) extra
    ((payments.incoming.values coarse.1).forward seed) intervals) ×
  (base : SourceVertexPayments.ExteriorRayBase ray ⟨coarse, rfl⟩ paid word) ×
  {_images : base.2.1.val.NamedRayImages base.2.2 //
    (fineIncoming.values ray.2.1).forward seed = word.incoming (Fin.cast word.edges_length.symm coarse.2) ∧
    paid.values.endpoints.val.1.component = (payments.refinedComponentBijection finePrefixes).forward position.1 ∧
    base.2.1.val.component = (payments.refinedComponentBijection finePrefixes).forward position.1}

/-- Prepare both original affine images at an already located signed exterior ray.

The supplied physical hit retains the exact source and local clock.
That hit selects the same original subdivision and scheduled Point for
the two affine channels.
-/
public def prepareExteriorRayImagesOnRay (payments : SourcePayments saved initial requested)
    (fineOccurrences : fineSources.SourceOccurrences)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (position : Position finePrefixes.components)
    (refines : RefinesSides saved.meshes.refined fine)
    (left right : Subdivision.Endpoint) (left_eq : left.parameter = 0) (right_eq : right.parameter = 1)
    (intervals : List Subdivision.ParameterEdge)
    (intervals_eq : intervals = Subdivision.dyadicEdges extra left right)
    {query : Canonical} (ray : fineOccurrences.ExteriorRay query) :
    payments.ExteriorRayImages fineIncoming position ray intervals := by
  let coarse := FrameSources.refinementCoordinates saved.sources fineSources ray.2.1
  let seed := finePrefixes.components.read position
  let source := payments.get coarse.1
  let localSheet := (payments.incoming.values coarse.1).forward seed
  let paid := source.2.get localSheet
  let word := Occurrence.prepareSubdivision fineExteriors refines (saved.occurrences.get coarse.1)
    extra (Nat.add_sub_cancel_left saved.meshes.cells.depth extra).symm
    localSheet left right left_eq right_eq intervals intervals_eq
  let base := SourceVertexPayments.prepareExteriorRayBase ray ⟨coarse, rfl⟩ paid word
  let images := base.2.1.val.prepareNamedRayImages base.2.2
  have child := FrameSources.subdivision_incoming_at saved.occurrences payments.incoming fineIncoming
    refines coarse.1 seed word coarse.2
  have fineSource := FrameSources.refinementSource_coordinates saved.sources fineSources ray.2.1
  have incoming := (congrArg (fun source => (fineIncoming.values source).forward seed) fineSource).symm.trans child
  have member : seed ∈ (finePrefixes.components.components[position.1.val]'position.1.isLt).2.labels :=
    List.getElem_mem position.2.isLt
  have component := ((payments.refined_component_attachment finePrefixes position.1).2.1 seed).1 member
  have anchor := (payments.source_component seed coarse.1).trans component
  exact ⟨word, base, images, incoming, anchor, base.2.1.property.2.trans anchor⟩

/-- Prepare both affine images at the actual exterior ray of the supplied return position.

The physical locator is run once. Its hit selects the signed original
subdivision, paid source and child clock. The chart inverse consumes
the same name that proves the affine base equals the original query.
-/
public def prepareExteriorRayImages (payments : SourcePayments saved initial requested)
    (fineOccurrences : fineSources.SourceOccurrences)
    (fineIncoming : FrameSources.Incoming fineWords finePrefixes fineNative)
    (position : Position finePrefixes.components)
    (refines : RefinesSides saved.meshes.refined fine)
    (left right : Subdivision.Endpoint) (left_eq : left.parameter = 0) (right_eq : right.parameter = 1)
    (intervals : List Subdivision.ParameterEdge)
    (intervals_eq : intervals = Subdivision.dyadicEdges extra left right)
    (query : Canonical) (outside : ¬ saved.framed.bank.ambient.StrictContains query) :
    (ray : fineOccurrences.ExteriorRay query) × payments.ExteriorRayImages fineIncoming position ray intervals :=
  let ray := fineOccurrences.intersectExteriorRay query outside
  ⟨ray, prepareExteriorRayImagesOnRay payments fineOccurrences fineIncoming position refines
    left right left_eq right_eq intervals intervals_eq ray⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
