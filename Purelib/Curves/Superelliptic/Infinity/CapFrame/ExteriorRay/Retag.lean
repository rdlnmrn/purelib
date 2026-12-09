module

public import Purelib.Curves.Superelliptic.Infinity.CapFrame
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame.Ray
public import Purelib.Curves.Superelliptic.Branches.Perimeter
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Vector.Dependent

/-! # The original signed exterior ray under the paid frame owner -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.SourcePayments

open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open BranchGrid (Framed)
open BranchGrid.LiftedMeshes.VertexPreparation (Collars)
open BranchGrid.PuncturedFaces.CellMeshes (Refinement)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement (RefinesSides)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes (Incidence)
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation

variable {sheets : Nat} {curve : Curve sheets} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

/-- The exact frame and vertex owner of an ordinary chart realization. -/
public abbrev OrdinaryRealization (neighborhoods : Neighborhoods curve)
    (higher : 1 < curve.polynomial.natDegree) :=
  (frame : (source : BoundaryGrid.Source neighborhoods higher) × BoundaryGrid.Framing source) ×
    (meshes : BoundaryGrid.Meshes frame.2) × BoundaryGrid.Realized meshes

/-- The coarse prefix tables, native prefix tables and incoming sheet permutations of a refined perimeter. -/
@[expose] public def RefinedPerimeterTail
    {ordinary : OrdinaryRealization neighborhoods higher} {extra : Nat}
    {fine : {value : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra) //
      RefinesSides ordinary.2.1.refined value}}
    {realized : ordinary.2.1.VertexPreparation ⟨ordinary.2.1.cells.depth + extra, fine.val⟩}
    {assembly : Incidence realized.meshes} {sides : realized.SidePreparation}
    {boundary : assembly.BoundaryPreparation sides.sides}
    (sources : boundary.FrameSources ordinary.1.2.frame ordinary.1.2.exterior)
    (regulars : DependentVector (fun row : Fin sources.entries.length =>
      {face : Fin ordinary.2.1.faces.regulars.length //
        (ordinary.2.1.faces.regularAt face).cell = (sources.entries[row.val]'row.isLt).1}))
    (words : DependentVector (fun row =>
      sources.Word (2 ^ (ordinary.2.1.cells.depth + extra)) rfl row (regulars.get row)))
    (actions : sources.Actions regulars) : Type _ :=
  (prefixes : FrameSources.Prefixes actions) ×
    (native : DependentVector (fun row => (words.get row).Prefixes)) ×
    FrameSources.Incoming words prefixes native

/-- The attached perimeter words, coarse actions, prefix tables and incoming sheet permutations.

All six tables share the same refined boundary frame sources over the
ordinary realization at the added dyadic depth. Each projection reads
that identical retained table without rebuilding any word or prefix.
-/
@[expose] public def RefinedPerimeterData
    {ordinary : OrdinaryRealization neighborhoods higher} {extra : Nat}
    {fine : {value : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra) //
      RefinesSides ordinary.2.1.refined value}}
    {realized : ordinary.2.1.VertexPreparation ⟨ordinary.2.1.cells.depth + extra, fine.val⟩}
    {assembly : Incidence realized.meshes} {sides : realized.SidePreparation}
    {boundary : assembly.BoundaryPreparation sides.sides}
    (sources : boundary.FrameSources ordinary.1.2.frame ordinary.1.2.exterior) : Type _ :=
  (regulars : DependentVector (fun row : Fin sources.entries.length =>
    {face : Fin ordinary.2.1.faces.regulars.length //
      (ordinary.2.1.faces.regularAt face).cell = (sources.entries[row.val]'row.isLt).1})) ×
  (words : DependentVector (fun row =>
    sources.Word (2 ^ (ordinary.2.1.cells.depth + extra)) rfl row (regulars.get row))) ×
  ((actions : sources.Actions regulars) ×
    RefinedPerimeterTail (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary)
      sources regulars words actions)

namespace RefinedPerimeterData

variable {ordinary : OrdinaryRealization neighborhoods higher} {extra : Nat}
  {fine : {value : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra) //
    RefinesSides ordinary.2.1.refined value}}
  {realized : ordinary.2.1.VertexPreparation ⟨ordinary.2.1.cells.depth + extra, fine.val⟩}
  {assembly : Incidence realized.meshes} {sides : realized.SidePreparation}
  {boundary : assembly.BoundaryPreparation sides.sides}
  {sources : boundary.FrameSources ordinary.1.2.frame ordinary.1.2.exterior}

/-- Read the regular face index associated with each refined source row. -/
@[expose] public def regulars
    (data : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary) sources) :
    DependentVector (fun row : Fin sources.entries.length =>
      {face : Fin ordinary.2.1.faces.regulars.length //
        (ordinary.2.1.faces.regularAt face).cell = (sources.entries[row.val]'row.isLt).1}) :=
  data.1

/-- Read the signed edge word for each refined source row. -/
@[expose] public def words
    (data : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary) sources) :
    DependentVector (fun row =>
      sources.Word (2 ^ (ordinary.2.1.cells.depth + extra)) rfl row (data.regulars.get row)) :=
  data.2.1

/-- Read the coarse boundary actions on the retained regular faces. -/
@[expose] public def actions
    (data : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary) sources) :
    sources.Actions data.regulars :=
  data.2.2.1

/-- Read the coarse prefix tables and return components of the refined actions. -/
@[expose] public def prefixes
    (data : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary) sources) :
    FrameSources.Prefixes data.actions :=
  data.2.2.2.1

/-- Read the native prefix tables along each refined source word. -/
@[expose] public def native
    (data : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary) sources) :
    DependentVector (fun row => (data.words.get row).Prefixes) :=
  data.2.2.2.2.1

/-- Read the incoming sheet permutations connecting the refined words and prefixes. -/
@[expose] public def incoming
    (data : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := fine)
      (realized := realized) (assembly := assembly) (sides := sides) (boundary := boundary) sources) :
    FrameSources.Incoming data.words data.prefixes data.native :=
  data.2.2.2.2.2

end RefinedPerimeterData

/-- The refined mesh, vertex preparation and incidence assembly of a refined ray source. -/
@[expose] public def RefinedMeshSpine
    (ordinary : OrdinaryRealization neighborhoods higher) (extra : Nat) : Type _ :=
  (fine : {value : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra) //
    RefinesSides ordinary.2.1.refined value}) ×
  (realized : ordinary.2.1.VertexPreparation ⟨ordinary.2.1.cells.depth + extra, fine.val⟩) ×
  Incidence realized.meshes

/-- The side preparation, boundary preparation and signed frame sources of a refined ray source. -/
@[expose] public def RefinedBoundarySpine
    (ordinary : OrdinaryRealization neighborhoods higher) (extra : Nat)
    (mesh : RefinedMeshSpine ordinary extra) : Type _ :=
  (sides : mesh.2.1.SidePreparation) ×
  (boundary : mesh.2.2.BoundaryPreparation sides.sides) ×
  boundary.FrameSources ordinary.1.2.frame ordinary.1.2.exterior

/-- The source occurrences, attached perimeter, return position and signed ray of a refined ray source. -/
@[expose] public def RefinedRayTail
    (ordinary : OrdinaryRealization neighborhoods higher) (extra : Nat) (query : Canonical)
    (seed : Fin sheets) (mesh : RefinedMeshSpine ordinary extra)
    (boundarySpine : RefinedBoundarySpine ordinary extra mesh) : Type _ :=
  (occurrences : boundarySpine.2.2.SourceOccurrences) ×
  (perimeter : RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := mesh.1)
    (realized := mesh.2.1) (assembly := mesh.2.2) (sides := boundarySpine.1)
    (boundary := boundarySpine.2.1) boundarySpine.2.2) ×
  ({value : Position perimeter.prefixes.components // perimeter.prefixes.components.read value = seed} ×
    occurrences.ExteriorRay query)

/-- The attached fine perimeter and the original selected return and signed ray over an ordinary frame.

The fine rows keep the same realization, incidence, side bank and
source occurrences. The final fields are the attached native prefix
tables, a bounded return position, and its actual signed ray.
-/
@[expose] public def RefinedRaySource
    (ordinary : OrdinaryRealization neighborhoods higher) (extra : Nat) (query : Canonical)
    (seed : Fin sheets) : Type _ :=
  (mesh : RefinedMeshSpine ordinary extra) ×
  (boundarySpine : RefinedBoundarySpine ordinary extra mesh) ×
  RefinedRayTail ordinary extra query seed mesh boundarySpine

namespace RefinedRaySource

variable {ordinary : OrdinaryRealization neighborhoods higher}
  {extra : Nat} {query : Canonical} {seed : Fin sheets}

/-- Read the refined mesh at the added dyadic depth with its side-refinement certificate. -/
@[expose] public def fine (source : RefinedRaySource ordinary extra query seed) :
    {value : Refinement ordinary.2.1.cells (ordinary.2.1.cells.depth + extra) //
      RefinesSides ordinary.2.1.refined value} :=
  source.1.1

/-- Read the vertex preparation materialized on the refined mesh. -/
@[expose] public def realized (source : RefinedRaySource ordinary extra query seed) :
    ordinary.2.1.VertexPreparation ⟨ordinary.2.1.cells.depth + extra, source.fine.val⟩ :=
  source.1.2.1

/-- Read the incidence assembly of the refined realized meshes. -/
@[expose] public def assembly (source : RefinedRaySource ordinary extra query seed) :
    Incidence source.realized.meshes :=
  source.1.2.2

/-- Read the side preparation on the refined realized meshes. -/
@[expose] public def sides (source : RefinedRaySource ordinary extra query seed) :
    source.realized.SidePreparation :=
  source.2.1.1

/-- Read the boundary preparation built from the refined assembly and side bank. -/
@[expose] public def boundary (source : RefinedRaySource ordinary extra query seed) :
    source.assembly.BoundaryPreparation source.sides.sides :=
  source.2.1.2.1

/-- Read the signed frame sources of the refined boundary over the ordinary frame. -/
@[expose] public def sources (source : RefinedRaySource ordinary extra query seed) :
    source.boundary.FrameSources ordinary.1.2.frame ordinary.1.2.exterior :=
  source.2.1.2.2

/-- Read the source occurrences of the refined frame sources. -/
@[expose] public def occurrences (source : RefinedRaySource ordinary extra query seed) :
    source.sources.SourceOccurrences :=
  source.2.2.1

/-- Read the attached perimeter words, coarse actions, prefix tables and incoming permutations. -/
@[expose] public def perimeter (source : RefinedRaySource ordinary extra query seed) :
    RefinedPerimeterData (ordinary := ordinary) (extra := extra) (fine := source.fine)
      (realized := source.realized) (assembly := source.assembly) (sides := source.sides)
      (boundary := source.boundary) source.sources :=
  source.2.2.2.1

/-- Read the selected return-component position whose readback is the supplied seed. -/
@[expose] public def position (source : RefinedRaySource ordinary extra query seed) :
    {value : Position source.perimeter.prefixes.components //
      source.perimeter.prefixes.components.read value = seed} :=
  source.2.2.2.2.1

/-- Read the actual signed exterior ray hit for the supplied query point. -/
@[expose] public def ray (source : RefinedRaySource ordinary extra query seed) :
    source.occurrences.ExteriorRay query :=
  source.2.2.2.2.2

/-- Read the regular face index associated with each refined source row. -/
@[expose] public def regulars (source : RefinedRaySource ordinary extra query seed) :
    DependentVector (fun row : Fin source.sources.entries.length =>
      {face : Fin ordinary.2.1.faces.regulars.length //
        (ordinary.2.1.faces.regularAt face).cell = (source.sources.entries[row.val]'row.isLt).1}) :=
  source.perimeter.regulars

/-- Read the signed edge word for each refined source row. -/
@[expose] public def words (source : RefinedRaySource ordinary extra query seed) :
    DependentVector (fun row =>
      source.sources.Word (2 ^ (ordinary.2.1.cells.depth + extra)) rfl row (source.regulars.get row)) :=
  source.perimeter.words

/-- Read the coarse boundary actions on the retained regular faces. -/
@[expose] public def actions (source : RefinedRaySource ordinary extra query seed) :
    source.sources.Actions source.regulars :=
  source.perimeter.actions

/-- Read the coarse prefix tables and return components of the refined actions. -/
@[expose] public def prefixes (source : RefinedRaySource ordinary extra query seed) :
    FrameSources.Prefixes source.actions :=
  source.perimeter.prefixes

/-- Read the native prefix tables along each refined source word. -/
@[expose] public def native (source : RefinedRaySource ordinary extra query seed) :
    DependentVector (fun row => (source.words.get row).Prefixes) :=
  source.perimeter.native

/-- Read the incoming sheet permutations connecting the refined words and prefixes. -/
@[expose] public def incoming (source : RefinedRaySource ordinary extra query seed) :
    FrameSources.Incoming source.words source.prefixes source.native :=
  source.perimeter.incoming

end RefinedRaySource

/-- Retag the complete attached perimeter through the original ordinary realization equality. -/
public def retagExteriorRay {before after : OrdinaryRealization neighborhoods higher}
    (same : before = after) (extra : Nat) (query : Canonical) {seed : Fin sheets}
    (perimeter : RefinedRaySource before extra query seed) :
    RefinedRaySource after extra query seed :=
  Eq.ndrec (motive := fun owner => RefinedRaySource owner extra query seed) perimeter same

/-- The retag preserves the complete retained perimeter and its exact original return position and signed ray. -/
public theorem retagExteriorRay_heq {before after : OrdinaryRealization neighborhoods higher}
    (same : before = after) (extra : Nat) (query : Canonical) {seed : Fin sheets}
    (perimeter : RefinedRaySource before extra query seed) :
    HEq (retagExteriorRay same extra query perimeter) perimeter := by
  cases same
  rfl

/-- Read the attached perimeter's original fine realization, sources, labels and selected position. -/
public def exteriorRayOfAttachment
    {source : BoundaryGrid.Source neighborhoods higher} (domains : Framed.ChartDomains source)
    {prepared : BoundaryGrid.Meshes domains.val} {realized : BoundaryGrid.Realized prepared}
    {collarStart : Nat} {collarRequest : Rational} {collars : realized.Collars collarStart collarRequest}
    (fine : collars.Refinement)
    (fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩)
    {caps : Collars.Caps collars fine fineRealized}
    (attached : Collars.Caps.FrameAttachment fineRealized caps)
    (perimeter : attached.Perimeter) {seed : Fin sheets}
    (position : {value : Position perimeter.prefixes.components // perimeter.prefixes.components.read value = seed})
    {query : Canonical} (ray : attached.2.2.ExteriorRay query) :
    RefinedRaySource
      (⟨⟨source, domains.val⟩, prepared, realized⟩ : OrdinaryRealization neighborhoods higher) fine.1 query seed :=
  ⟨⟨⟨fine.2.val, fine.2.property.2.1⟩, fineRealized, attached.1.val.assembly⟩,
    ⟨attached.1.val.sidePreparation, attached.1.val.boundary, attached.2.1⟩,
    attached.2.2,
    ⟨perimeter.regulars, perimeter.words, perimeter.actions, perimeter.prefixes, perimeter.native,
      perimeter.incoming⟩, position, ray⟩

end BoundaryGrid.SourcePayments
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
