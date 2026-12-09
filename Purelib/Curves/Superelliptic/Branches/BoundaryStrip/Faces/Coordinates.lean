module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Vertices
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Points
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coordinates
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Indexed
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Points
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Data.Rat.Fraction
import Purelib.Riemann.Branches.ClearSheetContinuation

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Saved outer paired images compare with both channels of the same fine
triangle-host endpoint. Direct row-major labels retain the original point
cache and fine-word host, without preparing another program or coordinate. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Fin.Product
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Basic (Named)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {overlaps : BranchOverlaps cycle start} {path : ParameterPath overlaps requested}

/-- Transport the same paired comparison to one saved common-bank vertex.

Only the scalar coordinate equality and original whole-program comparison
are composed; neither endpoint image nor vertex bank is reconstructed.
-/
private def paired_common_targets {image : CoherentNamed × CoherentNamed}
    {firstCoordinate lastCoordinate : Gaussian.Basic.Canonical}
    {firstValue lastValue : CoherentNamed}
    (compared : NamedEquivalent image.1.name (Named.exact firstCoordinate) ×
      NamedEquivalent image.2.name firstValue.name)
    (coordinate : firstCoordinate = lastCoordinate)
    (value : NamedEquivalent firstValue.name lastValue.name) :
    NamedEquivalent image.1.name (Named.exact lastCoordinate) ×
      NamedEquivalent image.2.name lastValue.name :=
  ⟨compared.1.transport (Eq.refl _) (congrArg Named.exact coordinate), compared.2.trans value⟩

namespace RefinedEntry.OuterPoint

/-- Both saved outer image channels compare with the same original fine host finish.

The x channel targets its exact rational base coordinate and the y channel
targets its stored original root program. The same saved child, prepared
input and image feed the two original comparisons; no producer is replayed.
-/
public def fine_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    {entry : RefinedEntry polygon (common - path.sampling.depth) saved}
    (point : OuterPoint polygon spatial entry) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.finish
    NamedEquivalent point.image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent point.image.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex
  let packet := packet_images polygon point
  have base := entry.right_coordinate spatial words point.actual point.actual_eq
  let root := entry.equivalent_right_preparation spatial words retains
    point.actual point.actual_eq point.prepared point.prepared_eq
  exact ⟨packet.1.transport (Eq.refl _) (congrArg Named.exact base.symm),
    packet.2.trans (root.transport (congrArg (fun value : CoherentNamed => value.name) point.value_eq)
      (Eq.refl _))⟩

end RefinedEntry.OuterPoint

namespace RefinedEntry.OuterPoint

/-- The same saved outer image channels compare with its actual finer common-bank endpoint.

The local exact coordinate is transported by the original cellMap reading;
the complete local root-program comparison composes with cellMap_value.
The original saved point, image and host banks are consumed directly.
-/
public def fine_common_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : CellMeshes.Refinement.Retains refined fine)
    {entry : RefinedEntry polygon (common - path.sampling.depth) saved}
    (point : OuterPoint polygon spatial entry) :
    let target := entry.commonEndpoint spatial words fineIdentified true
    NamedEquivalent point.image.1.name (Named.exact (fineVertices.coordinate target)) ×
      NamedEquivalent point.image.2.name (fineVertices.value target).name := by
  intro target
  let sourceIndex := row polygon entry.parent.index
  let selected := words.get sourceIndex
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
  let face := (boundary.occurrence selected.source.position).face
  let vertex := (selected.hosts.get hostPosition).edge.finish
  have endpoint : target = fineIdentified.cellMap face vertex :=
    RefinedEntry.commonEndpoint_eq spatial words fineIdentified entry true
  have coordinate := (fineIdentified.cellMap_coordinate face vertex).trans
    (congrArg fineVertices.coordinate endpoint).symm
  let value := (fineIdentified.cellMap_value face vertex).transport (Eq.refl _)
    (congrArg (fun index => (fineVertices.value index).name) endpoint).symm
  let compared := fine_images polygon spatial words retains point
  exact paired_common_targets compared coordinate value

end RefinedEntry.OuterPoint

namespace RefinedEntry

/-- The two original cap-image channels of the same saved left node compare to its fine host start. -/
private def left_node_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.start
    let originalImages := (actual.val.1.readings.capCoordinate sourceIndex).image
    NamedEquivalent originalImages.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent originalImages.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex originalImages
  let node := spatial.chords[(entry.spatialIndex spatial).val]'(entry.spatialIndex spatial).isLt
  have nodeEq : node = actual.val :=
    (entry.spatialIndex_points spatial).trans (congrArg Subtype.val actual_eq).symm
  have sampleEq := congrArg (fun chord : ParameterChord overlaps path.sampling.stage =>
    (Occurrence.Samples.value (inside := chord.1.endpoint.inside)
      (chord.1.readings.samples sourceIndex)).name) nodeEq
  let root := (FineWords.equivalent_left_node words retains sourceIndex globalPosition).transport
    sampleEq (Eq.refl _)
  have base := entry.left_coordinate spatial words actual actual_eq
  let affine := actual.val.1.readings.cap_base sourceIndex
  have target := (source_point cycle sourceIndex actual.val.1.endpoint.parameter).symm.trans base.symm
  exact ⟨affine.transport (Eq.refl _) (congrArg Named.exact target),
    (actual.val.1.readings.cap_parameter sourceIndex).trans root⟩

/-- The same saved right node's original cap-image channels compare to its fine host finish. -/
private def right_node_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.finish
    let originalImages := (actual.val.2.readings.capCoordinate sourceIndex).image
    NamedEquivalent originalImages.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent originalImages.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex originalImages
  let node := spatial.chords[(entry.spatialIndex spatial).val]'(entry.spatialIndex spatial).isLt
  have nodeEq : node = actual.val :=
    (entry.spatialIndex_points spatial).trans (congrArg Subtype.val actual_eq).symm
  have sampleEq := congrArg (fun chord : ParameterChord overlaps path.sampling.stage =>
    (Occurrence.Samples.value (inside := chord.2.endpoint.inside)
      (chord.2.readings.samples sourceIndex)).name) nodeEq
  let root := (FineWords.equivalent_right_node words retains sourceIndex globalPosition).transport
    sampleEq (Eq.refl _)
  have base := entry.right_coordinate spatial words actual actual_eq
  let affine := actual.val.2.readings.cap_base sourceIndex
  have target := (source_point cycle sourceIndex actual.val.2.endpoint.parameter).symm.trans base.symm
  exact ⟨affine.transport (Eq.refl _) (congrArg Named.exact target),
    (actual.val.2.readings.cap_parameter sourceIndex).trans root⟩

/-- The retained original outer source image compares with the same first native fine host start.

The first child keeps the complete old ParameterPoint. The original bank
identity and source_image law transport that cache to the SAME stored
VertexPoints image; no source preparation or image is produced again.
-/
public def old_source_fine_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank) (first : entry.index.val = 0) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.start
    let image := old.outerImage entry.parent.index
    NamedEquivalent image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent image.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex image
  let compared := left_node_images polygon spatial words retains entry actual actual_eq
  have sourceEq : bank.source entry.parent.index = BoundaryCurve.source polygon entry.parent.index :=
    (congrArg (fun retained : EndpointBank polygon => retained.source entry.parent.index) bank_eq).trans
      (EndpointBank.source_eq polygon count count_eq entry.parent.index)
  have sameImage : image = (actual.val.1.readings.capCoordinate sourceIndex).image :=
    (old.outerImage_eq entry.parent.index).trans
      ((congrArg (fun prepared : Preparation polygon entry.parent.index 0 (by constructor <;> decide) =>
        (prepared.coordinate.image : CoherentNamed × CoherentNamed)) sourceEq).trans
        ((source_image polygon entry.parent.index).trans
          (congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
            (point.readings.capCoordinate sourceIndex).image)
            (entry.points_first spatial actual actual_eq first).symm)))
  exact ⟨compared.1.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name)
      sameImage).symm (Eq.refl _),
    compared.2.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name)
      sameImage).symm (Eq.refl _)⟩

/-- The retained successor outer source image compares with the same final native fine host finish.

The final forward child ends at the incoming old target cache. Its image
compares across the original cyclicJoin with the SAME saved outgoing
source image at the original successor label. This includes original
packet-row and final-to-first seams without equating independent samples.
-/
public def old_target_fine_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank) (embedded : polygon.Embedded)
    (last : entry.index.val + 1 = entry.parent.count) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.finish
    let next := Successor.cyclicSuccessor polygon.joinedReadings_pos entry.parent.index
    let image := old.outerImage next
    NamedEquivalent image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent image.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex next image
  let compared := right_node_images polygon spatial words retains entry actual actual_eq
  let joined := EndpointBank.cyclicJoin polygon bank count count_eq bank_eq embedded entry.parent.index
  have targetEq : bank.target entry.parent.index = BoundaryCurve.target polygon entry.parent.index :=
    (congrArg (fun retained : EndpointBank polygon => retained.target entry.parent.index) bank_eq).trans
      (EndpointBank.target_eq polygon count count_eq entry.parent.index)
  have targetImage : (bank.target entry.parent.index).coordinate.image =
      (actual.val.2.readings.capCoordinate sourceIndex).image :=
    (congrArg (fun prepared : Preparation polygon entry.parent.index 1 (by constructor <;> decide) =>
      (prepared.coordinate.image : CoherentNamed × CoherentNamed)) targetEq).trans
      ((target_image polygon entry.parent.index).trans
        (congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
          (point.readings.capCoordinate sourceIndex).image)
          (entry.points_last spatial actual actual_eq last).symm))
  have sourceImage := old.outerImage_eq next
  let incomingX := compared.1.transport
    (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) targetImage).symm (Eq.refl _)
  let incomingY := compared.2.transport
    (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) targetImage).symm (Eq.refl _)
  exact ⟨(joined.1.symm.transport
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name) sourceImage).symm
      (Eq.refl _)).trans incomingX,
    (joined.2.symm.transport
      (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name) sourceImage).symm
      (Eq.refl _)).trans incomingY⟩

end RefinedEntry

namespace OuterSubdivision.NewOuterPoints

/-- The direct middle-point code retains its original forward spatial host position.

The original bounded row and native child are transported by
pointAtCode_indices. Every finite cast preserves its scalar index; no
second reversal, division, lookup or coordinate preparation is used.
-/
public theorem pointAtCode_host_position (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (words : FineWords path common spatial fine fineExteriors)
    (index : Fin count) (child : Fin interior) :
    let actual := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      (Code.encode index child)
    let selected := words.get (row polygon actual.1.parent.index)
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (actual.1.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    hostPosition.val =
      (position polygon (Fin.cast count_eq index)).val * 2 ^ (common - path.sampling.depth) + child.val := by
  intro actual selected globalPosition hostPosition
  have same := pointAtCode_indices polygon count count_eq interior interior_eq indexed indexed_eq
    spatial points index child
  have parentEq : actual.1.parent.index = Fin.cast count_eq index := Fin.ext same.1
  have originalPosition := congrArg (fun originalIndex : Fin polygon.joinedReadings.length =>
    (position polygon originalIndex).val) parentEq
  exact (actual.1.spatialIndex_val spatial).trans
    ((congrArg (fun value : Nat => value * actual.1.parent.count + actual.1.index.val)
      originalPosition).trans
      ((congrArg (fun value : Nat => (position polygon (Fin.cast count_eq index)).val * value +
          actual.1.index.val) actual.1.parent.count_pow).trans
        (congrArg (fun value : Nat => (position polygon (Fin.cast count_eq index)).val *
          2 ^ (common - path.sampling.depth) + value) same.2)))

/-- A supplied total-assignment image at an appended code compares with that exact saved fine host.

The supplied image and its original assignment identity prevent another
assignment read during comparison. The code reads the same retained point
pair directly; there is no decoding, host search or point preparation.
-/
public def vertexImages_code_fine (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (code : Fin (interior * count)) (image : CoherentNamed × CoherentNamed)
    (image_eq : image = vertexImages polygon count count_eq interior interior_eq
      indexed indexed_eq spatial points bank old (Fin.natAdd (2 * count) code)) :
    let actual := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points code
    let sourceIndex := row polygon actual.1.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (actual.1.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.finish
    NamedEquivalent image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent image.2.name (mesh.vertices.value vertex).name := by
  intro actual sourceIndex selected globalPosition hostPosition mesh vertex
  let compared := RefinedEntry.OuterPoint.fine_images polygon spatial words retains actual.2
  have sameImage : image = actual.2.image := image_eq.trans
    (vertexImages_code polygon count count_eq interior interior_eq indexed indexed_eq spatial points bank old code)
  exact ⟨compared.1.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name)
      sameImage).symm (Eq.refl _),
    compared.2.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name)
      sameImage).symm (Eq.refl _)⟩

/-- An actual row/native-child middle image compares with the unchanged host selected by its original code.

The bounded row and native child use the original Code.encode labels.
The same pointAtCode cache is used by both channels; its existing
pointAtCode_indices readback retains both coordinates without another reversal.
-/
public def vertexImages_outerMiddle_fine (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (index : Fin count) (child : Fin interior) (image : CoherentNamed × CoherentNamed)
    (image_eq : image = vertexImages polygon count count_eq interior interior_eq
      indexed indexed_eq spatial points bank old (IndexedQuadrilaterals.outerMiddle index child)) :
    let actual := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      (Code.encode index child)
    let sourceIndex := row polygon actual.1.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (actual.1.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.finish
    NamedEquivalent image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent image.2.name (mesh.vertices.value vertex).name := by
  have codeImage : image = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old (Fin.natAdd (2 * count) (Code.encode index child)) :=
    (image_eq.trans (vertexImages_outerMiddle polygon count count_eq interior interior_eq
      indexed indexed_eq spatial points bank old index child)).trans
      (vertexImages_code polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points bank old (Code.encode index child)).symm
  exact vertexImages_code_fine polygon count count_eq interior interior_eq indexed indexed_eq
    spatial points bank old words retains (Code.encode index child) image codeImage

/-- A supplied retained outer-source assignment image compares with the first native fine host start. -/
public def vertexImages_outer_source_fine (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    (first : entry.index.val = 0) (image : CoherentNamed × CoherentNamed)
    (image_eq : image = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old (IndexedQuadrilaterals.retainVertex interior
        (IndexedQuadrilaterals.outerIndex (Fin.cast count_eq.symm entry.parent.index)))) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.start
    NamedEquivalent image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent image.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex
  let compared := RefinedEntry.old_source_fine_images polygon spatial words retains entry actual actual_eq
    count count_eq bank bank_eq old first
  have sameIndex : Fin.cast count_eq (Fin.cast count_eq.symm entry.parent.index) = entry.parent.index :=
    Fin.ext rfl
  have sameImage : image = old.outerImage entry.parent.index :=
    image_eq.trans ((vertexImages_outer polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old (Fin.cast count_eq.symm entry.parent.index)).trans
        (congrArg old.outerImage sameIndex))
  exact ⟨compared.1.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name)
      sameImage).symm (Eq.refl _),
    compared.2.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name)
      sameImage).symm (Eq.refl _)⟩

/-- A supplied retained successor outer assignment image compares with the final native fine host finish.

The old label is the original successor of the parent joined occurrence,
cast only to the same supplied count. The opposite cap traversal does not
reverse this packet endpoint or replace its saved outgoing source cache.
-/
public def vertexImages_outer_target_fine (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    (embedded : polygon.Embedded) (last : entry.index.val + 1 = entry.parent.count)
    (image : CoherentNamed × CoherentNamed)
    (image_eq : image = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old (IndexedQuadrilaterals.retainVertex interior
        (IndexedQuadrilaterals.outerIndex (Fin.cast count_eq.symm
          (Successor.cyclicSuccessor polygon.joinedReadings_pos entry.parent.index))))) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let vertex := (selected.hosts.get hostPosition).edge.finish
    NamedEquivalent image.1.name (Named.exact (mesh.vertices.coordinate vertex)) ×
      NamedEquivalent image.2.name (mesh.vertices.value vertex).name := by
  intro sourceIndex selected globalPosition hostPosition mesh vertex
  let next := Successor.cyclicSuccessor polygon.joinedReadings_pos entry.parent.index
  let compared := RefinedEntry.old_target_fine_images polygon spatial words retains entry actual actual_eq
    count count_eq bank bank_eq old embedded last
  have sameIndex : Fin.cast count_eq (Fin.cast count_eq.symm next) = next := Fin.ext rfl
  have sameImage : image = old.outerImage next :=
    image_eq.trans ((vertexImages_outer polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old (Fin.cast count_eq.symm next)).trans (congrArg old.outerImage sameIndex))
  exact ⟨compared.1.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.1.name)
      sameImage).symm (Eq.refl _),
    compared.2.transport (congrArg (fun pair : CoherentNamed × CoherentNamed => pair.2.name)
      sameImage).symm (Eq.refl _)⟩

/-- Transport the two original comparison values through a fixed pair of target names. -/
private def paired_targets {image : CoherentNamed × CoherentNamed} {first last : Named × Named}
    (compared : NamedEquivalent image.1.name first.1 × NamedEquivalent image.2.name first.2)
    (same : first = last) :
    NamedEquivalent image.1.name last.1 × NamedEquivalent image.2.name last.2 :=
  ⟨compared.1.transport (Eq.refl _) (congrArg Prod.fst same),
    compared.2.transport (Eq.refl _) (congrArg Prod.snd same)⟩

/-- The finite cycle successor commutes with a change of its equal scalar bound. -/
private theorem successor_bound {first last : Nat} (same : first = last)
    (firstPositive : 0 < first) (lastPositive : 0 < last) (index : Fin first) :
    Fin.cast same (Successor.cyclicSuccessor firstPositive index) =
      Successor.cyclicSuccessor lastPositive (Fin.cast same index) := by
  cases same
  rfl

/-- A positive native coordinate follows its preceding coordinate in the same retained block. -/
private theorem preceding_position (origin width native : Nat) (positive : 0 < native) :
    origin * width + (native - 1) + 1 = origin * width + native := by
  omega0

/-- Read only the same original fine host's two target names at one directed endpoint. -/
private def host_names {common : Nat}
    {spatial : path.SpatialRefinement (common - path.sampling.depth)}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    (words : FineWords path common spatial fine fineExteriors)
    (source : Fin cycle.edges.length) (position : Fin words.count) (finish : Bool) : Named × Named :=
  let selected := words.get source
  let mesh := fine.mesh (boundary.occurrence selected.source.position).face
  let edge := (selected.hosts.get (Fin.cast selected.hosts_count.symm position)).edge
  let vertex := if finish then edge.finish else edge.start
  (Named.exact (mesh.vertices.coordinate vertex), (mesh.vertices.value vertex).name)

/-- A saved entry's spatial coordinate uses its original parent position and common dyadic block width. -/
private theorem normalized_position (polygon : Polygon path) {extra : Nat}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (entry : RefinedEntry polygon extra saved) (spatial : path.SpatialRefinement extra) :
    (entry.spatialIndex spatial).val =
      (position polygon entry.parent.index).val * 2 ^ extra + entry.index.val :=
  (entry.spatialIndex_val spatial).trans
    (congrArg (fun width : Nat => (position polygon entry.parent.index).val * width + entry.index.val)
      entry.parent.count_pow)

/-- The same actual native child has both boundary assignment images at its original fine endpoints.

Zero and final native coordinates read the retained old source and
successor images. Interior coordinates read the same saved new point;
the left interior endpoint uses the preceding host's literal vertex join.
All original image and host values remain inputs.
-/
private def native_endpoint_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (positive : 0 < count) (interior : Nat)
    (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded) (index : Fin count) (native : Fin (interior + 1))
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (parent_eq : entry.parent.index = Fin.cast count_eq index)
    (native_eq : entry.index.val = native.val)
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    (leftImage rightImage : CoherentNamed × CoherentNamed)
    (left_eq : leftImage = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old
        (if zero : native.val = 0 then
          IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)
        else IndexedQuadrilaterals.outerMiddle index ⟨native.val - 1, by have _bound := native.isLt; omega0⟩))
    (right_eq : rightImage = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old
        (if final : native.val = interior then
          IndexedQuadrilaterals.retainVertex interior
            (IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor positive index))
        else IndexedQuadrilaterals.outerMiddle index ⟨native.val, by have _bound := native.isLt; omega0⟩)) :
    let source := row polygon entry.parent.index
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    (NamedEquivalent leftImage.1.name (host_names words source globalPosition false).1 ×
      NamedEquivalent leftImage.2.name (host_names words source globalPosition false).2) ×
    (NamedEquivalent rightImage.1.name (host_names words source globalPosition true).1 ×
      NamedEquivalent rightImage.2.name (host_names words source globalPosition true).2) := by
  intro source globalPosition
  let assignment := vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
    spatial points bank old
  have parentIndex : Fin.cast count_eq.symm entry.parent.index = index :=
    Fin.ext (congrArg (fun originalIndex : Fin polygon.joinedReadings.length => originalIndex.val) parent_eq)
  constructor
  · by_cases zero : native.val = 0
    · have label :
          (if zero : native.val = 0 then
            IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)
          else IndexedQuadrilaterals.outerMiddle index
            ⟨native.val - 1, by have bound := native.isLt; omega0⟩) =
          IndexedQuadrilaterals.retainVertex interior
            (IndexedQuadrilaterals.outerIndex (Fin.cast count_eq.symm entry.parent.index)) := by
        rewrite [dite_eq_left zero]
        exact congrArg (fun originalIndex => IndexedQuadrilaterals.retainVertex interior
          (IndexedQuadrilaterals.outerIndex originalIndex)) parentIndex.symm
      exact vertexImages_outer_source_fine polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points bank bank_eq old words retains entry actual actual_eq (native_eq.trans zero)
        leftImage (left_eq.trans (congrArg assignment label))
    · have nativePositive : 0 < native.val := Nat.pos_of_ne_zero zero
      let previous : Fin interior := ⟨native.val - 1, by have bound := native.isLt; omega0⟩
      let middle := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
        (Code.encode index previous)
      have readings := pointAtCode_indices polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points index previous
      have sameParent : middle.1.parent.index = entry.parent.index :=
        (show middle.1.parent.index = Fin.cast count_eq index from Fin.ext readings.1).trans parent_eq.symm
      have sameSource : row polygon middle.1.parent.index = source := congrArg (row polygon) sameParent
      let middlePosition := Fin.cast (FineWords.spatial_count words).symm (middle.1.spatialIndex spatial)
      have consecutive : middlePosition.val + 1 = globalPosition.val := by
        change (middle.1.spatialIndex spatial).val + 1 = (entry.spatialIndex spatial).val
        rewrite [normalized_position polygon middle.1 spatial, normalized_position polygon entry spatial]
        have oldPosition := congrArg (fun originalIndex : Fin polygon.joinedReadings.length =>
          (position polygon originalIndex).val) sameParent
        rewrite [oldPosition, readings.2, native_eq]
        exact preceding_position _ _ native.val nativePositive
      have label :
          (if zero : native.val = 0 then
            IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)
          else IndexedQuadrilaterals.outerMiddle index
            ⟨native.val - 1, by have bound := native.isLt; omega0⟩) =
          IndexedQuadrilaterals.outerMiddle index previous := by
        rewrite [dite_eq_right zero]
        rfl
      let compared := vertexImages_outerMiddle_fine polygon count count_eq interior interior_eq
        indexed indexed_eq spatial points bank old words retains index previous leftImage
        (left_eq.trans (congrArg assignment label))
      have reindexed :
          host_names words (row polygon middle.1.parent.index) middlePosition true =
            host_names words source middlePosition true :=
        congrArg (fun originalSource => host_names words originalSource middlePosition true) sameSource
      let selected := words.get source
      let mesh := fine.mesh (boundary.occurrence selected.source.position).face
      have adjacent : host_names words source middlePosition true =
          host_names words source globalPosition false :=
        congrArg (fun vertex : Fin mesh.vertices.count =>
          (Named.exact (mesh.vertices.coordinate vertex), (mesh.vertices.value vertex).name))
          (selected.hosts_adjacent retains middlePosition globalPosition consecutive)
      exact paired_targets compared (reindexed.trans adjacent)
  · by_cases final : native.val = interior
    · have next : Fin.cast count_eq.symm
          (Successor.cyclicSuccessor polygon.joinedReadings_pos entry.parent.index) =
          Successor.cyclicSuccessor positive index :=
        (successor_bound count_eq.symm polygon.joinedReadings_pos positive entry.parent.index).trans
          (congrArg (Successor.cyclicSuccessor positive) parentIndex)
      have label :
          (if final : native.val = interior then
            IndexedQuadrilaterals.retainVertex interior
              (IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor positive index))
          else IndexedQuadrilaterals.outerMiddle index
            ⟨native.val, by have bound := native.isLt; omega0⟩) =
          IndexedQuadrilaterals.retainVertex interior
            (IndexedQuadrilaterals.outerIndex (Fin.cast count_eq.symm
              (Successor.cyclicSuccessor polygon.joinedReadings_pos entry.parent.index))) := by
        rewrite [dite_eq_left final]
        exact congrArg (fun originalIndex => IndexedQuadrilaterals.retainVertex interior
          (IndexedQuadrilaterals.outerIndex originalIndex)) next.symm
      have last : entry.index.val + 1 = entry.parent.count :=
        (congrArg (fun coordinate : Nat => coordinate + 1) (native_eq.trans final)).trans
          (interior_eq.trans entry.parent.count_pow.symm)
      exact vertexImages_outer_target_fine polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points bank bank_eq old words retains entry actual actual_eq embedded last
        rightImage (right_eq.trans (congrArg assignment label))
    · let child : Fin interior := ⟨native.val, by have bound := native.isLt; omega0⟩
      let middle := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
        (Code.encode index child)
      have readings := pointAtCode_indices polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points index child
      have sameParent : middle.1.parent.index = entry.parent.index :=
        (show middle.1.parent.index = Fin.cast count_eq index from Fin.ext readings.1).trans parent_eq.symm
      have sameSource : row polygon middle.1.parent.index = source := congrArg (row polygon) sameParent
      let middlePosition := Fin.cast (FineWords.spatial_count words).symm (middle.1.spatialIndex spatial)
      have samePosition : middlePosition = globalPosition := by
        apply Fin.ext
        change (middle.1.spatialIndex spatial).val = (entry.spatialIndex spatial).val
        rewrite [normalized_position polygon middle.1 spatial, normalized_position polygon entry spatial]
        have oldPosition := congrArg (fun originalIndex : Fin polygon.joinedReadings.length =>
          (position polygon originalIndex).val) sameParent
        rewrite [oldPosition, readings.2, native_eq]
        rfl
      have label :
          (if final : native.val = interior then
            IndexedQuadrilaterals.retainVertex interior
              (IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor positive index))
          else IndexedQuadrilaterals.outerMiddle index
            ⟨native.val, by have bound := native.isLt; omega0⟩) =
          IndexedQuadrilaterals.outerMiddle index child := by
        rewrite [dite_eq_right final]
        rfl
      let compared := vertexImages_outerMiddle_fine polygon count count_eq interior interior_eq
        indexed indexed_eq spatial points bank old words retains index child rightImage
        (right_eq.trans (congrArg assignment label))
      have reindexed :
          host_names words (row polygon middle.1.parent.index) middlePosition true =
            host_names words source middlePosition true :=
        congrArg (fun originalSource => host_names words originalSource middlePosition true) sameSource
      have positioned : host_names words source middlePosition true =
          host_names words source globalPosition true :=
        congrArg (fun originalPosition => host_names words source originalPosition true) samePosition
      exact paired_targets compared (reindexed.trans positioned)

/-- Every saved cap fan side has both original paired images at the opposite fine-host endpoints.

The supplied entry is the same retained fan lookup at native child
interior minus fan. The cap side follows right to left; its source images
therefore compare with the original fine finish, and its finish images
compare with the original fine start. The old EndpointBank and VertexPoints,
introduced point bank, actual child and host bank are consumed unchanged.
-/
public def vertexImages_fan_fine (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (positive : 0 < count) (interior : Nat)
    (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded)
    (annular : IndexedQuadrilaterals.CyclicOuterRefinement positive interior)
    (index : Fin count) (fan : Fin (interior + 1))
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (entry_eq : entry = entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index ⟨interior - fan.val, by have bound := fan.isLt; omega0⟩))
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    (sourceImage finishImage : CoherentNamed × CoherentNamed)
    (source_eq : sourceImage = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old ((annular.mesh.faces
        (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0).start)
    (finish_eq : finishImage = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old ((annular.mesh.faces
        (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0).finish) :
    let sourceIndex := row polygon entry.parent.index
    let selected := words.get sourceIndex
    let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
    let mesh := fine.mesh (boundary.occurrence selected.source.position).face
    let edge := (selected.hosts.get hostPosition).edge
    (NamedEquivalent sourceImage.1.name (Named.exact (mesh.vertices.coordinate edge.finish)) ×
      NamedEquivalent sourceImage.2.name (mesh.vertices.value edge.finish).name) ×
    (NamedEquivalent finishImage.1.name (Named.exact (mesh.vertices.coordinate edge.start)) ×
      NamedEquivalent finishImage.2.name (mesh.vertices.value edge.start).name) := by
  intro sourceIndex selected globalPosition hostPosition mesh edge
  let native : Fin (interior + 1) := ⟨interior - fan.val, by have bound := fan.isLt; omega0⟩
  let assignment := vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
    spatial points bank old
  have readings := entryAtCode_fan_indices (curve := curve) polygon count count_eq interior interior_eq
    indexed indexed_eq index fan
  have parent_eq : entry.parent.index = Fin.cast count_eq index :=
    Fin.ext ((congrArg (fun originalEntry : RefinedEntry polygon (common - path.sampling.depth) saved =>
      originalEntry.parent.index.val) entry_eq).trans readings.1)
  have native_eq : entry.index.val = native.val :=
    (congrArg (fun originalEntry : RefinedEntry polygon (common - path.sampling.depth) saved =>
      originalEntry.index.val) entry_eq).trans readings.2.1
  let face := annular.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)
  have outer_read := IndexedQuadrilaterals.CyclicOuterRefinement.mesh_outer_edge annular index fan
  have right_label : (face.edge 0).start =
      (if final : native.val = interior then
        IndexedQuadrilaterals.retainVertex interior
          (IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor positive index))
      else IndexedQuadrilaterals.outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩) :=
    congrArg Stokes.OrientedEdge.start outer_read
  have left_label : (face.edge 0).finish =
      (if zero : native.val = 0 then
        IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)
      else IndexedQuadrilaterals.outerMiddle index
        ⟨native.val - 1, by have bound := native.isLt; omega0⟩) := congrArg Stokes.OrientedEdge.finish outer_read
  let compared := native_endpoint_images polygon count count_eq positive interior interior_eq indexed indexed_eq
    spatial points bank bank_eq old words retains embedded index native entry parent_eq native_eq actual actual_eq
    finishImage sourceImage (finish_eq.trans (congrArg assignment left_label))
      (source_eq.trans (congrArg assignment right_label))
  exact ⟨compared.2, compared.1⟩

/-- Both saved fan-side images compare with their same finer common-bank vertex programs.

The original fan comparison is consumed once. Its source retains the fine
host finish and its finish retains the fine host start; scalar cellMap
readbacks preserve that opposite orientation and the actual stored images.
-/
public def vertexImages_fan_common (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {directions : polygon.CornerDirections} {collar : Collar polygon directions}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (positive : 0 < count) (interior : Nat)
    (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (bank : EndpointBank polygon) (bank_eq : bank = EndpointBank.ofPolygon polygon count count_eq)
    (old : Collar.VertexPoints polygon collar bank)
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded)
    (annular : IndexedQuadrilaterals.CyclicOuterRefinement positive interior)
    (index : Fin count) (fan : Fin (interior + 1))
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved)
    (entry_eq : entry = entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index ⟨interior - fan.val, by have bound := fan.isLt; omega0⟩))
    (actual : {points : ParameterChord overlaps path.sampling.stage // points.interval = entry.interval})
    (actual_eq : actual = entry.points spatial)
    (sourceImage finishImage : CoherentNamed × CoherentNamed)
    (source_eq : sourceImage = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old ((annular.mesh.faces
        (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0).start)
    (finish_eq : finishImage = vertexImages polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points bank old ((annular.mesh.faces
        (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0).finish) :
    let sourceTarget := entry.commonEndpoint spatial words fineIdentified true
    let finishTarget := entry.commonEndpoint spatial words fineIdentified false
    (NamedEquivalent sourceImage.1.name (Named.exact (fineVertices.coordinate sourceTarget)) ×
      NamedEquivalent sourceImage.2.name (fineVertices.value sourceTarget).name) ×
    (NamedEquivalent finishImage.1.name (Named.exact (fineVertices.coordinate finishTarget)) ×
      NamedEquivalent finishImage.2.name (fineVertices.value finishTarget).name) := by
  intro sourceTarget finishTarget
  let sourceIndex := row polygon entry.parent.index
  let selected := words.get sourceIndex
  let globalPosition := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
  let hostPosition := Fin.cast selected.hosts_count.symm globalPosition
  let face := (boundary.occurrence selected.source.position).face
  let edge := (selected.hosts.get hostPosition).edge
  have sourceRead : sourceTarget = fineIdentified.cellMap face edge.finish :=
    RefinedEntry.commonEndpoint_eq spatial words fineIdentified entry true
  have finishRead : finishTarget = fineIdentified.cellMap face edge.start :=
    RefinedEntry.commonEndpoint_eq spatial words fineIdentified entry false
  let compared := vertexImages_fan_fine polygon count count_eq positive interior interior_eq indexed indexed_eq
    spatial points bank bank_eq old words retains embedded annular index fan entry entry_eq actual actual_eq
      sourceImage finishImage source_eq finish_eq
  have sourceCoordinate := (fineIdentified.cellMap_coordinate face edge.finish).trans
    (congrArg fineVertices.coordinate sourceRead).symm
  let sourceValue := (fineIdentified.cellMap_value face edge.finish).transport (Eq.refl _)
    (congrArg (fun vertex => (fineVertices.value vertex).name) sourceRead).symm
  have finishCoordinate := (fineIdentified.cellMap_coordinate face edge.start).trans
    (congrArg fineVertices.coordinate finishRead).symm
  let finishValue := (fineIdentified.cellMap_value face edge.start).transport (Eq.refl _)
    (congrArg (fun vertex => (fineVertices.value vertex).name) finishRead).symm
  exact ⟨paired_common_targets compared.1 sourceCoordinate sourceValue,
    paired_common_targets compared.2 finishCoordinate finishValue⟩

/-- The direct saved-point code has its original common label and both common-bank image comparisons.

The actual pointAtCode entry is read once. Its same cached image supplies
both channels, while the original commonLabels_code law identifies that
new cap label without decoding it or changing the appended label range.
-/
public def pointAtCode_common_images (polygon : Polygon path) {common : Nat}
    {fine : CellMeshes.Refinement cells (cells.depth + common)}
    {fineExteriors : CellMeshes.Refinement.Exteriors fine}
    {fineSewing : fineExteriors.Sewing}
    {fineVertices : CellMeshes.Refinement.VertexBank fine}
    {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
      entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}
    (count : Nat) (count_eq : count = polygon.joinedReadings.length)
    (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
    (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
    (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
    (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (points : NewOuterPoints polygon indexed spatial)
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (code : Fin (interior * count)) :
    let selected := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points code
    let target := selected.1.commonEndpoint spatial words fineIdentified true
    {_compared :
      NamedEquivalent selected.2.image.1.name (Named.exact (fineVertices.coordinate target)) ×
        NamedEquivalent selected.2.image.2.name (fineVertices.value target).name //
      commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (Fin.natAdd (2 * count) code) = Fin.castAdd count target} := by
  intro selected target
  exact ⟨RefinedEntry.OuterPoint.fine_common_images polygon spatial words fineIdentified retains selected.2,
    commonLabels_code polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      words fineIdentified code⟩

end OuterSubdivision.NewOuterPoints

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
