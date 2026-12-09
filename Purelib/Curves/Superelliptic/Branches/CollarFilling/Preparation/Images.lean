module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Sewing
import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Polygon.Stokes
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Fin.Product.Code
import Purelib.Tactic.QuotientFreeOmega

/-! The final saved cap labels read the original inner images and the same
finer host endpoints. Every proof uses the supplied actual path, polygon,
collar, label row and refinement caches; no analytic preparation or mesh
operation is repeated. -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Data.Fin.Cyclic
open Purelib.Data.Fin.Product
open Framed (ChartDomains)
open LiftedMeshes.VertexPreparation.Collars (LabelRow)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : PuncturedFaces.CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : PuncturedFaces.CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

open ParameterPath.Polygon.BoundaryCurve

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

section

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

/-- Read the same stored final label vector without mapping or indexing another mesh. -/
@[expose] def labels
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq) :
    Data.Vector (Fin (fineVertices.count + blockTotal)) (refinedVertexCount collar.count cap.interior) :=
  let outer := cap.subdivisionTail
  let filled := outer.fillingTail
  let closed := filled.closureTail
  closed.labelledResult.2.1.2.val

end

variable {cycle : lifted.Cycle base} {start : Nat} {overlaps : BranchOverlaps cycle start}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

/-- Each retained inner label reads its same original saved inner image. -/
@[expose] def InnerImages
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (image : Fin (fineVertices.count + blockTotal) → CoherentNamed × CoherentNamed) : Prop :=
  ∀ index : Fin collar.count,
    image (cap.labels (retainVertex cap.interior (innerIndex index))) =
      cap.vertexPoints.innerImage (Fin.cast collar.count_eq index)

/-- The saved final labels inherit the original inner reading through their exact family lift.

The supplied image function reads the canonical inner block at the same
retained images. The actual stored local labels and LabelRow identities
transport that reading to every unchanged inner vertex.
-/
theorem inner_images
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (image : Fin (fineVertices.count + blockTotal) → CoherentNamed × CoherentNamed)
    (inner : ∀ index : Fin collar.count,
      image (Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
        (Fin.Family.lift fineVertices.count blockCount blockSizes block
          (Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq)
            (Fin.natAdd fineVertices.count index)))) =
        cap.vertexPoints.innerImage (Fin.cast collar.count_eq index)) : InnerImages cap image := by
  intro index
  let outer := cap.subdivisionTail
  let filled := outer.fillingTail
  let closed := filled.closureTail
  let labelled := closed.labelledResult
  let indexed := outer.indexed
  let spatial := outer.spatial
  let points := outer.points
  let words := outer.words
  let localLabels := labelled.1
  let row := labelled.2.1
  let vertex := retainVertex cap.interior (innerIndex index)
  let lift := fun value : Fin (fineVertices.count + collar.count) =>
    Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
      (Fin.Family.lift fineVertices.count blockCount blockSizes block
        (Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq) value))
  have originalRead := congrArg (fun actual => actual vertex) localLabels.property
  have localRead := originalRead.trans
    (OuterSubdivision.NewOuterPoints.commonLabels_inner polygon collar.count collar.count_eq
      cap.interior cap.stages.interior.property indexed.val indexed.property spatial points words fineIdentified index)
  have mapped := LabelRow.apply_eq fineVertices.count blockCount blockSizes blockTotal blockTotal_eq
    block collar.count blockSize_eq (refinedVertexCount collar.count cap.interior) localLabels.val row vertex
  have reading : cap.labels vertex = lift (Fin.natAdd fineVertices.count index) :=
    mapped.trans (congrArg lift localRead)
  exact (congrArg image reading).trans (inner index)

/-- Both original native interval endpoints read the same finer host's paired programs.

Each native index keeps its original forward interval order. The initial
and final labels include the original cyclic endpoint cases and read the
same saved fine-host start and finish respectively.
-/
@[expose] def NativeImages
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (image : Fin (fineVertices.count + blockTotal) → CoherentNamed × CoherentNamed) : Prop :=
  ∀ (index : Fin collar.count) (native : Fin (cap.interior + 1)),
    let outer := cap.subdivisionTail
    let indexed := outer.indexed
    let spatial := outer.spatial
    let words := outer.words
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      indexed.val indexed.property (Code.encode index native)
    let first := if zero : native.val = 0 then retainVertex cap.interior (outerIndex index)
      else outerMiddle index ⟨native.val - 1, by have bound := native.isLt; omega0⟩
    let last := if final : native.val = cap.interior then
        retainVertex cap.interior
          (outerIndex (Successor.cyclicSuccessor
            (polygon.joinedReadings_pos.trans_eq collar.count_eq.symm) index))
      else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩
    let firstEndpoint := entry.commonEndpoint spatial words fineIdentified false
    let lastEndpoint := entry.commonEndpoint spatial words fineIdentified true
    (image (cap.labels first) =
      (CoherentNamed.Coherence.exact (fineVertices.coordinate firstEndpoint),
        fineVertices.value firstEndpoint)) ∧
    (image (cap.labels last) =
      (CoherentNamed.Coherence.exact (fineVertices.coordinate lastEndpoint),
        fineVertices.value lastEndpoint))

/-- The saved native endpoint labels inherit the same actual shared fine programs.

The original retained-vertex and polygon-embedding laws identify the
cyclic endpoints. The supplied shared reading then consumes the stored
label row's scalar identity at both actual native endpoints.
-/
theorem native_images
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (image : Fin (fineVertices.count + blockTotal) → CoherentNamed × CoherentNamed)
    (retains : PuncturedFaces.CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded)
    (shared : ∀ index : Fin fineVertices.count,
      image (Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
        (Fin.Family.lift fineVertices.count blockCount blockSizes block
          (Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq)
            (Fin.castAdd collar.count index)))) =
        (CoherentNamed.Coherence.exact (fineVertices.coordinate index), fineVertices.value index)) :
    NativeImages cap image := by
  intro index native
  let outer := cap.subdivisionTail
  let filled := outer.fillingTail
  let closed := filled.closureTail
  let labelled := closed.labelledResult
  let indexed := outer.indexed
  let spatial := outer.spatial
  let points := outer.points
  let words := outer.words
  let localLabels := labelled.1
  let row := labelled.2.1
  let positive := polygon.joinedReadings_pos.trans_eq collar.count_eq.symm
  let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property
    indexed.val indexed.property (Code.encode index native)
  let first := if zero : native.val = 0 then retainVertex cap.interior (outerIndex index)
    else outerMiddle index ⟨native.val - 1, by have bound := native.isLt; omega0⟩
  let last := if final : native.val = cap.interior then
      retainVertex cap.interior (outerIndex (Successor.cyclicSuccessor positive index))
    else outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩
  let lift := fun value : Fin (fineVertices.count + collar.count) =>
    Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
      (Fin.Family.lift fineVertices.count blockCount blockSizes block
        (Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq) value))
  have endpoints := OuterSubdivision.NewOuterPoints.commonLabels_native polygon collar.count collar.count_eq
    cap.interior cap.stages.interior.property indexed.val indexed.property spatial points words fineIdentified
    retains embedded positive localLabels.val localLabels.property index native
  have mapped (vertex : Fin (refinedVertexCount collar.count cap.interior)) :
      cap.labels vertex = lift (localLabels.val vertex) :=
    LabelRow.apply_eq fineVertices.count blockCount blockSizes blockTotal blockTotal_eq block
      collar.count blockSize_eq (refinedVertexCount collar.count cap.interior) localLabels.val row vertex
  change (image (cap.labels first) =
    (CoherentNamed.Coherence.exact
        (fineVertices.coordinate (entry.commonEndpoint spatial words fineIdentified false)),
      fineVertices.value (entry.commonEndpoint spatial words fineIdentified false))) ∧
    (image (cap.labels last) =
    (CoherentNamed.Coherence.exact
        (fineVertices.coordinate (entry.commonEndpoint spatial words fineIdentified true)),
      fineVertices.value (entry.commonEndpoint spatial words fineIdentified true)))
  constructor
  · exact (congrArg image ((mapped first).trans (congrArg lift endpoints.1))).trans
      (shared (entry.commonEndpoint spatial words fineIdentified false))
  · exact (congrArg image ((mapped last).trans (congrArg lift endpoints.2))).trans
      (shared (entry.commonEndpoint spatial words fineIdentified true))

/-- Each retained actual fan edge reads the same finer host with reversed endpoint order.

The native child is the retained interior count minus the fan position.
The actual saved row's outer side starts at that child's fine finish and
ends at its fine start.
-/
@[expose] def FanImages
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (image : Fin (fineVertices.count + blockTotal) → CoherentNamed × CoherentNamed) : Prop :=
  ∀ (index : Fin collar.count) (fan : Fin (cap.interior + 1)),
    let native : Fin (cap.interior + 1) := ⟨cap.interior - fan.val, by have bound := fan.isLt; omega0⟩
    let outer := cap.subdivisionTail
    let indexed := outer.indexed
    let spatial := outer.spatial
    let words := outer.words
    let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
      (cap.interior + 1) cap.stages.interior.property
      indexed.val indexed.property (Code.encode index native)
    let filled := outer.fillingTail
    let rows := filled.rows
    let face := rows.mesh.faces
      (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, fan.castSucc⟩)
    let firstEndpoint := entry.commonEndpoint spatial words fineIdentified false
    let lastEndpoint := entry.commonEndpoint spatial words fineIdentified true
    (image (cap.labels (face.edge 0).start) =
      (CoherentNamed.Coherence.exact (fineVertices.coordinate lastEndpoint),
        fineVertices.value lastEndpoint)) ∧
    (image (cap.labels (face.edge 0).finish) =
      (CoherentNamed.Coherence.exact (fineVertices.coordinate firstEndpoint),
        fineVertices.value firstEndpoint))

/-- Native image readings give the same actual checked fan edge's two reversed images.

The original checked fan-side equation transports both scalar readings
through the same saved face. It preserves the native child and reversed
cap-edge orientation.
-/
theorem fan_images
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (image : Fin (fineVertices.count + blockTotal) → CoherentNamed × CoherentNamed)
    (nativeRead : NativeImages cap image) : FanImages cap image := by
  intro index fan
  let native : Fin (cap.interior + 1) := ⟨cap.interior - fan.val, by have bound := fan.isLt; omega0⟩
  let outer := cap.subdivisionTail
  let filled := outer.fillingTail
  let indexed := outer.indexed
  let spatial := outer.spatial
  let words := outer.words
  let rows := filled.rows
  let entry := OuterSubdivision.entryAtCode polygon collar.count collar.count_eq
    (cap.interior + 1) cap.stages.interior.property
    indexed.val indexed.property (Code.encode index native)
  let face := rows.mesh.faces
    (Fin.Family.encode collar.count (fun _ => cap.interior + 2) ⟨index, fan.castSucc⟩)
  have side := CyclicOuterRefinement.mesh_outer_edge rows index fan
  have endpoints := nativeRead index native
  change (image (cap.labels (face.edge 0).start) =
    (CoherentNamed.Coherence.exact
        (fineVertices.coordinate (entry.commonEndpoint spatial words fineIdentified true)),
      fineVertices.value (entry.commonEndpoint spatial words fineIdentified true))) ∧
    (image (cap.labels (face.edge 0).finish) =
    (CoherentNamed.Coherence.exact
        (fineVertices.coordinate (entry.commonEndpoint spatial words fineIdentified false)),
      fineVertices.value (entry.commonEndpoint spatial words fineIdentified false)))
  constructor
  · exact (congrArg (fun vertex => image (cap.labels vertex))
      (congrArg Stokes.OrientedEdge.start side)).trans
      endpoints.2
  · exact (congrArg (fun vertex => image (cap.labels vertex))
      (congrArg Stokes.OrientedEdge.finish side)).trans
      endpoints.1

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
