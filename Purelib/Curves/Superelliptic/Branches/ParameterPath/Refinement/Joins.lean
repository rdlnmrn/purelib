module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coordinates
import Purelib.Curves.Superelliptic.Branches.Holes.Continuation
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.Fin.Cyclic.Successor

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! The original retained source orbit also closes in the supplied finer
common vertex map. Every word endpoint keeps its original incoming sheet,
signed move and base-cell corner classification. The theorem reads the
actual saved fine host banks without another identification or word lift. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Data.Fin.Cyclic
open PuncturedFaces.CellMeshes.Refinement.Exteriors (HoleBoundary)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree}

section RetainedEndpoints

variable {bank : BranchGrid neighborhoods higher} {faces : PuncturedFaces bank}
  {degree : Nat.Positive.RootDegree} {frames : Power.Grid.FrameBank bank.grid degree}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {newDepth : Nat} {fine : CellMeshes.Refinement cells newDepth}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

/-- An old source's original first coordinate occurs in the same retained finer row. -/
private theorem fine_first_member (retains : Retains refined fine) (position : Fin boundary.keys.length) :
    (boundary.occurrence position).key.1 ∈
      (fine.mesh (boundary.occurrence position).face).vertices.coordinates := by
  obtain ⟨member, _⟩ := retains (boundary.occurrence position).face (boundary.occurrence position).key.1
    ((boundary.occurrence position).entry.1.signedFirstMember (boundary.occurrence position).entry.2)
  exact member

/-- An old source's original final coordinate occurs in the same retained finer row. -/
private theorem fine_last_member (retains : Retains refined fine) (position : Fin boundary.keys.length) :
    (boundary.occurrence position).key.2 ∈
      (fine.mesh (boundary.occurrence position).face).vertices.coordinates := by
  obtain ⟨member, _⟩ := retains (boundary.occurrence position).face (boundary.occurrence position).key.2
    ((boundary.occurrence position).entry.1.signedLastMember (boundary.occurrence position).entry.2)
  exact member

/-- Read a retained old source coordinate and sheet in the supplied finer common map. -/
private def fine_start_at (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) (position : Fin boundary.keys.length) (sheet : Fin degree.value) :
    Fin fineVertices.count :=
  fineIdentified.pointMap (boundary.occurrence position).face (boundary.occurrence position).key.1
    (fine_first_member retains position) sheet

/-- Read the old signed move's actual final sheet in the supplied finer common map. -/
private def fine_finish_at (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) (position : Fin boundary.keys.length) (sheet : Fin degree.value) :
    Fin fineVertices.count :=
  fineIdentified.pointMap (boundary.occurrence position).face (boundary.occurrence position).key.2
    (fine_last_member retains position)
    ((Region.Budget.Mesh.EdgeBank.signedMatching (boundary.occurrence position).entry.1
      (boundary.occurrence position).entry.2).forward sheet)

/-- Read a saved source's same original incoming sheet in the supplied finer common map. -/
private def fine_start (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) (source : boundary.LiftedOccurrence identified) : Fin fineVertices.count :=
  fine_start_at fineIdentified retains source.position source.sheet

/-- Read a saved source's same original outgoing sheet in the supplied finer common map. -/
private def fine_finish (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) (source : boundary.LiftedOccurrence identified) : Fin fineVertices.count :=
  fine_finish_at fineIdentified retains source.position source.sheet

/-- The original source transport also joins endpoints in the supplied finer common map.

Same-side sources use the literal common face and coordinate. A side turn
uses the same base-cell corner classifications, which do not depend on
refinement depth. No finer source transport is reconstructed.
-/
private theorem fine_transport_endpoints (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) (first last : Fin boundary.keys.length)
    (continuous : (boundary.occurrence first).key.2 = (boundary.occurrence last).key.1)
    (sheet : Fin degree.value) :
    fine_finish_at fineIdentified retains first sheet =
      fine_start_at fineIdentified retains last ((boundary.transport first last continuous).forward sheet) := by
  let left := boundary.occurrence first
  let right := boundary.occurrence last
  let action := Region.Budget.Mesh.EdgeBank.signedMatching left.entry.1 left.entry.2
  by_cases sameSide : boundary.side first = boundary.side last
  · have sameFace : left.face = right.face := (boundary.face_eq first).trans
      ((congrArg (fun direction => ((neighbors.get hole).get direction).val) sameSide).trans
        (boundary.face_eq last).symm)
    have middle := fineIdentified.pointMap_congr sameFace continuous
      (fine_last_member retains first) (fine_first_member retains last) (action.forward sheet)
    have selected := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
      (boundary.transport_same first last continuous sameSide)
    exact middle.trans (congrArg (fine_start_at fineIdentified retains last) selected).symm
  · let firstCorner : fine.Corner := boundary.turnCorner first (boundary.side last)
    let lastCorner : fine.Corner := boundary.turnCorner last (boundary.side first)
    have firstLines := (boundary.side first).edges_on_line cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.side_member first)
    have lastLines := (boundary.side last).edges_on_line cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box_proper (boundary.side_member last)
    have firstPoint : firstCorner.point = left.key.2 := boundary.turnCorner_point first (boundary.side last)
      sameSide firstLines.1 (continuous.symm ▸ lastLines.2)
    have lastPoint : lastCorner.point = right.key.1 := boundary.turnCorner_point last (boundary.side first)
      (Ne.symm sameSide) lastLines.2 (continuous ▸ firstLines.1)
    have samePoint : firstCorner.point = lastCorner.point := firstPoint.trans (continuous.trans lastPoint.symm)
    let relabel := firstCorner.transport lastCorner samePoint
    have firstAligned := fineIdentified.pointMap_congr rfl firstPoint.symm
      (fine_last_member retains first) firstCorner.member (action.forward sheet)
    have middle := fineIdentified.corner_transport firstCorner lastCorner samePoint (action.forward sheet)
    have lastAligned := fineIdentified.pointMap_congr rfl lastPoint lastCorner.member
      (fine_first_member retains last) (relabel.forward (action.forward sheet))
    have selected : (boundary.transport first last continuous).forward sheet =
        relabel.forward (action.forward sheet) :=
      (boundary.transport_turn first last continuous sameSide sheet).trans
        (firstCorner.transport_forward lastCorner samePoint (action.forward sheet)).symm
    exact firstAligned.trans (middle.trans (lastAligned.trans
      (congrArg (fine_start_at fineIdentified retains last) selected).symm))

/-- The same original continuation word follows its retained sheet actions in the finer common map. -/
private theorem fine_sourceWord_endpoints (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) (continuations : boundary.Continuations identified)
    {positions : List (Fin boundary.keys.length)} {first last : Fin boundary.keys.length}
    (path : PathEndpoints (fun position => position) boundary.next positions first last)
    (sheet : Fin degree.value) :
    PathEndpoints (fine_start fineIdentified retains) (fine_finish fineIdentified retains)
      (continuations.sourceWord positions sheet) (fine_start_at fineIdentified retains first sheet)
      (fine_start_at fineIdentified retains last
        ((Fin.Bijection.along (fun index => (continuations.get index).matching) positions).forward sheet)) := by
  induction path generalizing sheet with
  | nil index => exact .nil _
  | @cons index remaining last tail previous =>
      have selected := congrArg (fun matching : Fin.Bijection degree.value degree.value => matching.forward sheet)
        ((continuations.get index).matching_eq (boundary.key_adjacent index))
      have joined := (fine_transport_endpoints fineIdentified retains index (boundary.next index)
        (boundary.key_adjacent index) sheet).trans
          (congrArg (fine_start_at fineIdentified retains (boundary.next index)) selected.symm)
      exact .cons ((previous ((continuations.get index).matching.forward sheet)).castStart joined.symm)

/-- A saved complete source path keeps its original return sheet in the finer common map. -/
private theorem fine_sources_endpoints (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) {continuations : boundary.Continuations identified}
    (lifted : continuations.Lift) (sheet : Fin degree.value) :
    PathEndpoints (fine_start fineIdentified retains) (fine_finish fineIdentified retains) (lifted.sources sheet)
      (fine_start_at fineIdentified retains ⟨0, boundary.positive⟩ sheet)
      (fine_start_at fineIdentified retains ⟨0, boundary.positive⟩ (lifted.matching.forward sheet)) := by
  rewrite [lifted.sources_eq sheet, lifted.matching_eq]
  exact fine_sourceWord_endpoints fineIdentified retains continuations
    (lifted.positions_eq.symm ▸ PathEndpoints.cyclic_indices boundary.positive) sheet

/-- The same saved return-orbit concatenation closes in the finer common map, including its final return. -/
private theorem fine_cycle_sources_closed (fineIdentified : fineSewing.Vertices fineVertices)
    (retains : Retains refined fine) {continuations : boundary.Continuations identified}
    {lifted : continuations.Lift} {base : Fin degree.value} (cycle : lifted.Cycle base) :
    PathEndpoints (fine_start fineIdentified retains) (fine_finish fineIdentified retains) cycle.sources
      (fine_start_at fineIdentified retains ⟨0, boundary.positive⟩ base)
      (fine_start_at fineIdentified retains ⟨0, boundary.positive⟩ base) := by
  have paths : ∀ {labels : List (Fin degree.value)} {first last : Fin degree.value},
      PathEndpoints (fun label => label) lifted.matching.forward labels first last →
      PathEndpoints (fine_start fineIdentified retains) (fine_finish fineIdentified retains)
        (labels.flatMap lifted.sources) (fine_start_at fineIdentified retains ⟨0, boundary.positive⟩ first)
        (fine_start_at fineIdentified retains ⟨0, boundary.positive⟩ last) := by
    intro labels first last path
    induction path with
    | nil index => exact .nil _
    | @cons index remaining last tail previous =>
        exact (fine_sources_endpoints fineIdentified retains lifted index).append previous
  exact cycle.sources_eq.symm ▸ paths (PathEndpoints.ofOrbit lifted.matching base cycle.orbit)

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary

end RetainedEndpoints

section SourceWords

open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {original : BranchGrid neighborhoods higher} {domains : ChartDomains original}
  {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : CellMeshes.Refinement cells}
  {exteriors : CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Data.Rat.Fraction.Rational}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace ParameterPath.SpatialRefinement

variable {path : ParameterPath overlaps requested} {common : Nat}
  {retained : ParameterPath.SpatialRefinement path (common - path.sampling.depth)}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace SourceWord

/-- The first saved host maps to its same source's original incoming endpoint in the finer common bank. -/
private theorem first_mapped {intervals : List Subdivision.ParameterEdge} {count : Nat}
    {index : Fin cycle.edges.length} (prepared : SourceWord common fine fineExteriors intervals count index)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (position : Fin count) (first : position.val = 0) :
    let hostPosition := Fin.cast prepared.hosts_count.symm position
    fineIdentified.cellMap (boundary.occurrence prepared.source.position).face
      (prepared.hosts.get hostPosition).edge.start =
        HoleBoundary.fine_start fineIdentified retains prepared.source := by
  intro hostPosition
  let word := prepared.subdivision
  have bounded : position.val < word.edges.length :=
    position.isLt.trans_eq (prepared.count_eq.trans word.intervals_length.symm)
  obtain ⟨firstMember, lastMember, path, _firstSame, _lastSame⟩ := word.endpoints retains
  have endpoint := path.get_first ⟨position.val, bounded⟩ first
  have hostRead := prepared.hosts.get_edge hostPosition
  have indexRead := (fine.mesh (boundary.occurrence prepared.source.position).face).vertices.index_same
    firstMember (HoleBoundary.fine_first_member retains prepared.source.position) rfl prepared.source.sheet
  exact congrArg (fineIdentified.cellMap (boundary.occurrence prepared.source.position).face)
    ((congrArg OrientedEdge.start hostRead).trans (endpoint.trans indexRead))

/-- The last saved host maps to its same source's original signed final endpoint in the finer common bank. -/
private theorem last_mapped {intervals : List Subdivision.ParameterEdge} {count : Nat}
    {index : Fin cycle.edges.length} (prepared : SourceWord common fine fineExteriors intervals count index)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (position : Fin count)
    (last : position.val + 1 = count) :
    let hostPosition := Fin.cast prepared.hosts_count.symm position
    fineIdentified.cellMap (boundary.occurrence prepared.source.position).face
      (prepared.hosts.get hostPosition).edge.finish =
        HoleBoundary.fine_finish fineIdentified retains prepared.source := by
  intro hostPosition
  let word := prepared.subdivision
  have bounded : position.val < word.edges.length :=
    position.isLt.trans_eq (prepared.count_eq.trans word.intervals_length.symm)
  have lastWord : position.val + 1 = word.edges.length :=
    last.trans (prepared.count_eq.trans word.intervals_length.symm)
  obtain ⟨firstMember, lastMember, path, _firstSame, _lastSame⟩ := word.endpoints retains
  have endpoint := path.get_last ⟨position.val, bounded⟩ lastWord
  have hostRead := prepared.hosts.get_edge hostPosition
  have indexRead := (fine.mesh (boundary.occurrence prepared.source.position).face).vertices.index_same
    lastMember (HoleBoundary.fine_last_member retains prepared.source.position) rfl
    ((Region.Budget.Mesh.EdgeBank.signedMatching
      (boundary.occurrence prepared.source.position).entry.1
      (boundary.occurrence prepared.source.position).entry.2).forward prepared.source.sheet)
  exact congrArg (fineIdentified.cellMap (boundary.occurrence prepared.source.position).face)
    ((congrArg OrientedEdge.finish hostRead).trans (endpoint.trans indexRead))

end SourceWord

namespace FineWords

/-- The same saved full-path host extent is strictly positive. -/
public theorem count_pos (prepared : FineWords path common retained fine fineExteriors) : 0 < prepared.count := by
  have extent : prepared.count = 2 ^ common := prepared.count_eq.trans
    ((congrArg List.length prepared.intervals_dyadic).trans
      (Subdivision.dyadicEdges_length common path.first.endpoint path.last.endpoint))
  exact (Nat.two_pow_pos common).trans_eq extent.symm

/-- Consecutive saved source blocks share a literal vertex in the supplied finer common bank.

The cyclic successor includes the last original source's return to the
first. Both endpoint hosts are read from the same supplied FineWords bank;
the original incoming sheets and return orbit determine their shared label.
-/
public theorem hosts_cyclic (prepared : FineWords path common retained fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (fineIdentified : fineSewing.Vertices fineVertices) (positive : 0 < cycle.edges.length)
    (index : Fin cycle.edges.length) (first last : Fin prepared.count)
    (first_eq : first.val = 0) (last_eq : last.val + 1 = prepared.count) :
    let next := Successor.cyclicSuccessor positive index
    let left := prepared.get index
    let right := prepared.get next
    let leftPosition := Fin.cast left.hosts_count.symm last
    let rightPosition := Fin.cast right.hosts_count.symm first
    fineIdentified.cellMap (boundary.occurrence left.source.position).face
      (left.hosts.get leftPosition).edge.finish =
        fineIdentified.cellMap (boundary.occurrence right.source.position).face
          (right.hosts.get rightPosition).edge.start := by
  intro next left right leftPosition rightPosition
  have path := HoleBoundary.fine_cycle_sources_closed fineIdentified retains cycle
  have sourcePositive : 0 < cycle.sources.length := positive.trans_eq cycle.sources_length.symm
  let sourceIndex := Fin.cast cycle.sources_length.symm index
  have joined := path.cyclic_get sourcePositive sourceIndex
  have nextValue : (Successor.cyclicSuccessor sourcePositive sourceIndex).val = next.val := by
    change (Successor.cyclicSuccessor sourcePositive sourceIndex).val =
      (Successor.cyclicSuccessor positive index).val
    unfold Successor.cyclicSuccessor
    by_cases below : index.val + 1 < cycle.edges.length
    · have sourceBelow : sourceIndex.val + 1 < cycle.sources.length :=
        below.trans_eq cycle.sources_length.symm
      rewrite [dite_eq_left sourceBelow, dite_eq_left below]
      rfl
    · have sourceNotBelow : ¬ sourceIndex.val + 1 < cycle.sources.length :=
        fun sourceBelow => below (sourceBelow.trans_eq cycle.sources_length)
      rewrite [dite_eq_right sourceNotBelow, dite_eq_right below]
      rfl
  have leftSource : cycle.sources[sourceIndex.val]'sourceIndex.isLt = cycle.source index := rfl
  have rightSource : cycle.sources[(Successor.cyclicSuccessor sourcePositive sourceIndex).val]'
        (Successor.cyclicSuccessor sourcePositive sourceIndex).isLt = cycle.source next :=
    getElem_congr (Eq.refl cycle.sources) nextValue (Successor.cyclicSuccessor sourcePositive sourceIndex).isLt
  have sourceJoin : HoleBoundary.fine_finish fineIdentified retains (cycle.source index) =
      HoleBoundary.fine_start fineIdentified retains (cycle.source next) :=
    (congrArg (HoleBoundary.fine_finish fineIdentified retains) leftSource).symm.trans
      (joined.trans (congrArg (HoleBoundary.fine_start fineIdentified retains) rightSource))
  exact (SourceWord.last_mapped left retains fineIdentified last last_eq).trans
    ((congrArg (HoleBoundary.fine_finish fineIdentified retains) left.source_eq).trans
      (sourceJoin.trans ((congrArg (HoleBoundary.fine_start fineIdentified retains) right.source_eq).symm.trans
        (SourceWord.first_mapped right retains fineIdentified first first_eq).symm)))

end FineWords

end ParameterPath.SpatialRefinement

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end SourceWords

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
