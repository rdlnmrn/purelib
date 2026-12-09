module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
public import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences.Coordinates
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Topology.Polygon.Stokes
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.Map
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Saved packet-node programs compare with their same original cached
fine triangle-host endpoint. The actual spatial children and fine source
word banks remain inputs, without another parameter or inverse producer. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Framed (ChartDomains)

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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterPath

variable {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace SubdivisionBlock

/-- Every actual uniform-depth spatial block retains exactly its original binary child count. -/
public theorem length {sampleStage additionalDepth : Nat}
    {originalChord : ParameterChord overlaps sampleStage}
    (block : SubdivisionBlock overlaps sampleStage additionalDepth originalChord) :
    block.val.length = 2 ^ additionalDepth :=
  (List.Map.length_map ParameterChord.interval block.val).symm.trans
    ((congrArg List.length block.property.2).trans
      (Subdivision.dyadicEdges_length additionalDepth originalChord.1.endpoint originalChord.2.endpoint))

end SubdivisionBlock

namespace SpatialRefinement

variable {path : ParameterPath overlaps requested}
  {common : Nat} {retained : SpatialRefinement path (common - path.sampling.depth)}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}

namespace SourceWord

variable {intervals : List Subdivision.ParameterEdge} {count : Nat} {index : Fin cycle.edges.length}

/-- The original source-word host extent counts the same supplied parameter intervals. -/
public theorem count_eq (prepared : SourceWord common fine fineExteriors intervals count index) :
    count = intervals.length :=
  prepared.hosts_count.symm.trans
    (prepared.hosts.count_eq.trans prepared.subdivision.intervals_length)

/-- The host at a saved fine word position is the same selected move on its actual incoming sheet.

The original host cache is read at the corresponding bounded position.
The signed move and incoming label belong to that same fine exterior word.
-/
public theorem host_edge_at (prepared : SourceWord common fine fineExteriors intervals count index)
    (position : Fin prepared.subdivision.edges.length) :
    (prepared.hosts.get (Fin.cast prepared.hosts.count_eq.symm position)).edge =
      (prepared.subdivision.selected position).1.indexedEdge (prepared.subdivision.selected position).2
        (prepared.subdivision.incoming position) := by
  let word := prepared.subdivision
  let selected := word.selected position
  let host := prepared.hosts.get (Fin.cast prepared.hosts.count_eq.symm position)
  have hostRead : host.edge = word.edges[position.val]'position.isLt := host.edge_eq
  have lift := word.2.val.getElem position
  exact hostRead.trans (lift.trans
    (congrArg (selected.1.indexedEdge selected.2) (word.incoming_eq position).symm))

/-- Actual original endpoint samples agree with the same saved fine host's directed finish.

The saved source equality transports its original occurrence and sheet,
without replacing the retained subdivision or host payloads. All path,
frame and support evidence comes from the original subdivision comparison.
-/
public def equivalent_right_samples (prepared : SourceWord common fine fineExteriors intervals count index)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (coordinates : Occurrence.Coordinates (boundary.occurrence (cycle.source index).position))
    (position : Fin count) :
    let interval := intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
    (samples : Occurrence.Samples (boundary.occurrence (cycle.source index).position) coordinates
      (cycle.source index).sheet interval.right.parameter interval.right.inside) →
    NamedEquivalent (Occurrence.Samples.value (inside := interval.right.inside) samples).name
      ((fine.mesh (boundary.occurrence prepared.source.position).face).vertices.value
        ((prepared.hosts.get (Fin.cast prepared.hosts_count.symm position)).edge.finish)).name := by
  cases prepared with
  | mk saved remaining =>
      cases saved with
      | mk actualSource sourceEq =>
          cases remaining with
          | mk word savedHosts =>
              cases savedHosts with
              | mk hosts hostCount =>
                  cases sourceEq
                  intro interval samples
                  let wordPosition : Fin word.edges.length :=
                    Fin.cast (hostCount.symm.trans hosts.count_eq) position
                  let hostPosition : Fin hosts.count := Fin.cast hostCount.symm position
                  let compared := word.equivalent_at_endpoint
                    (source := refined) (fine := fine) retains coordinates wordPosition true samples
                  have same : (hosts.get hostPosition).edge =
                      word.edges[wordPosition.val]'wordPosition.isLt := hosts.get_edge hostPosition
                  have target := congrArg (fun edge : OrientedEdge
                      (fine.mesh (boundary.occurrence (cycle.source index).position).face).vertices.count =>
                    ((fine.mesh (boundary.occurrence (cycle.source index).position).face).vertices.value
                      edge.finish).name) same.symm
                  exact compared.transport (Eq.refl _) target

/-- Actual original endpoint samples agree with the same saved fine host's directed start.

The saved source equality transports its original occurrence and sheet,
without replacing the retained subdivision or host payloads. All path,
frame and support evidence comes from the original subdivision comparison.
-/
public def equivalent_left_samples (prepared : SourceWord common fine fineExteriors intervals count index)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (coordinates : Occurrence.Coordinates (boundary.occurrence (cycle.source index).position))
    (position : Fin count) :
    let interval := intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
    (samples : Occurrence.Samples (boundary.occurrence (cycle.source index).position) coordinates
      (cycle.source index).sheet interval.left.parameter interval.left.inside) →
    NamedEquivalent (Occurrence.Samples.value (inside := interval.left.inside) samples).name
      ((fine.mesh (boundary.occurrence prepared.source.position).face).vertices.value
        ((prepared.hosts.get (Fin.cast prepared.hosts_count.symm position)).edge.start)).name := by
  cases prepared with
  | mk saved remaining =>
      cases saved with
      | mk actualSource sourceEq =>
          cases remaining with
          | mk word savedHosts =>
              cases savedHosts with
              | mk hosts hostCount =>
                  cases sourceEq
                  intro interval samples
                  let wordPosition : Fin word.edges.length :=
                    Fin.cast (hostCount.symm.trans hosts.count_eq) position
                  let hostPosition : Fin hosts.count := Fin.cast hostCount.symm position
                  let compared := word.equivalent_at_endpoint
                    (source := refined) (fine := fine) retains coordinates wordPosition false samples
                  have same : (hosts.get hostPosition).edge =
                      word.edges[wordPosition.val]'wordPosition.isLt := hosts.get_edge hostPosition
                  have target := congrArg (fun edge : OrientedEdge
                      (fine.mesh (boundary.occurrence (cycle.source index).position).face).vertices.count =>
                    ((fine.mesh (boundary.occurrence (cycle.source index).position).face).vertices.value
                      edge.start).name) same.symm
                  exact compared.transport (Eq.refl _) target

/-- The same saved fine host finish has its original interval's exact base coordinate.

Both ordered edge maps are the supplied subdivision's readbacks. The
bounded host is read from its saved bank, without another host search,
subdivision, coordinate preparation or interval selection.
-/
public theorem right_coordinate (prepared : SourceWord common fine fineExteriors intervals count index)
    (position : Fin count) :
    let interval := intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
    let hostPosition := Fin.cast prepared.hosts_count.symm position
    (fine.mesh (boundary.occurrence prepared.source.position).face).vertices.coordinate
        ((prepared.hosts.get hostPosition).edge.finish) =
      (boundary.occurrence prepared.source.position).point interval.right.parameter := by
  intro interval hostPosition
  let occurrence := boundary.occurrence prepared.source.position
  let mesh := fine.mesh occurrence.face
  let word := prepared.subdivision
  let wordPosition : Fin word.edges.length :=
    ⟨position.val, position.isLt.trans_eq (prepared.count_eq.trans word.intervals_length.symm)⟩
  let coordinates := fun edge : OrientedEdge mesh.vertices.count =>
    (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)
  let parameters := fun edge : Subdivision.ParameterEdge =>
    (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) edge.left.parameter,
      Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) edge.right.parameter)
  have coordinateBound : position.val < (word.edges.map coordinates).length :=
    wordPosition.isLt.trans_eq (List.Map.length_map coordinates word.edges).symm
  have intervalBound : position.val < intervals.length := position.isLt.trans_eq prepared.count_eq
  have parameterBound : position.val < (intervals.map parameters).length :=
    intervalBound.trans_eq (List.Map.length_map parameters intervals).symm
  have mapped : word.edges.map coordinates = intervals.map parameters :=
    word.coordinates.trans word.parameter_word
  have endpointRead : coordinates (word.edges[wordPosition.val]'wordPosition.isLt) =
      parameters interval :=
    (List.Map.getElem_map coordinates word.edges position.val wordPosition.isLt coordinateBound).symm.trans
      ((getElem_congr mapped (Eq.refl position.val) coordinateBound).trans
        (List.Map.getElem_map parameters intervals position.val intervalBound parameterBound))
  have hostRead : (prepared.hosts.get hostPosition).edge =
      word.edges[wordPosition.val]'wordPosition.isLt := prepared.hosts.get_edge hostPosition
  exact (congrArg (fun edge : OrientedEdge mesh.vertices.count =>
      mesh.vertices.coordinate edge.finish) hostRead).trans
    ((congrArg Prod.snd endpointRead).trans (occurrence.point_eq interval.right.parameter).symm)

/-- The same saved fine host start has its original interval's exact initial base coordinate.

Both ordered edge maps are the supplied subdivision's readbacks. The
bounded host is read from its saved bank, without another host search,
subdivision, coordinate preparation or interval selection.
-/
public theorem left_coordinate (prepared : SourceWord common fine fineExteriors intervals count index)
    (position : Fin count) :
    let interval := intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
    let hostPosition := Fin.cast prepared.hosts_count.symm position
    (fine.mesh (boundary.occurrence prepared.source.position).face).vertices.coordinate
        ((prepared.hosts.get hostPosition).edge.start) =
      (boundary.occurrence prepared.source.position).point interval.left.parameter := by
  intro interval hostPosition
  let occurrence := boundary.occurrence prepared.source.position
  let mesh := fine.mesh occurrence.face
  let word := prepared.subdivision
  let wordPosition : Fin word.edges.length :=
    ⟨position.val, position.isLt.trans_eq (prepared.count_eq.trans word.intervals_length.symm)⟩
  let coordinates := fun edge : OrientedEdge mesh.vertices.count =>
    (mesh.vertices.coordinate edge.start, mesh.vertices.coordinate edge.finish)
  let parameters := fun edge : Subdivision.ParameterEdge =>
    (Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) edge.left.parameter,
      Affine.line occurrence.key.1 (occurrence.key.2 - occurrence.key.1) edge.right.parameter)
  have coordinateBound : position.val < (word.edges.map coordinates).length :=
    wordPosition.isLt.trans_eq (List.Map.length_map coordinates word.edges).symm
  have intervalBound : position.val < intervals.length := position.isLt.trans_eq prepared.count_eq
  have parameterBound : position.val < (intervals.map parameters).length :=
    intervalBound.trans_eq (List.Map.length_map parameters intervals).symm
  have mapped : word.edges.map coordinates = intervals.map parameters :=
    word.coordinates.trans word.parameter_word
  have endpointRead : coordinates (word.edges[wordPosition.val]'wordPosition.isLt) =
      parameters interval :=
    (List.Map.getElem_map coordinates word.edges position.val wordPosition.isLt coordinateBound).symm.trans
      ((getElem_congr mapped (Eq.refl position.val) coordinateBound).trans
        (List.Map.getElem_map parameters intervals position.val intervalBound parameterBound))
  have hostRead : (prepared.hosts.get hostPosition).edge =
      word.edges[wordPosition.val]'wordPosition.isLt := prepared.hosts.get_edge hostPosition
  exact (congrArg (fun edge : OrientedEdge mesh.vertices.count =>
      mesh.vertices.coordinate edge.start) hostRead).trans
    ((congrArg Prod.fst endpointRead).trans (occurrence.point_eq interval.left.parameter).symm)

/-- Consecutive retained source-word hosts share the same literal fine vertex.

The original subdivision path supplies the complete vertex/sheet join.
The original host edge readbacks identify those same two occurrences;
there is no geometric point search or equality-of-parameters substitute.
-/
public theorem hosts_adjacent (prepared : SourceWord common fine fineExteriors intervals count index)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (first last : Fin count) (consecutive : first.val + 1 = last.val) :
    let firstPosition := Fin.cast prepared.hosts_count.symm first
    let lastPosition := Fin.cast prepared.hosts_count.symm last
    (prepared.hosts.get firstPosition).edge.finish = (prepared.hosts.get lastPosition).edge.start := by
  intro firstPosition lastPosition
  let word := prepared.subdivision
  have firstBound : first.val < word.edges.length :=
    first.isLt.trans_eq (prepared.count_eq.trans word.intervals_length.symm)
  have lastBound : last.val < word.edges.length :=
    last.isLt.trans_eq (prepared.count_eq.trans word.intervals_length.symm)
  have adjacentBound : first.val + 1 < word.edges.length := consecutive.symm ▸ lastBound
  refine Exists.elim (word.endpoints retains) ?_
  intro firstMember remaining
  refine Exists.elim remaining ?_
  intro lastMember facts
  have joined := facts.1.get_adjacent first.val adjacentBound
  have firstRead : (prepared.hosts.get firstPosition).edge = word.edges[first.val]'firstBound :=
    prepared.hosts.get_edge firstPosition
  have lastRead : (prepared.hosts.get lastPosition).edge = word.edges[last.val]'lastBound :=
    prepared.hosts.get_edge lastPosition
  have following : word.edges[first.val + 1]'adjacentBound = word.edges[last.val]'lastBound :=
    getElem_congr (Eq.refl word.edges) consecutive adjacentBound
  exact (congrArg OrientedEdge.finish firstRead).trans
    (joined.trans ((congrArg OrientedEdge.start following).trans (congrArg OrientedEdge.start lastRead).symm))

end SourceWord

namespace FineWords

/-- The saved host extent is the length of the same flattened retained spatial children. -/
public theorem spatial_count (prepared : FineWords path common retained fine fineExteriors) :
    prepared.count = retained.chords.length :=
  prepared.count_eq.trans
    ((congrArg List.length prepared.intervals_eq).trans
      (List.Map.length_map ParameterChord.interval retained.chords))

/-- An actual saved spatial right-node program agrees with the same per-source fine host endpoint.

The child and source row are read from their retained banks. Equal-time
transport consumes the child's same original complete readings value;
no samples, coordinate bank, host finder or lifted word is produced.
-/
public def equivalent_right_node (prepared : FineWords path common retained fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (row : Fin cycle.edges.length) (position : Fin prepared.count) :
    let actual := retained.chords[position.val]'(position.isLt.trans_eq prepared.spatial_count)
    let selected := prepared.get row
    let hostPosition := Fin.cast selected.hosts_count.symm position
    NamedEquivalent
      (Occurrence.Samples.value (inside := actual.2.endpoint.inside) (actual.2.readings.samples row)).name
      ((fine.mesh (boundary.occurrence selected.source.position).face).vertices.value
        ((selected.hosts.get hostPosition).edge.finish)).name := by
  intro actual selected hostPosition
  let interval := prepared.intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
  have mappedBound : position.val < (retained.chords.map ParameterChord.interval).length :=
    (position.isLt.trans_eq prepared.spatial_count).trans_eq
      (List.Map.length_map ParameterChord.interval retained.chords).symm
  have sameInterval : interval = actual.interval :=
    (getElem_congr prepared.intervals_eq (Eq.refl position.val)
      (position.isLt.trans_eq prepared.count_eq)).trans
      (List.Map.getElem_map ParameterChord.interval retained.chords position.val
        (position.isLt.trans_eq prepared.spatial_count) mappedBound)
  have sameTime : actual.2.endpoint.parameter = interval.right.parameter :=
    congrArg (fun edge : Subdivision.ParameterEdge => edge.right.parameter) sameInterval.symm
  let readings := actual.2.readingsAt sameTime interval.right.inside
  let samples := readings.samples row
  let coordinates := overlaps.coordinates.get (cycle.source row).position
  let compared := selected.equivalent_right_samples retains coordinates position samples
  have sameValue :
      Occurrence.Samples.value (inside := interval.right.inside) samples =
        Occurrence.Samples.value (inside := actual.2.endpoint.inside) (actual.2.readings.samples row) :=
    actual.2.readingsAt_value sameTime interval.right.inside row
  exact compared.transport (congrArg (fun value : CoherentNamed => value.name) sameValue) (Eq.refl _)

/-- An actual saved spatial left-node program agrees with the same per-source fine host endpoint.

The child and source row are read from their retained banks. Equal-time
transport consumes the child's same original complete readings value;
no samples, coordinate bank, host finder or lifted word is produced.
-/
public def equivalent_left_node (prepared : FineWords path common retained fine fineExteriors)
    (retains : CellMeshes.Refinement.Retains refined fine)
    (row : Fin cycle.edges.length) (position : Fin prepared.count) :
    let actual := retained.chords[position.val]'(position.isLt.trans_eq prepared.spatial_count)
    let selected := prepared.get row
    let hostPosition := Fin.cast selected.hosts_count.symm position
    NamedEquivalent
      (Occurrence.Samples.value (inside := actual.1.endpoint.inside) (actual.1.readings.samples row)).name
      ((fine.mesh (boundary.occurrence selected.source.position).face).vertices.value
        ((selected.hosts.get hostPosition).edge.start)).name := by
  intro actual selected hostPosition
  let interval := prepared.intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
  have mappedBound : position.val < (retained.chords.map ParameterChord.interval).length :=
    (position.isLt.trans_eq prepared.spatial_count).trans_eq
      (List.Map.length_map ParameterChord.interval retained.chords).symm
  have sameInterval : interval = actual.interval :=
    (getElem_congr prepared.intervals_eq (Eq.refl position.val)
      (position.isLt.trans_eq prepared.count_eq)).trans
      (List.Map.getElem_map ParameterChord.interval retained.chords position.val
        (position.isLt.trans_eq prepared.spatial_count) mappedBound)
  have sameTime : actual.1.endpoint.parameter = interval.left.parameter :=
    congrArg (fun edge : Subdivision.ParameterEdge => edge.left.parameter) sameInterval.symm
  let readings := actual.1.readingsAt sameTime interval.left.inside
  let samples := readings.samples row
  let coordinates := overlaps.coordinates.get (cycle.source row).position
  let compared := selected.equivalent_left_samples retains coordinates position samples
  have sameValue :
      Occurrence.Samples.value (inside := interval.left.inside) samples =
        Occurrence.Samples.value (inside := actual.1.endpoint.inside) (actual.1.readings.samples row) :=
    actual.1.readingsAt_value sameTime interval.left.inside row
  exact compared.transport (congrArg (fun value : CoherentNamed => value.name) sameValue) (Eq.refl _)

/-- The retained spatial right node is exactly the same saved host's rational base coordinate.

The original saved interval word and flattened spatial child list are
identified by their indexed readbacks. Neither word nor child is rebuilt.
-/
public theorem right_coordinate (prepared : FineWords path common retained fine fineExteriors)
    (row : Fin cycle.edges.length) (position : Fin prepared.count) :
    let actual := retained.chords[position.val]'(position.isLt.trans_eq prepared.spatial_count)
    let selected := prepared.get row
    let hostPosition := Fin.cast selected.hosts_count.symm position
    (fine.mesh (boundary.occurrence selected.source.position).face).vertices.coordinate
        ((selected.hosts.get hostPosition).edge.finish) =
      (boundary.occurrence selected.source.position).point actual.2.endpoint.parameter := by
  intro actual selected hostPosition
  let interval := prepared.intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
  have mappedBound : position.val < (retained.chords.map ParameterChord.interval).length :=
    (position.isLt.trans_eq prepared.spatial_count).trans_eq
      (List.Map.length_map ParameterChord.interval retained.chords).symm
  have sameInterval : interval = actual.interval :=
    (getElem_congr prepared.intervals_eq (Eq.refl position.val)
      (position.isLt.trans_eq prepared.count_eq)).trans
      (List.Map.getElem_map ParameterChord.interval retained.chords position.val
        (position.isLt.trans_eq prepared.spatial_count) mappedBound)
  have sameTime : interval.right.parameter = actual.2.endpoint.parameter :=
    congrArg (fun edge : Subdivision.ParameterEdge => edge.right.parameter) sameInterval
  exact (selected.right_coordinate position).trans
    (congrArg (fun time => (boundary.occurrence selected.source.position).point time) sameTime)

/-- The retained spatial left node is exactly the same saved host's rational base coordinate.

The original saved interval word and flattened spatial child list are
identified by their indexed readbacks. Neither word nor child is rebuilt.
-/
public theorem left_coordinate (prepared : FineWords path common retained fine fineExteriors)
    (row : Fin cycle.edges.length) (position : Fin prepared.count) :
    let actual := retained.chords[position.val]'(position.isLt.trans_eq prepared.spatial_count)
    let selected := prepared.get row
    let hostPosition := Fin.cast selected.hosts_count.symm position
    (fine.mesh (boundary.occurrence selected.source.position).face).vertices.coordinate
        ((selected.hosts.get hostPosition).edge.start) =
      (boundary.occurrence selected.source.position).point actual.1.endpoint.parameter := by
  intro actual selected hostPosition
  let interval := prepared.intervals[position.val]'(position.isLt.trans_eq prepared.count_eq)
  have mappedBound : position.val < (retained.chords.map ParameterChord.interval).length :=
    (position.isLt.trans_eq prepared.spatial_count).trans_eq
      (List.Map.length_map ParameterChord.interval retained.chords).symm
  have sameInterval : interval = actual.interval :=
    (getElem_congr prepared.intervals_eq (Eq.refl position.val)
      (position.isLt.trans_eq prepared.count_eq)).trans
      (List.Map.getElem_map ParameterChord.interval retained.chords position.val
        (position.isLt.trans_eq prepared.spatial_count) mappedBound)
  have sameTime : interval.left.parameter = actual.1.endpoint.parameter :=
    congrArg (fun edge : Subdivision.ParameterEdge => edge.left.parameter) sameInterval
  exact (selected.left_coordinate position).trans
    (congrArg (fun time => (boundary.occurrence selected.source.position).point time) sameTime)

end FineWords

end SpatialRefinement

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
