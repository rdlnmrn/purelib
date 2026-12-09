module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
public import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Partition
public import Purelib.Data.Fin.Family.Prefix
import Purelib.Topology.Polygon.Stokes.EdgeReordering.Reverse
import Purelib.Topology.Surface.Sewing.SewingProjection
import Purelib.Data.List.Reverse
import Purelib.Data.List.Map
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Boundary
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Joins
import Purelib.Curves.Superelliptic.Branches.Holes.Refinement
import Purelib.Curves.Superelliptic.Branches.Holes.Lift.Cycle.Occurrences
import Purelib.Data.Fin.Product.Code
import Purelib.Data.List.Flatten
import Purelib.Data.List.Flatten.Index
import Purelib.Data.List.OfFn.Nodup
import Purelib.Data.List.Permutation
import Purelib.Data.List.Nodup
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Curves.Superelliptic.Branches.Holes
import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh.Refinement.Occurrences
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.Geometry.Rectangle.Partition.PreparedBoxBoundary.Walk.Subdivision
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Fin.Bijection.Path
import Purelib.Data.List.OfFn.Basic
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! The complete original packet and its actual fine source words retain
every finer inward occurrence and incoming sheet exactly once. Ordered
key blocks and actual prefix bijections preserve multiplicities independently
of endpoint closure or mere membership coverage. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Data.Fin.Product
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)
open Purelib.Geometry.Rectangle.Partition
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh (EdgeBank)
open PuncturedFaces.CellMeshes.Refinement (Exteriors)
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Exterior (LiftedWord)

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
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

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

namespace ParameterPath

variable {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}

namespace SpatialRefinement

namespace FineWords

variable {path : ParameterPath overlaps requested} {common : Nat}
  {retained : SpatialRefinement path (common - path.sampling.depth)}
  {fine : PuncturedFaces.CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : PuncturedFaces.CellMeshes.Refinement.VertexBank fine}

/-- The actual retained full interval count is its original common dyadic width. -/
private theorem count_power (prepared : FineWords path common retained fine fineExteriors) :
    prepared.count = 2 ^ common :=
  prepared.count_eq.trans ((congrArg List.length prepared.intervals_dyadic).trans
    (Subdivision.dyadicEdges_length common path.first.endpoint path.last.endpoint))

/-- The exact finer inward word has one retained native block for each original coarse position. -/
private theorem position_extent (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole) :
    prepared.count * boundary.keys.length = fineBoundary.keys.length :=
  (Nat.mul_comm prepared.count boundary.keys.length).trans
    ((congrArg (fun count => boundary.keys.length * count) (count_power prepared)).trans
      (boundary.keys_length_refinement fineBoundary).symm)

/-- Read the finer inward position from the actual saved coarse source and native number. -/
private def host_position (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (source : Fin cycle.edges.length) (native : Fin prepared.count) : Fin fineBoundary.keys.length :=
  Fin.cast (position_extent prepared fineBoundary)
    (Code.encode (prepared.get source).source.position native)

/-- Read the actual saved local host-start sheet without folding or lifting a prefix again. -/
private def host_sheet (prepared : FineWords path common retained fine fineExteriors)
    (source : Fin cycle.edges.length) (native : Fin prepared.count) : Fin sheets :=
  let selected := prepared.get source
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
  (fine.mesh (boundary.occurrence selected.source.position).face).vertices.sheet host.edge.start

/-- Read both original finer occurrence and sheet labels from the same actual saved source host. -/
private def host_pair (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (source : Fin cycle.edges.length) (native : Fin prepared.count) :
    Fin fineBoundary.keys.length × Fin sheets :=
  (host_position prepared fineBoundary source native, host_sheet prepared source native)

/-- Read the same actual saved host edge through the supplied original fine common vertex map. -/
private def mapped_host (prepared : FineWords path common retained fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (source : Fin cycle.edges.length) (native : Fin prepared.count) : Stokes.OrientedEdge fineVertices.count :=
  let selected := prepared.get source
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
  VertexSewing.OrientedEdge.map
    (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge

/-- The saved host uses that exact finer occurrence and the original actual coordinate-prefix sheet.

The position follows the complete ordered inward key expansion. The
installed same-host occurrence theorem supplies its original face, signed
edge and sheet; only original key and bounded-index equalities transport
that reading to the displayed product position.
-/
private theorem host_readback (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (source : Fin cycle.edges.length) (native : Fin prepared.count) :
    mapped_host prepared fineIdentified source native =
      fineIdentified.occurrenceEdge (fineBoundary.occurrence
        (host_position prepared fineBoundary source native)) (host_sheet prepared source native) ∧
    host_sheet prepared source native =
      (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
        (fine.moves (boundary.occurrence (prepared.get source).source.position).face).entries)
        ((prepared.get source).subdivision.keys.take native.val)).forward (prepared.get source).source.sheet := by
  let selected := prepared.get source
  let hostNative := Fin.cast selected.hosts_count.symm native
  let keyIndex := Fin.cast (selected.hosts.count_eq.trans (LiftedWord.length selected.subdivision.2.val)) hostNative
  let position := host_position prepared fineBoundary source native
  have lengths : ∀ edge ∈ boundary.keys,
      (PreparedBoxBoundary.descendants common edge).length = prepared.count :=
    fun edge _member => (PreparedBoxBoundary.descendants_length common edge).trans (count_power prepared).symm
  have bound := List.Flatten.flatMap_index_lt boundary.keys (PreparedBoxBoundary.descendants common)
    prepared.count lengths selected.source.position native
  have reading := List.Flatten.getElem_flatMap_uniform boundary.keys
    (PreparedBoxBoundary.descendants common) prepared.count lengths
    selected.source.position.val selected.source.position.isLt native.val native.isLt bound
  have indexRead : position.val = selected.source.position.val * prepared.count + native.val :=
    congrArg (fun count => count + native.val) (Nat.mul_comm prepared.count selected.source.position.val)
  have fineKey := (getElem_congr (boundary.keys_refinement fineBoundary) indexRead position.isLt).trans reading
  have keysRead : selected.subdivision.keys = PreparedBoxBoundary.descendants common
      (boundary.keys[selected.source.position.val]'selected.source.position.isLt) :=
    selected.subdivision.keys_eq.trans
      (congrArg (PreparedBoxBoundary.descendants common) (boundary.key_eq selected.source.position))
  have keyRead : fineBoundary.keys[position.val]'position.isLt =
      selected.subdivision.keys[keyIndex.val]'keyIndex.isLt :=
    fineKey.trans (getElem_congr keysRead rfl keyIndex.isLt).symm
  refine Exists.elim (selected.host_occurrence fineBoundary fineIdentified hostNative) ?_
  intro actual readback
  have sameKey : fineBoundary.keys[actual.val]'actual.isLt = fineBoundary.keys[position.val]'position.isLt :=
    (fineBoundary.key_eq actual).symm.trans (readback.2.1.trans keyRead.symm)
  have positions : actual = position :=
    Fin.ext (Nodup.getElem_index_injective fineBoundary.keys_nodup actual.isLt position.isLt sameKey)
  exact ⟨readback.2.2.2.trans
    (congrArg (fun index => fineIdentified.occurrenceEdge (fineBoundary.occurrence index)
      (host_sheet prepared source native)) positions), readback.2.2.1⟩

/-- Equal actual finer labels recover the same original packet source and native host position. -/
private theorem host_pair_injective (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices)
    {first last : Fin cycle.edges.length} {left right : Fin prepared.count}
    (same : host_pair prepared fineBoundary first left = host_pair prepared fineBoundary last right) :
    first = last ∧ left = right := by
  let firstWord := prepared.get first
  let lastWord := prepared.get last
  have codes : Code.encode firstWord.source.position left = Code.encode lastWord.source.position right :=
    by
      apply Fin.ext
      exact congrArg (fun actual : Fin fineBoundary.keys.length => actual.val) (congrArg Prod.fst same)
  have positions : firstWord.source.position = lastWord.source.position :=
    (Code.first_encode prepared.count_pos _ _).symm.trans
      ((congrArg (Code.first prepared.count_pos) codes).trans (Code.first_encode prepared.count_pos _ _))
  have native : left = right :=
    (Code.second_encode prepared.count_pos _ _).symm.trans
      ((congrArg (Code.second prepared.count_pos) codes).trans (Code.second_encode prepared.count_pos _ _))
  have firstRead := (host_readback prepared fineBoundary fineIdentified first left).2
  have lastRead := (host_readback prepared fineBoundary fineIdentified last right).2
  have nativeRead := congrArg (fun number : Nat =>
    (Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
      (fine.moves (boundary.occurrence lastWord.source.position).face).entries)
      (lastWord.subdivision.keys.take number)).forward lastWord.source.sheet) (congrArg Fin.val native)
  have propagated := firstRead.symm.trans ((congrArg Prod.snd same).trans (lastRead.trans nativeRead.symm))
  have sheets := firstWord.source_sheet_eq_of_prefix lastWord positions left.val propagated
  have actualPositions := (congrArg LiftedOccurrence.position firstWord.source_eq).symm.trans
    (positions.trans (congrArg LiftedOccurrence.position lastWord.source_eq))
  have actualSheets := (congrArg LiftedOccurrence.sheet firstWord.source_eq).symm.trans
    (sheets.trans (congrArg LiftedOccurrence.sheet lastWord.source_eq))
  exact ⟨cycle.source_index_eq actualPositions actualSheets, native⟩

/-- Every finer inward position and incoming sheet is represented by one of the same saved packet-source hosts. -/
private theorem host_pair_complete (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (position : Fin fineBoundary.keys.length) (sheet : Fin sheets) :
    ∃ source : Fin cycle.edges.length, ∃ native : Fin prepared.count,
      host_pair prepared fineBoundary source native = (position, sheet) := by
  let originalCode := Fin.cast (position_extent prepared fineBoundary).symm position
  let original := Code.first prepared.count_pos originalCode
  let native := Code.second prepared.count_pos originalCode
  refine Exists.elim (cycle.source_labels_complete original ⟨0, neighborhoods.sheetsPositive⟩) ?_
  intro seed seedRead
  let seedWord := prepared.get seed
  have seedPosition : seedWord.source.position = original :=
    (congrArg LiftedOccurrence.position seedWord.source_eq).trans seedRead.1
  let transport := Fin.Bijection.along (fun key => EdgeBank.lookup key.1 key.2
    (fine.moves (boundary.occurrence seedWord.source.position).face).entries)
    (seedWord.subdivision.keys.take native.val)
  refine Exists.elim (cycle.source_labels_complete original (transport.backward sheet)) ?_
  intro source sourceRead
  let selected := prepared.get source
  have selectedPosition : selected.source.position = original :=
    (congrArg LiftedOccurrence.position selected.source_eq).trans sourceRead.1
  have selectedSheet : selected.source.sheet = transport.backward sheet :=
    (congrArg LiftedOccurrence.sheet selected.source_eq).trans sourceRead.2
  have positions : selected.source.position = seedWord.source.position := selectedPosition.trans seedPosition.symm
  have positionRead : host_position prepared fineBoundary source native = position := by
    apply Fin.ext
    have codes := (congrArg (fun place => Code.encode place native) selectedPosition).trans
      (Code.encode_decode prepared.count_pos originalCode)
    exact congrArg (fun actual : Fin (prepared.count * boundary.keys.length) => actual.val) codes
  have sheetRead : host_sheet prepared source native = sheet :=
    (host_readback prepared fineBoundary fineIdentified source native).2.trans
      ((selected.prefix_forward_eq seedWord positions native.val selected.source.sheet).trans
        ((congrArg transport.forward selectedSheet).trans (transport.forward_backward sheet)))
  exact ⟨source, native, Prod.ext positionRead sheetRead⟩

/-- The actual retained source/native labels permute to the complete finer inward position-by-sheet table. -/
private theorem host_pairs_permutation (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices) :
    List.Perm
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count => host_pair prepared fineBoundary source native))).flatten
      (List.ofFn (fun position : Fin fineBoundary.keys.length =>
        List.ofFn (fun sheet : Fin sheets => (position, sheet)))).flatten := by
  have leftRows (source : Fin cycle.edges.length) :
      (List.ofFn (fun native : Fin prepared.count => host_pair prepared fineBoundary source native)).Nodup :=
    OfFn.Nodup.nodup_ofFn_of_injective (fun _first _last same =>
      (host_pair_injective prepared fineBoundary fineIdentified same).2)
  have leftDisjoint : ∀ first last : Fin cycle.edges.length, first ≠ last →
      ∀ left ∈ List.ofFn (fun native : Fin prepared.count => host_pair prepared fineBoundary first native),
      ∀ right ∈ List.ofFn (fun native : Fin prepared.count => host_pair prepared fineBoundary last native),
      left ≠ right := by
    intro first last different left leftMember right rightMember same
    refine Exists.elim (OfFn.Basic.mem_ofFn.mp leftMember) ?_
    intro firstNative firstRead
    refine Exists.elim (OfFn.Basic.mem_ofFn.mp rightMember) ?_
    intro lastNative lastRead
    exact different (host_pair_injective prepared fineBoundary fineIdentified
      (firstRead.trans (same.trans lastRead.symm))).1
  have rightRows (position : Fin fineBoundary.keys.length) :
      (List.ofFn (fun sheet : Fin sheets => (position, sheet))).Nodup :=
    OfFn.Nodup.nodup_ofFn_of_injective (fun _first _last same => congrArg Prod.snd same)
  have rightDisjoint : ∀ first last : Fin fineBoundary.keys.length, first ≠ last →
      ∀ left ∈ List.ofFn (fun sheet : Fin sheets => (first, sheet)),
      ∀ right ∈ List.ofFn (fun sheet : Fin sheets => (last, sheet)), left ≠ right := by
    intro first last different left leftMember right rightMember same
    refine Exists.elim (OfFn.Basic.mem_ofFn.mp leftMember) ?_
    intro firstSheet firstRead
    refine Exists.elim (OfFn.Basic.mem_ofFn.mp rightMember) ?_
    intro lastSheet lastRead
    exact different (congrArg Prod.fst (firstRead.trans (same.trans lastRead.symm)))
  apply Permutation.of_nodup_mem_iff
    (OfFn.Nodup.nodup_flatten_ofFn _ leftRows leftDisjoint)
    (OfFn.Nodup.nodup_flatten_ofFn _ rightRows rightDisjoint)
  intro value
  constructor
  · intro _member
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨value.1, rfl⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨value.2, rfl⟩)
  · intro _member
    refine Exists.elim (host_pair_complete prepared fineBoundary fineIdentified value.1 value.2) ?_
    intro source selected
    refine Exists.elim selected ?_
    intro native same
    exact mem_flatten_of_mem (OfFn.Basic.mem_ofFn.mpr ⟨source, rfl⟩)
      (OfFn.Basic.mem_ofFn.mpr ⟨native, same⟩)

/-- The mapped saved source/native host word contains each actual finer inward occurrence and sheet exactly once.

The source retains its packet order and every native child. The target
retains original finer perimeter position followed by original incoming
sheet. An actual finite permutation transports each source host through
its original indexed occurrence readback; no closure or membership-only
coverage claim substitutes for multiplicity.
-/
public theorem host_word_permutation (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices) :
    List.Perm
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten
      (List.ofFn (fun position : Fin fineBoundary.keys.length =>
        List.ofFn (fun sheet : Fin sheets =>
          fineIdentified.occurrenceEdge (fineBoundary.occurrence position) sheet))).flatten := by
  let read := fun pair : Fin fineBoundary.keys.length × Fin sheets =>
    fineIdentified.occurrenceEdge (fineBoundary.occurrence pair.1) pair.2
  let left := (List.ofFn (fun source : Fin cycle.edges.length =>
    List.ofFn (fun native : Fin prepared.count => host_pair prepared fineBoundary source native))).flatten
  let right := (List.ofFn (fun position : Fin fineBoundary.keys.length =>
    List.ofFn (fun sheet : Fin sheets => (position, sheet)))).flatten
  have singletonMap (values : List (Fin fineBoundary.keys.length × Fin sheets)) :
      values.flatMap (fun pair => [read pair]) = values.map read := by
    induction values with
    | nil => rfl
    | cons head tail previous => exact congrArg (List.cons (read head)) previous
  have mapped (outer inner : Nat) (entries : Fin outer → Fin inner →
      Fin fineBoundary.keys.length × Fin sheets) :
      ((List.ofFn (fun row => List.ofFn (entries row))).flatten).map read =
        (List.ofFn (fun row => List.ofFn (fun column => read (entries row column)))).flatten :=
    (Flatten.map_flatten read _).trans
      ((congrArg List.flatten (OfFn.Basic.map_ofFn
        (function := fun row : Fin outer => List.ofFn (entries row)) (transform := List.map read))).trans
          (congrArg List.flatten (OfFn.Basic.ofFn_congr (fun row =>
            OfFn.Basic.map_ofFn (function := entries row) (transform := read)))))
  have leftRead : left.flatMap (fun pair => [read pair]) =
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count => mapped_host prepared fineIdentified source native))).flatten :=
    (singletonMap left).trans ((mapped cycle.edges.length prepared.count
      (host_pair prepared fineBoundary)).trans
        (congrArg List.flatten (OfFn.Basic.ofFn_congr (fun source =>
          OfFn.Basic.ofFn_congr (fun native =>
            (host_readback prepared fineBoundary fineIdentified source native).1.symm)))))
  have rightRead : right.flatMap (fun pair => [read pair]) =
      (List.ofFn (fun position : Fin fineBoundary.keys.length => List.ofFn (fun sheet : Fin sheets =>
        fineIdentified.occurrenceEdge (fineBoundary.occurrence position) sheet))).flatten :=
    (singletonMap right).trans (mapped fineBoundary.keys.length sheets (fun position sheet => (position, sheet)))
  exact Eq.mp (congrArg₂ List.Perm leftRead rightRead)
    (Permutation.flatMap (fun pair => [read pair])
      (host_pairs_permutation prepared fineBoundary fineIdentified))

/-- The same complete mapped source/native host word is an exact finer inward-boundary edge reordering. -/
public theorem host_word_reordering (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices) :
    Stokes.EdgeReordering
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge))).flatten
      (List.ofFn (fun position : Fin fineBoundary.keys.length =>
        List.ofFn (fun sheet : Fin sheets =>
          fineIdentified.occurrenceEdge (fineBoundary.occurrence position) sheet))).flatten :=
  Stokes.EdgeReordering.ofPerm (host_word_permutation prepared fineBoundary fineIdentified)

/-- The globally lifted opposite saved host word reorders to the same complete opposite finer inward boundary.

The saved local block size and complete global total are retained scalar
arguments. The original family lift preserves the entire shared finer
vertex bank through their exact casts. Reversing both full words and each
edge keeps every original position, sheet and occurrence multiplicity.
-/
public theorem host_word_opposite_lift_reordering
    (prepared : FineWords path common retained fine fineExteriors)
    (fineBoundary : fineExteriors.HoleBoundary neighbors hole)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (localCount count : Nat) (sizes : Nat → Nat) (family : Fin count)
    (localCount_eq : localCount = sizes family.val)
    (total : Nat) (total_eq : total = Fin.Family.total count sizes) :
    Stokes.EdgeReordering
      (((List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun native : Fin prepared.count =>
          let selected := prepared.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
          VertexSewing.OrientedEdge.map
            (fun point => Fin.castAdd localCount
              (fineIdentified.cellMap (boundary.occurrence selected.source.position).face point))
            host.edge))).flatten.reverse.map Stokes.OrientedEdge.reverse).map
        (VertexSewing.OrientedEdge.map (fun index : Fin (fineVertices.count + localCount) =>
          Fin.cast (congrArg (Nat.add fineVertices.count) total_eq.symm)
            (Fin.Family.lift fineVertices.count count sizes family
              (Fin.cast (congrArg (Nat.add fineVertices.count) localCount_eq) index)))))
      (((fineBoundary.indexedEdges fineIdentified).map
        (VertexSewing.OrientedEdge.map (Fin.castAdd total))).reverse.map Stokes.OrientedEdge.reverse) := by
  let entries := fun (source : Fin cycle.edges.length) (native : Fin prepared.count) =>
    let selected := prepared.get source
    let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
    VertexSewing.OrientedEdge.map
      (fineIdentified.cellMap (boundary.occurrence selected.source.position).face) host.edge
  let hosts := (List.ofFn (fun source => List.ofFn (entries source))).flatten
  let localHosts := (List.ofFn (fun source : Fin cycle.edges.length =>
    List.ofFn (fun native : Fin prepared.count =>
      let selected := prepared.get source
      let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
      VertexSewing.OrientedEdge.map
        (fun point => Fin.castAdd localCount
          (fineIdentified.cellMap (boundary.occurrence selected.source.position).face point)) host.edge))).flatten
  let lift := fun index : Fin (fineVertices.count + localCount) =>
    Fin.cast (congrArg (Nat.add fineVertices.count) total_eq.symm)
      (Fin.Family.lift fineVertices.count count sizes family
        (Fin.cast (congrArg (Nat.add fineVertices.count) localCount_eq) index))
  have shared (index : Fin fineVertices.count) :
      lift (Fin.castAdd localCount index) = Fin.castAdd total index := by
    have localRead :
        Fin.cast (congrArg (Nat.add fineVertices.count) localCount_eq) (Fin.castAdd localCount index) =
          Fin.castAdd (sizes family.val) index := Fin.ext rfl
    have familyRead := (congrArg (Fin.Family.lift fineVertices.count count sizes family) localRead).trans
      (Fin.Family.lift_shared fineVertices.count count sizes family index)
    have totalRead :
        Fin.cast (congrArg (Nat.add fineVertices.count) total_eq.symm)
          (Fin.castAdd (Fin.Family.total count sizes) index) = Fin.castAdd total index := Fin.ext rfl
    exact (congrArg (Fin.cast (congrArg (Nat.add fineVertices.count) total_eq.symm)) familyRead).trans totalRead
  have localRead : hosts.map (VertexSewing.OrientedEdge.map (Fin.castAdd localCount)) = localHosts := by
    have mapped := (Flatten.map_flatten (VertexSewing.OrientedEdge.map (Fin.castAdd localCount))
      (List.ofFn (fun source => List.ofFn (entries source)))).trans
        ((congrArg List.flatten (OfFn.Basic.map_ofFn
          (function := fun source : Fin cycle.edges.length => List.ofFn (entries source))
          (transform := List.map (VertexSewing.OrientedEdge.map (Fin.castAdd localCount))))).trans
            (congrArg List.flatten (OfFn.Basic.ofFn_congr (fun source =>
              OfFn.Basic.map_ofFn (function := entries source)
                (transform := VertexSewing.OrientedEdge.map (Fin.castAdd localCount))))))
    exact mapped.trans (congrArg List.flatten (OfFn.Basic.ofFn_congr (fun source =>
      OfFn.Basic.ofFn_congr (fun native =>
        let selected := prepared.get source
        let host := selected.hosts.get (Fin.cast selected.hosts_count.symm native)
        VertexSewing.OrientedEdge.map_comp
          (fineIdentified.cellMap (boundary.occurrence selected.source.position).face)
          (Fin.castAdd localCount) host.edge))))
  have composed := SewingProjection.edgeList_map_comp (Fin.castAdd localCount) lift (Fin.castAdd total)
    shared hosts
  have globalRead : localHosts.map (VertexSewing.OrientedEdge.map lift) =
      hosts.map (VertexSewing.OrientedEdge.map (Fin.castAdd total)) :=
    (congrArg (List.map (VertexSewing.OrientedEdge.map lift)) localRead.symm).trans composed
  have commute :
      localHosts.reverse.map (fun edge => VertexSewing.OrientedEdge.map lift edge.reverse) =
        localHosts.reverse.map (fun edge => (VertexSewing.OrientedEdge.map lift edge).reverse) :=
    Map.map_congr_left (fun edge _member => VertexSewing.OrientedEdge.map_reverse lift edge)
  have reverseRead :
      (localHosts.reverse.map Stokes.OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map lift) =
        (localHosts.map (VertexSewing.OrientedEdge.map lift)).reverse.map Stokes.OrientedEdge.reverse :=
    (Map.map_map (VertexSewing.OrientedEdge.map lift) Stokes.OrientedEdge.reverse localHosts.reverse).trans
      (commute.trans ((Map.map_map Stokes.OrientedEdge.reverse
        (VertexSewing.OrientedEdge.map lift) localHosts.reverse).symm.trans
          (congrArg (List.map Stokes.OrientedEdge.reverse)
            (Reverse.map_reverse (VertexSewing.OrientedEdge.map lift) localHosts))))
  have sourceRead :
      (localHosts.reverse.map Stokes.OrientedEdge.reverse).map (VertexSewing.OrientedEdge.map lift) =
        (hosts.map (VertexSewing.OrientedEdge.map (Fin.castAdd total))).reverse.map
          Stokes.OrientedEdge.reverse :=
    reverseRead.trans (congrArg (fun word => word.reverse.map Stokes.OrientedEdge.reverse) globalRead)
  have ordering := Stokes.EdgeReordering.opposite
    (VertexSewing.EdgeReordering.map (Fin.castAdd total)
      (host_word_reordering prepared fineBoundary fineIdentified))
  exact Eq.mpr (congrArg (fun word => Stokes.EdgeReordering word
    (((fineBoundary.indexedEdges fineIdentified).map
      (VertexSewing.OrientedEdge.map (Fin.castAdd total))).reverse.map Stokes.OrientedEdge.reverse)) sourceRead)
    ordering

end FineWords

end SpatialRefinement

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
