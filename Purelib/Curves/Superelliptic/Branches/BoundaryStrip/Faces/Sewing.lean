module

public import Purelib.Curves.Superelliptic.Branches.BoundaryStrip.Faces.Labels
public import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Occurrences
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Joins
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement.Coordinates
public import Purelib.Curves.Superelliptic.Branches.BoundarySubdivision.Coordinates
import Purelib.Curves.Superelliptic.Branches.BoundaryCurve
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Branches.ParameterPath.Refinement
import Purelib.Curves.Superelliptic.Branches.Polygon
import Purelib.Riemann.Branches.ClearSheetContinuation
public import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement
import Purelib.RootIsolation.Power.Mesh.Exterior.Hosts
import Purelib.Topology.Mesh.IndexedQuadrilaterals.CyclicRefinement.Edges
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Polygon.Stokes
import Purelib.Data.Fin
import Purelib.Data.Fin.Family
import Purelib.Data.Fin.Product.Code
import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Product
import Purelib.Data.List.OfFn.Reverse
import Purelib.Data.List.Reverse.Flatten
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.QuotientFreeOmega

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! Refined cap labels read their common outer vertices from the same actual
fine host bank. The original inner labels occupy a disjoint appended block.
The materialized map retains the actual subdivision and point owners;
no point, program, row, sheet orbit or identification is prepared again. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Fin (addCases addCases_left addCases_right)
open Purelib.Data.Rat
open Purelib.Data.Fin.Product
open Purelib.Data.Fin.Cyclic
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Riemann.Branches.ClearSheetContinuation
open Purelib.Topology.Mesh
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {baseSheet : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

namespace ParameterPath.Polygon.BoundaryCurve

open ParameterPath.SpatialRefinement (FineWords)

variable {cycle : lifted.Cycle baseSheet} {start : Nat} {requested : Fraction.Rational}
  {square : Geometry.Rational.Box}
  {overlaps : BranchOverlaps cycle start square} {path : ParameterPath overlaps requested}

variable {polygon : Polygon path} {common : Nat}
  {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}
  {saved : {entries : List (boundary.LiftedOccurrence identified × Subdivision.ParameterEdge) //
    entries = (List.ofFn (fun index : Fin polygon.joinedReadings.length => subdivision polygon index)).reverse}}

/-- Read one endpoint of the same saved fine host in the supplied common map. -/
private def common_at (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (source : Fin cycle.edges.length) (position : Fin words.count) (finish : Bool) : Fin fineVertices.count :=
  let selected := words.get source
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
  fineIdentified.cellMap (boundary.occurrence selected.source.position).face
    (if finish then host.edge.finish else host.edge.start)

namespace RefinedEntry

/-- Read an actual child's same saved fine-host endpoint in the supplied finer common bank.

The original parent and native child select the host in the retained
FineWords bank. The actual finer vertex map is a value; no source word,
host finder, point or identification is constructed by this reading.
-/
public def commonEndpoint (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved) (finish : Bool) : Fin fineVertices.count :=
  common_at spatial words fineIdentified (row polygon entry.parent.index)
    (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)) finish

/-- The original child's endpoint reading uses its same actual selected host and cell map. -/
public theorem commonEndpoint_eq (spatial : path.SpatialRefinement (common - path.sampling.depth))
    (words : FineWords path common spatial fine fineExteriors)
    (fineIdentified : fineSewing.Vertices fineVertices)
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved) (finish : Bool) :
    let selected := words.get (row polygon entry.parent.index)
    let position := Fin.cast selected.hosts_count.symm
      (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial))
    let host := selected.hosts.get position
    entry.commonEndpoint spatial words fineIdentified finish =
      fineIdentified.cellMap (boundary.occurrence selected.source.position).face
        (if finish then host.edge.finish else host.edge.start) := by
  rfl

end RefinedEntry

namespace OuterSubdivision.NewOuterPoints

variable (polygon)

variable (count : Nat) (count_eq : count = polygon.joinedReadings.length)
  (interior : Nat) (interior_eq : interior + 1 = 2 ^ (common - path.sampling.depth))
  (indexed : OuterSubdivision polygon (common - path.sampling.depth) saved)
  (indexed_eq : indexed = prepareOuterSubdivision polygon (common - path.sampling.depth) saved)
  (spatial : path.SpatialRefinement (common - path.sampling.depth))
  (points : NewOuterPoints polygon indexed spatial)
  (words : FineWords path common spatial fine fineExteriors)
  (fineIdentified : fineSewing.Vertices fineVertices)

/-- Materialize all refined cap labels in the same finer bank with one disjoint block of original inner labels.

Original outer labels read the first child host's source. New outer labels
read the SAME pointAtCode cache's actual entry and its host finish. The
old inner labels keep their original bounded order in an appended block.
All counts and readers are retained before the finite entry callback.
-/
public def commonLabels :
    Data.Vector (Fin (fineVertices.count + count)) (IndexedQuadrilaterals.refinedVertexCount count interior) :=
  let commonCount := fineVertices.count
  let oldCount := count
  let oldSize := 2 * oldCount
  let interiorCount := interior
  let newSize := interiorCount * oldCount
  let readOuter := fun index : Fin oldCount =>
    let entry := entryAtCode polygon oldCount count_eq (interiorCount + 1) interior_eq indexed indexed_eq
      (Code.encode index ⟨0, Nat.succ_pos interiorCount⟩)
    Fin.castAdd oldCount (entry.commonEndpoint spatial words fineIdentified false)
  let readInner := fun index : Fin oldCount => Fin.natAdd commonCount index
  let readOld := fun vertex : Fin oldSize =>
    addCases readOuter readInner (Fin.cast (Nat.two_mul oldCount) vertex)
  let readNew := fun code : Fin newSize =>
    let actual := pointAtCode polygon oldCount count_eq interiorCount interior_eq indexed indexed_eq spatial points code
    Fin.castAdd oldCount (actual.1.commonEndpoint spatial words fineIdentified true)
  Vector.Basic.vectorOfFn fun vertex : Fin (IndexedQuadrilaterals.refinedVertexCount oldCount interiorCount) =>
    addCases readOld readNew vertex

/-- A retained old label reads the same original two-block endpoint dispatch. -/
private theorem commonLabels_retained (vertex : Fin (2 * count)) :
    commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (IndexedQuadrilaterals.retainVertex interior vertex) =
      addCases
        (fun index : Fin count =>
          Fin.castAdd count ((entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
            (Code.encode index ⟨0, Nat.succ_pos interior⟩)).commonEndpoint spatial words fineIdentified false))
        (fun index : Fin count => Fin.natAdd fineVertices.count index)
        (Fin.cast (Nat.two_mul count) vertex) := by
  unfold commonLabels
  rewrite [Vector.Basic.vectorOfFn_apply]
  have same : IndexedQuadrilaterals.retainVertex interior vertex = Fin.castAdd (interior * count) vertex := by
    apply Fin.ext
    rfl
  exact (congrArg (fun index : Fin (IndexedQuadrilaterals.refinedVertexCount count interior) =>
    (addCases _ _ index : Fin (fineVertices.count + count))) same).trans (addCases_left _ _ vertex)

/-- Every retained outer label is the same first native child's actual fine source label. -/
public theorem commonLabels_outer (index : Fin count) :
    commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)) =
      Fin.castAdd count ((entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
        (Code.encode index ⟨0, Nat.succ_pos interior⟩)).commonEndpoint spatial words fineIdentified false) := by
  have same : Fin.cast (Nat.two_mul count) (IndexedQuadrilaterals.outerIndex index) = Fin.castAdd count index := by
    apply Fin.ext
    rfl
  exact (commonLabels_retained polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    words fineIdentified (IndexedQuadrilaterals.outerIndex index)).trans
      ((congrArg (fun vertex => addCases _ _ vertex) same).trans (addCases_left _ _ index))

/-- Every retained inner label lies in the same disjoint appended original-label block. -/
public theorem commonLabels_inner (index : Fin count) :
    commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.innerIndex index)) =
      Fin.natAdd fineVertices.count index := by
  have same : Fin.cast (Nat.two_mul count) (IndexedQuadrilaterals.innerIndex index) = Fin.natAdd count index := by
    apply Fin.ext
    rfl
  exact (commonLabels_retained polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    words fineIdentified (IndexedQuadrilaterals.innerIndex index)).trans
      ((congrArg (fun vertex => addCases _ _ vertex) same).trans (addCases_right _ _ index))

/-- An actual appended code reads the SAME cached new point's fine host finish. -/
public theorem commonLabels_code (code : Fin (interior * count)) :
    commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (Fin.natAdd (2 * count) code) =
      Fin.castAdd count ((pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points code).1.commonEndpoint spatial words fineIdentified true) := by
  unfold commonLabels
  exact (Vector.Basic.vectorOfFn_apply _ _).trans (addCases_right _ _ code)

/-- Distinct original inner labels remain distinct in the common label table. -/
public theorem commonLabels_inner_injective {first last : Fin count}
    (same : commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      words fineIdentified (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.innerIndex first)) =
      commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points
        words fineIdentified (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.innerIndex last))) :
    first = last := by
  have added := (commonLabels_inner polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    words fineIdentified first).symm.trans
      (same.trans (commonLabels_inner polygon count count_eq interior interior_eq indexed indexed_eq spatial points
        words fineIdentified last))
  apply Fin.ext
  exact Nat.add_left_cancel (congrArg Fin.val added)

/-- No original inner label is a label of the retained finer ordinary bank. -/
public theorem commonLabels_inner_ne_fine (inner : Fin count) (ordinary : Fin fineVertices.count) :
    commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.innerIndex inner)) ≠
      Fin.castAdd count ordinary := by
  intro same
  have labels := (commonLabels_inner polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    words fineIdentified inner).symm.trans same
  have scalar := congrArg Fin.val labels
  have bounded := ordinary.isLt
  change fineVertices.count + inner.val = ordinary.val at scalar
  omega0

include interior_eq in
/-- A retained child's common-word position uses only its original chord and native coordinate. -/
private theorem common_position_val
    (entry : RefinedEntry polygon (common - path.sampling.depth) saved) :
    (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)).val =
      (position polygon entry.parent.index).val * (interior + 1) + entry.index.val :=
  (entry.spatialIndex_val spatial).trans
    (congrArg (fun width : Nat => (position polygon entry.parent.index).val * width + entry.index.val)
      (entry.parent.count_pow.trans interior_eq.symm))

include interior_eq in
/-- Equal original parent and native readings locate the same stored fine host endpoint. -/
private theorem common_endpoint_congr
    (first last : RefinedEntry polygon (common - path.sampling.depth) saved)
    (parents : first.parent.index = last.parent.index) (native : first.index.val = last.index.val) (finish : Bool) :
    first.commonEndpoint spatial words fineIdentified finish =
      last.commonEndpoint spatial words fineIdentified finish := by
  have sources := congrArg (row polygon) parents
  have positions : Fin.cast (FineWords.spatial_count words).symm (first.spatialIndex spatial) =
      Fin.cast (FineWords.spatial_count words).symm (last.spatialIndex spatial) := by
    apply Fin.ext
    exact (common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words) first).trans
        ((congrArg₂ (fun parent child : Nat => parent * (interior + 1) + child)
          (congrArg (fun original => (position polygon original).val) parents) native).trans
            (common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
              (spatial := spatial) (words := words) last).symm)
  exact congrArg₂ (fun source position => common_at spatial words fineIdentified source position finish)
    sources positions

/-- An original middle label reads the same canonical native child's actual fine endpoint.

Only parent and native scalar identities connect the actual pointAtCode
entry to the full entry bank. No whole point/cache equality is inferred.
-/
public theorem commonLabels_outerMiddle (index : Fin count) (native : Fin interior) :
    commonLabels polygon count count_eq interior interior_eq indexed indexed_eq spatial points words fineIdentified
        (IndexedQuadrilaterals.outerMiddle index native) =
      Fin.castAdd count ((entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
        (Code.encode index native.castSucc)).commonEndpoint spatial words fineIdentified true) := by
  let original := pointAtCode polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    (Code.encode index native)
  let actual := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
    (Code.encode index native.castSucc)
  have originalRead := pointAtCode_indices polygon count count_eq interior interior_eq indexed indexed_eq
    spatial points index native
  have actualRead := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
    index native.castSucc
  have parents : original.1.parent.index = actual.parent.index :=
    Fin.ext (originalRead.1.trans actualRead.1.symm)
  have nativeEq : original.1.index.val = actual.index.val := originalRead.2.trans actualRead.2.symm
  have endpoints := common_endpoint_congr (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
    (spatial := spatial) (words := words) (fineIdentified := fineIdentified) original.1 actual parents nativeEq true
  exact (commonLabels_code polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    words fineIdentified (Code.encode index native)).trans (congrArg (Fin.castAdd count) endpoints)

include interior_eq in
/-- The actual saved fine word has one retained uniform native block per original chord. -/
private theorem common_word_extent : words.count = path.chords.length * (interior + 1) := by
  let fiber := fun block : (original : ParameterChord overlaps path.sampling.stage) ×
    ParameterPath.SubdivisionBlock overlaps path.sampling.stage (common - path.sampling.depth) original => block.2.val
  have uniform : ∀ block ∈ spatial.blocks, (fiber block).length = interior + 1 :=
    fun block _member => block.2.length.trans interior_eq.symm
  exact (FineWords.spatial_count words).trans
    ((congrArg List.length spatial.chords_eq).trans
      ((List.Flatten.flatMap_length_of_constant spatial.blocks fiber (interior + 1) uniform).trans
        (congrArg (fun size : Nat => size * (interior + 1)) spatial.blocks_length)))

/-- Consecutive native children in the same original row share their literal common endpoint. -/
public theorem entryEndpoints_adjacent
    (retains : CellMeshes.Refinement.Retains refined fine)
    (index : Fin count) (native : Fin interior) :
    let first := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index native.castSucc)
    let last := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index native.succ)
    first.commonEndpoint spatial words fineIdentified true =
      last.commonEndpoint spatial words fineIdentified false := by
  intro first last
  have firstRead := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq
    indexed indexed_eq index native.castSucc
  have lastRead := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq
    indexed indexed_eq index native.succ
  have parents : first.parent.index = last.parent.index := Fin.ext (firstRead.1.trans lastRead.1.symm)
  let source := row polygon first.parent.index
  let firstPosition := Fin.cast (FineWords.spatial_count words).symm (first.spatialIndex spatial)
  let lastPosition := Fin.cast (FineWords.spatial_count words).symm (last.spatialIndex spatial)
  have consecutive : firstPosition.val + 1 = lastPosition.val := by
    have left := common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words) first
    have right := common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words) last
    have positions := congrArg (fun parent => (position polygon parent).val) parents
    have products := congrArg (fun chord : Nat => chord * (interior + 1)) positions
    have nativeRead : first.index.val + 1 = last.index.val :=
      (congrArg (fun value : Nat => value + 1) firstRead.2).trans lastRead.2.symm
    omega0
  have joined := (words.get source).hosts_adjacent retains firstPosition lastPosition consecutive
  have mapped := congrArg (fineIdentified.cellMap (boundary.occurrence (words.get source).source.position).face)
    joined
  exact mapped.trans (congrArg (fun actualSource =>
    common_at spatial words fineIdentified actualSource lastPosition false) (congrArg (row polygon) parents))

/-- The final native child joins the first child of the actual next original polygon row.

The original embedded joined word distinguishes a following chord within
one packet source from the final chord's cyclic next source. The first
case uses the same stored word's adjacency; the second uses its complete
saved source-orbit closure in the finer common map.
-/
public theorem coarseEndpoints_join
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded) (positive : 0 < count) (index : Fin count) :
    let next := Successor.cyclicSuccessor positive index
    let first := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index (Fin.last interior))
    let last := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode next ⟨0, Nat.succ_pos interior⟩)
    first.commonEndpoint spatial words fineIdentified true =
      last.commonEndpoint spatial words fineIdentified false := by
  intro next first last
  let oldIndex := Fin.cast count_eq index
  let oldNext := Successor.cyclicSuccessor polygon.joinedReadings_pos oldIndex
  have castNext : Fin.cast count_eq next = oldNext := by
    have castSuccessor : ∀ {left right : Nat} (same : left = right)
        (leftPositive : 0 < left) (rightPositive : 0 < right) (original : Fin left),
        Fin.cast same (Successor.cyclicSuccessor leftPositive original) =
          Successor.cyclicSuccessor rightPositive (Fin.cast same original) := by
      intro left right same leftPositive rightPositive original
      cases same
      rfl
    exact castSuccessor count_eq positive polygon.joinedReadings_pos index
  have firstRead := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq
    indexed indexed_eq index (Fin.last interior)
  have lastRead := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq
    indexed indexed_eq next ⟨0, Nat.succ_pos interior⟩
  have firstParent : first.parent.index = oldIndex := Fin.ext firstRead.1
  have lastParent : last.parent.index = oldNext := (Fin.ext lastRead.1).trans castNext
  have firstRow : (segment polygon oldIndex).1 = row polygon oldIndex :=
    (congrArg Prod.fst (segment_eq polygon oldIndex)).trans (row_eq polygon oldIndex).symm
  have lastRow : (segment polygon oldNext).1 = row polygon oldNext :=
    (congrArg Prod.fst (segment_eq polygon oldNext)).trans (row_eq polygon oldNext).symm
  obtain ⟨firstChord, lastChord, firstSelected, lastSelected, branches⟩ :=
    cyclic_consecutive polygon embedded oldIndex
  have firstChordEq : firstChord = position polygon oldIndex :=
    Option.some.inj (firstSelected.symm.trans (position_eq polygon oldIndex))
  have lastChordEq : lastChord = position polygon oldNext :=
    Option.some.inj (lastSelected.symm.trans (position_eq polygon oldNext))
  let firstSource := row polygon first.parent.index
  let lastSource := row polygon last.parent.index
  let firstPosition := Fin.cast (FineWords.spatial_count words).symm (first.spatialIndex spatial)
  let lastPosition := Fin.cast (FineWords.spatial_count words).symm (last.spatialIndex spatial)
  have leftValue : firstPosition.val = (position polygon oldIndex).val * (interior + 1) + interior :=
    (common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words) first).trans
        (congrArg₂ (fun chord child : Nat => chord * (interior + 1) + child)
          (congrArg (fun parent => (position polygon parent).val) firstParent) firstRead.2)
  have rightValue : lastPosition.val = (position polygon oldNext).val * (interior + 1) + 0 :=
    (common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words) last).trans
        (congrArg₂ (fun chord child : Nat => chord * (interior + 1) + child)
          (congrArg (fun parent => (position polygon parent).val) lastParent) lastRead.2)
  rcases branches with sameRow | nextRow
  · have sources : firstSource = lastSource := (congrArg (row polygon) firstParent).trans
      (firstRow.symm.trans (sameRow.1.trans (lastRow.trans (congrArg (row polygon) lastParent).symm)))
    have chords : (position polygon oldIndex).val + 1 = (position polygon oldNext).val :=
      (congrArg (fun chord : Fin path.chords.length => chord.val + 1) firstChordEq).symm.trans
        (sameRow.2.trans (congrArg Fin.val lastChordEq))
    have consecutive : firstPosition.val + 1 = lastPosition.val := by
      have step : ((position polygon oldIndex).val + 1) * (interior + 1) =
          (position polygon oldIndex).val * (interior + 1) + (interior + 1) := Nat.succ_mul _ _
      have moved := congrArg (fun chord : Nat => chord * (interior + 1)) chords
      omega0
    have joined := (words.get firstSource).hosts_adjacent retains firstPosition lastPosition consecutive
    have mapped := congrArg
      (fineIdentified.cellMap (boundary.occurrence (words.get firstSource).source.position).face) joined
    exact mapped.trans (congrArg (fun actualSource =>
      common_at spatial words fineIdentified actualSource lastPosition false) sources)
  · have sourcePositive : 0 < cycle.edges.length :=
      Nat.lt_of_lt_of_le (by decide : 0 < 4) cycle.length_ge_four
    have sources : lastSource = Successor.cyclicSuccessor sourcePositive firstSource :=
      (congrArg (row polygon) lastParent).trans
        (lastRow.symm.trans (nextRow.1.trans
          ((congrArg overlaps.next firstRow).trans
            ((overlaps.next_eq (row polygon oldIndex)).trans
              (congrArg (Successor.cyclicSuccessor sourcePositive)
                (congrArg (row polygon) firstParent).symm)))))
    have firstFinal : (position polygon oldIndex).val + 1 = path.chords.length :=
      (congrArg (fun chord : Fin path.chords.length => chord.val + 1) firstChordEq).symm.trans nextRow.2.1
    have lastInitial : (position polygon oldNext).val = 0 :=
      (congrArg Fin.val lastChordEq).symm.trans nextRow.2.2
    have atStart : lastPosition.val = 0 := by
      exact rightValue.trans ((congrArg (fun chord : Nat => chord * (interior + 1) + 0) lastInitial).trans
        ((Nat.add_zero _).trans (Nat.zero_mul _)))
    have atFinish : firstPosition.val + 1 = words.count := by
      have step : ((position polygon oldIndex).val + 1) * (interior + 1) =
          (position polygon oldIndex).val * (interior + 1) + (interior + 1) := Nat.succ_mul _ _
      have moved := congrArg (fun chord : Nat => chord * (interior + 1)) firstFinal
      have extent := common_word_extent (interior := interior) (interior_eq := interior_eq)
        (spatial := spatial) (words := words)
      omega0
    have joined := words.hosts_cyclic retains fineIdentified sourcePositive firstSource
      lastPosition firstPosition atStart atFinish
    exact joined.trans (congrArg (fun actualSource =>
      common_at spatial words fineIdentified actualSource lastPosition false) sources.symm)

/-- The same actual label vector reads both endpoints of one original native child. -/
public theorem commonLabels_native
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded) (positive : 0 < count)
    (labels : Data.Vector (Fin (fineVertices.count + count))
      (IndexedQuadrilaterals.refinedVertexCount count interior))
    (labels_eq : labels = commonLabels polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points words fineIdentified)
    (index : Fin count) (native : Fin (interior + 1)) :
    let entry := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index native)
    (labels (if zero : native.val = 0 then
        IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)
      else IndexedQuadrilaterals.outerMiddle index ⟨native.val - 1, by omega0⟩) =
      Fin.castAdd count (entry.commonEndpoint spatial words fineIdentified false)) ∧
    (labels (if final : native.val = interior then
        IndexedQuadrilaterals.retainVertex interior
          (IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor positive index))
      else IndexedQuadrilaterals.outerMiddle index ⟨native.val, by omega0⟩) =
      Fin.castAdd count (entry.commonEndpoint spatial words fineIdentified true)) := by
  intro entry
  have saved (vertex : Fin (IndexedQuadrilaterals.refinedVertexCount count interior)) :
      labels vertex = commonLabels polygon count count_eq interior interior_eq indexed indexed_eq
        spatial points words fineIdentified vertex := congrArg (fun actual => actual vertex) labels_eq
  let select := fun child : Fin (interior + 1) =>
    entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq (Code.encode index child)
  constructor
  · by_cases zero : native.val = 0
    · rewrite [dite_eq_left zero]
      have same : native = ⟨0, Nat.succ_pos interior⟩ := Fin.ext zero
      have entryRead : select ⟨0, Nat.succ_pos interior⟩ = entry := congrArg select same.symm
      exact (saved _).trans
        ((commonLabels_outer polygon count count_eq interior interior_eq indexed indexed_eq spatial points
          words fineIdentified index).trans
            (congrArg (fun actual => Fin.castAdd count (actual.commonEndpoint spatial words fineIdentified false))
              entryRead))
    · rewrite [dite_eq_right zero]
      let preceding : Fin interior := ⟨native.val - 1, by have bounded := native.isLt; omega0⟩
      have next : preceding.succ = native := by
        apply Fin.ext
        have bounded := native.isLt
        change native.val - 1 + 1 = native.val
        omega0
      have joined := entryEndpoints_adjacent polygon count count_eq interior interior_eq indexed indexed_eq
        spatial words fineIdentified retains index preceding
      have entryRead : select preceding.succ = entry := congrArg select next
      exact (saved _).trans
        ((commonLabels_outerMiddle polygon count count_eq interior interior_eq indexed indexed_eq spatial points
          words fineIdentified index preceding).trans
            (congrArg (Fin.castAdd count)
              (joined.trans (congrArg (fun actual => actual.commonEndpoint spatial words fineIdentified false)
                entryRead))))
  · by_cases final : native.val = interior
    · rewrite [dite_eq_left final]
      have same : native = Fin.last interior := Fin.ext final
      have entryRead : select (Fin.last interior) = entry := congrArg select same.symm
      have joined := coarseEndpoints_join polygon count count_eq interior interior_eq indexed indexed_eq
        spatial words fineIdentified retains embedded positive index
      exact (saved _).trans
        ((commonLabels_outer polygon count count_eq interior interior_eq indexed indexed_eq spatial points
          words fineIdentified (Successor.cyclicSuccessor positive index)).trans
            (congrArg (Fin.castAdd count)
              (joined.symm.trans (congrArg (fun actual => actual.commonEndpoint spatial words fineIdentified true)
                entryRead))))
    · rewrite [dite_eq_right final]
      let middle : Fin interior := ⟨native.val, by have bounded := native.isLt; omega0⟩
      have same : middle.castSucc = native := Fin.ext rfl
      have entryRead : select middle.castSucc = entry := congrArg select same
      exact (saved _).trans
        ((commonLabels_outerMiddle polygon count count_eq interior interior_eq indexed indexed_eq spatial points
          words fineIdentified index middle).trans
            (congrArg (fun actual => Fin.castAdd count (actual.commonEndpoint spatial words fineIdentified true))
              entryRead))

/-- Read the mapped directed edge of the same actual fine host without selecting another owner. -/
private def common_edge (source : Fin cycle.edges.length) (position : Fin words.count) :
    Stokes.OrientedEdge (fineVertices.count + count) :=
  let selected := words.get source
  let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
  VertexSewing.OrientedEdge.map
    (fun localPoint => Fin.castAdd count
      (fineIdentified.cellMap (boundary.occurrence selected.source.position).face localPoint))
    host.edge

/-- The mapped host start is the same original endpoint reading. -/
private theorem common_edge_start (source : Fin cycle.edges.length) (position : Fin words.count) :
    (common_edge (count := count) (spatial := spatial) (words := words)
      (fineIdentified := fineIdentified) source position).start =
        Fin.castAdd count (common_at spatial words fineIdentified source position false) := by
  rfl

/-- The mapped host finish is the same original endpoint reading. -/
private theorem common_edge_finish (source : Fin cycle.edges.length) (position : Fin words.count) :
    (common_edge (count := count) (spatial := spatial) (words := words)
      (fineIdentified := fineIdentified) source position).finish =
        Fin.castAdd count (common_at spatial words fineIdentified source position true) := by
  rfl

/-- Each actual saved fan side has exactly the reversed same-host labels in the common bank. -/
private theorem commonLabels_fan_side
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded) (positive : 0 < count)
    (labels : Data.Vector (Fin (fineVertices.count + count))
      (IndexedQuadrilaterals.refinedVertexCount count interior))
    (labels_eq : labels = commonLabels polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points words fineIdentified)
    (rows : IndexedQuadrilaterals.CyclicOuterRefinement positive interior)
    (index : Fin count) (fan : Fin (interior + 1)) :
    let native : Fin (interior + 1) := ⟨interior - fan.val, by have bound := fan.isLt; omega0⟩
    let entry := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index native)
    let source := row polygon entry.parent.index
    let position := Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)
    VertexSewing.OrientedEdge.map labels
        ((rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0) =
      (common_edge (count := count) (spatial := spatial) (words := words)
        (fineIdentified := fineIdentified) source position).reverse := by
  intro native entry source position
  let face := rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)
  let actualEdge := common_edge (count := count) (spatial := spatial) (words := words)
    (fineIdentified := fineIdentified) source position
  have outerRead := IndexedQuadrilaterals.CyclicOuterRefinement.mesh_outer_edge rows index fan
  have sourceRead : (face.edge 0).start =
      (if final : native.val = interior then
        IndexedQuadrilaterals.retainVertex interior
          (IndexedQuadrilaterals.outerIndex (Successor.cyclicSuccessor positive index))
      else IndexedQuadrilaterals.outerMiddle index ⟨native.val, by have bound := native.isLt; omega0⟩) :=
    congrArg Stokes.OrientedEdge.start outerRead
  have finishRead : (face.edge 0).finish =
      (if zero : native.val = 0 then
        IndexedQuadrilaterals.retainVertex interior (IndexedQuadrilaterals.outerIndex index)
      else IndexedQuadrilaterals.outerMiddle index ⟨native.val - 1, by have bound := native.isLt; omega0⟩) :=
    congrArg Stokes.OrientedEdge.finish outerRead
  have endpoints := commonLabels_native polygon count count_eq interior interior_eq indexed indexed_eq spatial points
    words fineIdentified retains embedded positive labels labels_eq index native
  have startEq : labels (face.edge 0).start = actualEdge.reverse.start :=
    (congrArg labels sourceRead).trans
      (endpoints.2.trans ((common_edge_finish (count := count) (spatial := spatial) (words := words)
        (fineIdentified := fineIdentified) source position).symm.trans
          (Stokes.OrientedEdge.reverse_start actualEdge).symm))
  have finishEq : labels (face.edge 0).finish = actualEdge.reverse.finish :=
    (congrArg labels finishRead).trans
      (endpoints.1.trans ((common_edge_start (count := count) (spatial := spatial) (words := words)
        (fineIdentified := fineIdentified) source position).symm.trans
          (Stokes.OrientedEdge.reverse_finish actualEdge).symm))
  exact congrArg₂ Stokes.OrientedEdge.mk startEq finishEq
/-- The actual joined rows enumerate every original source and bounded chord in their retained order. -/
private theorem joined_row_positions :
    List.ofFn (fun index : Fin count =>
      (row polygon (Fin.cast count_eq index), position polygon (Fin.cast count_eq index))) =
      (List.ofFn fun source : Fin cycle.edges.length => source).flatMap
        (fun source => List.ofFn fun chord : Fin path.chords.length => (source, chord)) := by
  let fallback : Fin path.chords.length :=
    ⟨0, (Nat.two_pow_pos path.sampling.depth).trans_eq path.length.symm⟩
  let read := fun label : Segment path => (label.1, label.2.getD fallback)
  let label := fun index : Fin count => segment polygon (Fin.cast count_eq index)
  have positionRead (index : Fin count) : read (label index) =
      (row polygon (Fin.cast count_eq index), position polygon (Fin.cast count_eq index)) := by
    have rowRead : (label index).1 = row polygon (Fin.cast count_eq index) :=
      (congrArg Prod.fst (segment_eq polygon (Fin.cast count_eq index))).trans
        (row_eq polygon (Fin.cast count_eq index)).symm
    have chordRead := congrArg (fun option : Option (Fin path.chords.length) => option.getD fallback)
      (position_eq polygon (Fin.cast count_eq index))
    exact congrArg₂ Prod.mk rowRead (chordRead.trans rfl)
  have labels : List.ofFn label = polygon.joinedSegments :=
    (List.OfFn.Basic.ofFn_congr (fun index => segment_eq polygon (Fin.cast count_eq index))).trans
      ((List.OfFn.Basic.ofFn_map_cast polygon.joinedReadings count_eq Prod.fst).trans
        polygon.joinedSegments_eq.symm)
  let block := fun source : Fin cycle.edges.length =>
    List.ofFn fun chord : Fin path.chords.length => (source, some chord)
  have blockRead (source : Fin cycle.edges.length) :
      (block source).map read = List.ofFn fun chord : Fin path.chords.length => (source, chord) :=
    (List.OfFn.Basic.map_ofFn (function := fun chord : Fin path.chords.length => (source, some chord))
      (transform := read)).trans (List.OfFn.Basic.ofFn_congr (fun _chord => rfl))
  have mapped : ∀ sources : List (Fin cycle.edges.length),
      (sources.flatMap block).map read = sources.flatMap
        (fun source => List.ofFn fun chord : Fin path.chords.length => (source, chord)) := by
    intro sources
    induction sources with
    | nil => rfl
    | cons head tail previous =>
        exact (List.Map.map_append read (block head) (tail.flatMap block)).trans
          (congrArg₂ List.append (blockRead head) previous)
  exact (List.OfFn.Basic.ofFn_congr (fun index => (positionRead index).symm)).trans
    ((List.OfFn.Basic.map_ofFn (function := label) (transform := read)).symm.trans
      ((congrArg (List.map read) labels).trans
        ((congrArg (List.map read) polygon.joined_segments_chords).trans
          (mapped (List.ofFn fun source : Fin cycle.edges.length => source)))))

/-- Native positions in the original uniform chord blocks enumerate every saved full-word host once. -/
private theorem native_host_word (source : Fin cycle.edges.length) :
    let extent : (interior + 1) * path.chords.length = words.count :=
      (Nat.mul_comm _ _).trans (common_word_extent (interior := interior) (interior_eq := interior_eq)
        (spatial := spatial) (words := words)).symm
    (List.ofFn (fun chord : Fin path.chords.length =>
      List.ofFn (fun native : Fin (interior + 1) =>
        common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
          source (Fin.cast extent (Code.encode chord native))))).flatten =
      List.ofFn (fun position : Fin words.count =>
        common_edge (count := count) (spatial := spatial) (words := words)
          (fineIdentified := fineIdentified) source position) := by
  intro extent
  let edgeAt := common_edge (count := count) (spatial := spatial) (words := words)
    (fineIdentified := fineIdentified) source
  let fallback := edgeAt ⟨0, words.count_pos⟩
  let read := fun scalar : Nat => if bounded : scalar < words.count then edgeAt ⟨scalar, bounded⟩ else fallback
  have readCode (chord : Fin path.chords.length) (native : Fin (interior + 1)) :
      read ((interior + 1) * chord.val + native.val) = edgeAt (Fin.cast extent (Code.encode chord native)) := by
    have bound : (interior + 1) * chord.val + native.val < words.count :=
      (Code.encode chord native).isLt.trans_eq extent
    exact (dite_eq_left bound).trans rfl
  have readIndex (position : Fin ((interior + 1) * path.chords.length)) :
      read position.val = edgeAt (Fin.cast extent position) :=
    (dite_eq_left (position.isLt.trans_eq extent)).trans rfl
  let codes := List.ofFn fun chord : Fin path.chords.length =>
    List.ofFn fun native : Fin (interior + 1) => (interior + 1) * chord.val + native.val
  have zeroCodes : codes.flatten =
      (List.ofFn (fun chord : Fin path.chords.length =>
        List.ofFn (fun native : Fin (interior + 1) => 0 + (interior + 1) * chord.val + native.val))).flatten := by
    apply congrArg List.flatten
    apply List.OfFn.Basic.ofFn_congr
    intro chord
    apply List.OfFn.Basic.ofFn_congr
    intro native
    exact congrArg (fun scalar : Nat => scalar + native.val)
      (Nat.zero_add ((interior + 1) * chord.val)).symm
  have codesRead : codes.flatten =
      List.ofFn (fun position : Fin ((interior + 1) * path.chords.length) => position.val) :=
    zeroCodes.trans ((List.OfFn.product_codes (interior + 1) path.chords.length 0).trans
      (List.OfFn.Basic.ofFn_congr (fun position => Nat.zero_add position.val)))
  have mapped : (List.ofFn (fun chord : Fin path.chords.length =>
      List.ofFn (fun native : Fin (interior + 1) => edgeAt (Fin.cast extent (Code.encode chord native))))).flatten =
        codes.flatten.map read := by
    have rowRead (chord : Fin path.chords.length) :
        List.ofFn (fun native : Fin (interior + 1) => edgeAt (Fin.cast extent (Code.encode chord native))) =
          (List.ofFn (fun native : Fin (interior + 1) => (interior + 1) * chord.val + native.val)).map read :=
      (List.OfFn.Basic.ofFn_congr (fun native => (readCode chord native).symm)).trans
        (List.OfFn.Basic.map_ofFn
          (function := fun native : Fin (interior + 1) => (interior + 1) * chord.val + native.val)
          (transform := read)).symm
    have rowsRead :
        List.ofFn (fun chord : Fin path.chords.length =>
          List.ofFn (fun native : Fin (interior + 1) => edgeAt (Fin.cast extent (Code.encode chord native)))) =
            codes.map (List.map read) :=
      (List.OfFn.Basic.ofFn_congr rowRead).trans
        (List.OfFn.Basic.map_ofFn
          (function := fun chord : Fin path.chords.length =>
            List.ofFn (fun native : Fin (interior + 1) => (interior + 1) * chord.val + native.val))
          (transform := List.map read)).symm
    exact (congrArg List.flatten rowsRead).trans (List.Flatten.map_flatten read codes).symm
  exact mapped.trans
    ((congrArg (List.map read) (codesRead)).trans
      ((List.OfFn.Basic.map_ofFn
        (function := fun position : Fin ((interior + 1) * path.chords.length) => position.val)
        (transform := read)).trans
          ((List.OfFn.Basic.ofFn_congr readIndex).trans (List.OfFn.Basic.ofFn_cast extent edgeAt))))
/-- A canonical child reads its original source and row-major position in the same saved host bank. -/
private theorem canonical_entry_edge (index : Fin count) (native : Fin (interior + 1)) :
    let extent : (interior + 1) * path.chords.length = words.count :=
      (Nat.mul_comm _ _).trans (common_word_extent (interior := interior) (interior_eq := interior_eq)
        (spatial := spatial) (words := words)).symm
    let entry := entryAtCode polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
      (Code.encode index native)
    common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
        (row polygon entry.parent.index)
        (Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial)) =
      common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
        (row polygon (Fin.cast count_eq index))
        (Fin.cast extent (Code.encode (position polygon (Fin.cast count_eq index)) native)) := by
  intro extent entry
  have readings := entryAtCode_indices polygon count count_eq (interior + 1) interior_eq indexed indexed_eq
    index native
  have parent : entry.parent.index = Fin.cast count_eq index := Fin.ext readings.1
  have coordinate : Fin.cast (FineWords.spatial_count words).symm (entry.spatialIndex spatial) =
      Fin.cast extent (Code.encode (position polygon (Fin.cast count_eq index)) native) := by
    apply Fin.ext
    exact (common_position_val (polygon := polygon) (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words) entry).trans
        ((congrArg₂ (fun original child : Nat => original * (interior + 1) + child)
          (congrArg (fun original => (position polygon original).val) parent) readings.2).trans
            (congrArg (fun product : Nat => product + native.val)
              (Nat.mul_comm (position polygon (Fin.cast count_eq index)).val (interior + 1))))
  exact congrArg₂ (common_edge (count := count) (spatial := spatial) (words := words)
    (fineIdentified := fineIdentified)) (congrArg (row polygon) parent) coordinate

/-- One saved row's mapped outer chain is precisely its complete original child-host word in reverse orientation. -/
private theorem commonLabels_row_word
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded) (positive : 0 < count)
    (labels : Data.Vector (Fin (fineVertices.count + count))
      (IndexedQuadrilaterals.refinedVertexCount count interior))
    (labels_eq : labels = commonLabels polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points words fineIdentified)
    (rows : IndexedQuadrilaterals.CyclicOuterRefinement positive interior) (index : Fin count) :
    let extent : (interior + 1) * path.chords.length = words.count :=
      (Nat.mul_comm _ _).trans (common_word_extent (interior := interior) (interior_eq := interior_eq)
        (spatial := spatial) (words := words)).symm
    let original := IndexedQuadrilaterals.refinedQuadrilateral positive interior index
    (IndexedQuadrilaterals.IndexedQuadrilateral.outerChain original.first original.second
      (IndexedQuadrilaterals.outerMiddleWord interior index)).map (VertexSewing.OrientedEdge.map labels) =
      (List.ofFn (fun native : Fin (interior + 1) =>
        common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
          (row polygon (Fin.cast count_eq index))
          (Fin.cast extent (Code.encode (position polygon (Fin.cast count_eq index)) native)))).reverse.map
        Stokes.OrientedEdge.reverse := by
  intro extent original
  let selected := rows.row index
  have middleLength : selected.middle.length = interior :=
    (congrArg List.length selected.middle_eq).trans (IndexedQuadrilaterals.outerMiddleWord_length interior index)
  let localFan := fun fan : Fin (interior + 1) => Fin.cast (congrArg Nat.succ middleLength).symm fan
  have faceRead (fan : Fin (interior + 1)) :
      rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩) =
        IndexedQuadrilaterals.IndexedQuadrilateral.outerFaces original.first original.second original.third
          selected.middle (localFan fan) := by
    have same : Fin.cast selected.faceCount.symm fan.castSucc = (localFan fan).castSucc := Fin.ext rfl
    exact (rows.mesh_encoded_face index fan.castSucc).trans
      ((congrArg selected.patch.1 same).trans (selected.patch.2.property.1 (localFan fan)))
  have actualWord : List.ofFn (fun fan : Fin (interior + 1) =>
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0) =
        IndexedQuadrilaterals.IndexedQuadrilateral.outerChain original.first original.second
          (IndexedQuadrilaterals.outerMiddleWord interior index) :=
    (List.OfFn.Basic.ofFn_congr (fun fan => congrArg (fun triangle => triangle.edge 0) (faceRead fan))).trans
      ((List.OfFn.Basic.ofFn_cast (congrArg Nat.succ middleLength).symm
        (fun face => (IndexedQuadrilaterals.IndexedQuadrilateral.outerFaces original.first original.second
          original.third selected.middle face).edge 0)).trans
          ((IndexedQuadrilaterals.IndexedQuadrilateral.outerFaces_outer_word original.first original.second
            original.third selected.middle).trans
              (congrArg (IndexedQuadrilaterals.IndexedQuadrilateral.outerChain original.first original.second)
                selected.middle_eq)))
  let canonical := fun native : Fin (interior + 1) =>
    common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
      (row polygon (Fin.cast count_eq index))
      (Fin.cast extent (Code.encode (position polygon (Fin.cast count_eq index)) native))
  have fanMap (fan : Fin (interior + 1)) :
      VertexSewing.OrientedEdge.map labels
          ((rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0) =
        (canonical fan.rev).reverse := by
    let native : Fin (interior + 1) := ⟨interior - fan.val, by have bound := fan.isLt; omega0⟩
    have complementary : native = fan.rev := by
      apply Fin.ext
      have bound := fan.isLt
      change interior - fan.val = interior + 1 - (fan.val + 1)
      omega0
    exact (commonLabels_fan_side polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      words fineIdentified retains embedded positive labels labels_eq rows index fan).trans
        (congrArg Stokes.OrientedEdge.reverse
          ((canonical_entry_edge polygon count count_eq interior interior_eq indexed indexed_eq spatial words
            fineIdentified index native).trans (congrArg canonical complementary)))
  have reversed : (List.ofFn canonical).reverse.map Stokes.OrientedEdge.reverse =
      List.ofFn (fun fan : Fin (interior + 1) => (canonical fan.rev).reverse) :=
    (congrArg (List.map Stokes.OrientedEdge.reverse) (List.OfFn.reverse_ofFn canonical)).trans
      (List.OfFn.Basic.map_ofFn (function := fun fan : Fin (interior + 1) => canonical fan.rev)
        (transform := Stokes.OrientedEdge.reverse))
  exact (congrArg (List.map (VertexSewing.OrientedEdge.map labels)) actualWord.symm).trans
    ((List.OfFn.Basic.map_ofFn (function := fun fan : Fin (interior + 1) =>
      (rows.mesh.faces (Fin.Family.encode count (fun _ => interior + 2) ⟨index, fan.castSucc⟩)).edge 0)
      (transform := VertexSewing.OrientedEdge.map labels)).trans
        ((List.OfFn.Basic.ofFn_congr fanMap).trans reversed.symm))
/-- Forward joined-row and native-child order is exactly the full original per-source host order. -/
private theorem forward_host_word :
    let extent : (interior + 1) * path.chords.length = words.count :=
      (Nat.mul_comm _ _).trans (common_word_extent (interior := interior) (interior_eq := interior_eq)
        (spatial := spatial) (words := words)).symm
    (List.ofFn (fun index : Fin count =>
      List.ofFn (fun native : Fin (interior + 1) =>
        common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
          (row polygon (Fin.cast count_eq index))
          (Fin.cast extent (Code.encode (position polygon (Fin.cast count_eq index)) native))))).flatten =
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun position : Fin words.count =>
          common_edge (count := count) (spatial := spatial) (words := words)
            (fineIdentified := fineIdentified) source position))).flatten := by
  intro extent
  let positions := fun index : Fin count =>
    (row polygon (Fin.cast count_eq index), position polygon (Fin.cast count_eq index))
  let block := fun original : Fin cycle.edges.length × Fin path.chords.length =>
    List.ofFn (fun native : Fin (interior + 1) =>
      common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
        original.1 (Fin.cast extent (Code.encode original.2 native)))
  let chords := fun source : Fin cycle.edges.length =>
    List.ofFn fun chord : Fin path.chords.length => (source, chord)
  let hosts := fun source : Fin cycle.edges.length =>
    List.ofFn fun position : Fin words.count =>
      common_edge (count := count) (spatial := spatial) (words := words)
        (fineIdentified := fineIdentified) source position
  let sources := List.ofFn fun source : Fin cycle.edges.length => source
  have first : (List.ofFn (fun index : Fin count => block (positions index))).flatten =
      (List.ofFn positions).flatMap block :=
    (congrArg List.flatten (List.OfFn.Basic.map_ofFn (function := positions) (transform := block)).symm).trans
      (List.Flatten.flatMap_eq (List.ofFn positions) block).symm
  have single (source : Fin cycle.edges.length) : (chords source).flatMap block = hosts source :=
    (List.Flatten.flatMap_eq (chords source) block).trans
      ((congrArg List.flatten (List.OfFn.Basic.map_ofFn
        (function := fun chord : Fin path.chords.length => (source, chord)) (transform := block))).trans
          (native_host_word (count := count) (interior := interior) (interior_eq := interior_eq)
            (spatial := spatial) (words := words) (fineIdentified := fineIdentified) source))
  exact first.trans
    ((congrArg (fun entries => entries.flatMap block)
      (joined_row_positions (polygon := polygon) (count := count) (count_eq := count_eq))).trans
        ((List.Flatten.flatMap_assoc_direct chords block sources).trans
          ((List.Flatten.flatMap_congr_direct (fun source => (chords source).flatMap block) hosts sources
            (fun source _member => single source)).trans
              ((List.Flatten.flatMap_eq sources hosts).trans
                (congrArg List.flatten (List.OfFn.Basic.map_ofFn
                  (function := fun source : Fin cycle.edges.length => source) (transform := hosts)))))))

/-- The same mapped cap residual is the complete reversed original fine-host word, including every source block.

The supplied label table and rows are the actual retained values. The
proof reads each saved fan side, the original joined source/chord order,
and every native child in the same FineWords host bank. Its conclusion
preserves ordered occurrences and the original opposite orientation;
cyclic closure is used only for the last endpoint label, never as a
replacement for source or interval coverage.
-/
public theorem commonLabels_outer_word
    (retains : CellMeshes.Refinement.Retains refined fine)
    (embedded : polygon.Embedded) (positive : 0 < count)
    (labels : Data.Vector (Fin (fineVertices.count + count))
      (IndexedQuadrilaterals.refinedVertexCount count interior))
    (labels_eq : labels = commonLabels polygon count count_eq interior interior_eq indexed indexed_eq
      spatial points words fineIdentified)
    (rows : IndexedQuadrilaterals.CyclicOuterRefinement positive interior)
    (outerEdges : List (Stokes.OrientedEdge (IndexedQuadrilaterals.refinedVertexCount count interior)))
    (outer_eq : outerEdges = IndexedQuadrilaterals.refinedOuterBoundary positive interior) :
    outerEdges.map (VertexSewing.OrientedEdge.map labels) =
      (List.ofFn (fun source : Fin cycle.edges.length =>
        List.ofFn (fun position : Fin words.count =>
          let selected := words.get source
          let host := selected.hosts.get (Fin.cast selected.hosts_count.symm position)
          VertexSewing.OrientedEdge.map
            (fun localPoint => Fin.castAdd count
              (fineIdentified.cellMap (boundary.occurrence selected.source.position).face localPoint))
            host.edge))).flatten.reverse.map Stokes.OrientedEdge.reverse := by
  let extent : (interior + 1) * path.chords.length = words.count :=
    (Nat.mul_comm _ _).trans (common_word_extent (interior := interior) (interior_eq := interior_eq)
      (spatial := spatial) (words := words)).symm
  let nativeWord := fun index : Fin count =>
    List.ofFn (fun native : Fin (interior + 1) =>
      common_edge (count := count) (spatial := spatial) (words := words) (fineIdentified := fineIdentified)
        (row polygon (Fin.cast count_eq index))
        (Fin.cast extent (Code.encode (position polygon (Fin.cast count_eq index)) native)))
  let chain := fun index : Fin count =>
    let original := IndexedQuadrilaterals.refinedQuadrilateral positive interior index
    IndexedQuadrilaterals.IndexedQuadrilateral.outerChain original.first original.second
      (IndexedQuadrilaterals.outerMiddleWord interior index)
  let mapLabels := VertexSewing.OrientedEdge.map labels
  let indices := List.ofFn fun index : Fin count => index
  have rowRead (index : Fin count) : (chain index).map mapLabels =
      (nativeWord index).reverse.map Stokes.OrientedEdge.reverse :=
    commonLabels_row_word polygon count count_eq interior interior_eq indexed indexed_eq spatial points
      words fineIdentified retains embedded positive labels labels_eq rows index
  have across : ∀ selected : List (Fin count),
      (selected.flatMap chain).map mapLabels =
        (selected.flatMap (fun index => (nativeWord index).reverse)).map Stokes.OrientedEdge.reverse := by
    intro selected
    induction selected with
    | nil => rfl
    | cons head tail previous =>
        exact (List.Map.map_append mapLabels (chain head) (tail.flatMap chain)).trans
          ((congrArg₂ List.append (rowRead head) previous).trans
            (List.Map.map_append Stokes.OrientedEdge.reverse (nativeWord head).reverse
              (tail.flatMap (fun index => (nativeWord index).reverse))).symm)
  have rowOrder : indices.flatMap nativeWord = (List.ofFn nativeWord).flatten :=
    (List.Flatten.flatMap_eq indices nativeWord).trans
      (congrArg List.flatten (List.OfFn.Basic.map_ofFn
        (function := fun index : Fin count => index) (transform := nativeWord)))
  have allHosts := forward_host_word (polygon := polygon) (count := count) (count_eq := count_eq)
    (interior := interior) (interior_eq := interior_eq) (spatial := spatial) (words := words)
    (fineIdentified := fineIdentified)
  exact (congrArg (List.map mapLabels) outer_eq).trans
    ((across indices.reverse).trans
      ((congrArg (List.map Stokes.OrientedEdge.reverse)
        (List.Reverse.reverse_flatMap nativeWord indices).symm).trans
          (congrArg (fun entries => entries.reverse.map Stokes.OrientedEdge.reverse)
            (rowOrder.trans allHosts))))

end OuterSubdivision.NewOuterPoints

end ParameterPath.Polygon.BoundaryCurve

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
