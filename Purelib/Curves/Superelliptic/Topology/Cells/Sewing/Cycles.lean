module

public import Purelib.Curves.Superelliptic.Topology.Cells.Sewing.Genus
import Purelib.Topology.Surface.Sewing.ChordCycleBank
import Purelib.Topology.Surface.Sewing.CutCycleChains
import Purelib.Topology.Surface.Chord.SourceBanks
import Purelib.Curves.Superelliptic.Topology.Profile
import Purelib.Curves.Superelliptic.Topology.Cells.Sewing
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Cut.Patch
import Purelib.Topology.Surface.Cut.BoundaryWord
public import Purelib.Topology.Surface.Sewing.SewnPrimitivePaths
public import Purelib.Topology.Surface.Sewing.CutIntersection
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Word.NormalForm
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Chain.PathBoundary
public import Purelib.LinearAlgebra.Alternating.NormalForm.Intersection
import Purelib.LinearAlgebra.Alternating.Reduction.CycleRows
import Purelib.LinearAlgebra.Alternating.Handle.Basic
import Purelib.LinearAlgebra.Matrix.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Nodup
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts

/-!
# Actual cut-cycle chains of the retained superelliptic normal form

The original chord bank retains both signed occurrences and their complete
walks. Their stems, based component walks and original triangle owners are
cached before applying the same saved normal-form cycle rows. The genus
identity indexes the oriented handle family; it does not replace its paths
or its signed cut-chord crossing calculation.
-/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles.Sewing.Normalization

open Purelib
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.List
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply vector_ext)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Chord
open Purelib.Topology.Surface.Sewing (ChordCycleBank)
open Purelib.Topology.Surface.Sewing.ChordCycleBank (ChordCoordinate)
open Purelib.Topology.Surface.Sewing.CutCycleChains (ClosedCutCycle CutCycleChain)
open Purelib.Topology.Surface.Sewing.SewnPrimitivePaths.SewnPrimitiveFaces (PathSources)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Topology.Surface.Sewing.VertexSewing
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord (pairedLetters)
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord.IntegralPairing (wordSignature)
open Purelib.LinearAlgebra (Matrix)
open Purelib.LinearAlgebra.Alternating

variable {sheets : Nat} {curve : Curve sheets} {prepared : curve.CellPreparation}
  {pairs : prepared.TrianglePairs} {triangles : pairs.Triangles} {sewn : triangles.Sewing}

/-- Transport the same supplied stem's endpoint while retaining its literal cut-edge cache. -/
private def coordinateStem {source target : Nat} {labels : Fin source → Fin target}
    {anchor original : Fin source} (path : CutPath.Projected labels anchor original)
    (finish : Fin source) (same : finish = original) :
    {moved : CutPath.Projected labels anchor finish // moved.cutEdges = path.cutEdges} := by
  cases same
  exact ⟨path, rfl⟩

public section

/-- Read an original pivot at its genus index using the saved exact handle count.

The original pivot order is retained. The finite cast changes only its
bound; no pivot search, word normalization or branch ordering is repeated.
-/
@[expose] def pivot (normalized : sewn.Normalization) (index : Fin curve.genusCertificate.genus) :
    Fin normalized.word.alphabet.count × Fin normalized.word.alphabet.count :=
  let actual := Fin.cast normalized.handles_eq_genus.symm index
  normalized.normal.pivots[actual.val]'actual.isLt

/-- A genus-indexed pivot is an actual occurrence in the saved pivot list. -/
theorem pivot_mem (normalized : sewn.Normalization) (index : Fin curve.genusCertificate.genus) :
    normalized.pivot index ∈ normalized.normal.pivots := List.getElem_mem _

/-- Distinct genus positions retain distinct original pivots. -/
theorem pivot_injective (normalized : sewn.Normalization) : Function.Injective normalized.pivot := by
  intro first last same
  apply Fin.ext
  exact Data.List.Nodup.getElem_index_injective normalized.normal.normal.pivots_nodup
    (Fin.cast normalized.handles_eq_genus.symm first).isLt
    (Fin.cast normalized.handles_eq_genus.symm last).isLt same

section

attribute [local irreducible]
  CellPreparation.triangleVertexCount
  CellPreparation.triangleCount
  TrianglePairs.Triangles.get
  Sewing
  Sewing.forest
  Sewing.polygon
  Sewing.pairing
  Normalization
  Normalization.word
  Normalization.integral
  Normalization.normal
  BoundaryWord.ProjectedEdgePairing.boundaryWord
  pairedLetters
  wordSignature
  DependentVector.get
  Data.Vector.get
  OrientedEdge.map
  ChordCycleBank.ChordCoordinate.cycle
  ChordCycleBank.ChordCoordinate.stem
  ClosedCutCycle.basedWalk

set_option genInjectivity false in
/-- The original chord bank with its exact anchor, cached stems, actual source owners and based component walks.

All fields use the same retained bank. Signed occurrence prefixes remain
in its chord coordinates; the source banks retain ordered original
triangle occurrences. The based walks use those actual stems in both
orientations around the same component cycle.
-/
structure CycleGeometry (normalized : sewn.Normalization) : Type 1 where
  /-- Original chord coordinates and component paths. -/
  bank : ChordCycleBank normalized.word
  /-- Exact identity of the retained component bank's anchor with the original cut anchor. -/
  bank_anchor : bank.anchor = sewn.polygon.patch.cut.anchor
  /-- Cached projected stems from the cut anchor to each retained component cycle. -/
  stems : DependentVector (fun index : Fin normalized.word.alphabet.count =>
    {path : CutPath.Projected sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.anchor
      (bank.cycles index).start //
      path.cutEdges = ((bank.coordinates index).stem sewn.polygon.patch.cut.closed).cutEdges})
  /-- Original ordered source occurrences for each cached stem. -/
  stemSourceBank : DependentVector (fun index : Fin normalized.word.alphabet.count =>
    PathSources sewn.polygon.patch.cut (stems.get index).val.cutEdges)
  /-- Original triangle source occurrences for each retained component cycle. -/
  sourceBank : DependentVector (fun index : Fin normalized.word.alphabet.count =>
    PathSources sewn.polygon.patch.cut (bank.cycles index).path.cutEdges)
  /-- Cached closed based walks paired with their concatenated source occurrences. -/
  walks : Data.Vector
    ({edges : List (OrientedEdge prepared.triangleVertexCount) //
      PathEndpoints OrientedEdge.start OrientedEdge.finish edges
        (sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.anchor)
        (sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.anchor)} ×
      List (SourceEdge prepared.triangleCount)) normalized.word.alphabet.count
  /-- Exact walk and source-list identities for each cached based component walk. -/
  walks_eq : ∀ index,
    (walks index).1.val = ((bank.cycles index).basedWalk (stems.get index).val).val ∧
    (walks index).2 = ((stemSourceBank.get index).sources ++ (sourceBank.get index).sources) ++
      (stemSourceBank.get index).sources.reverse.map SourceEdge.reverse

end

namespace CycleGeometry

variable {normalized : sewn.Normalization}

/-- Read a cached actual stem from the cut anchor to the retained cycle. -/
@[expose] def stem (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :=
  (geometry.stems.get index).val

/-- The saved stem is the original coordinate's exact positive-occurrence prefix. -/
theorem stem_edges_eq (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :
    (geometry.stem index).cutEdges =
      ((geometry.bank.coordinates index).stem sewn.polygon.patch.cut.closed).cutEdges :=
  (geometry.stems.get index).property

/-- Every retained stem occurrence is a positive occurrence of the same cut boundary. -/
theorem stem_positive (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count)
    (edge : OrientedEdge sewn.polygon.patch.cut.count) (member : edge ∈ (geometry.stem index).cutEdges) :
    edge ∈ sewn.polygon.patch.cut.boundary :=
  (geometry.bank.coordinates index).stem_positive sewn.polygon.patch.cut.closed edge
    ((congrArg (fun edges => edge ∈ edges) (geometry.stem_edges_eq index)).mp member)

/-- Read the original ordered source occurrences of the same saved stem. -/
@[expose] def stemSources (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :=
  geometry.stemSourceBank.get index

/-- Read the actual original triangle occurrences of a retained component cycle. -/
@[expose] def sources (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :=
  geometry.sourceBank.get index

/-- Read the same cached closed based component walk. -/
@[expose] def based (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :=
  (geometry.walks index).1

/-- Read cached source occurrences for the complete stem, cycle and reversed stem traversal. -/
@[expose] def basedSources (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :=
  (geometry.walks index).2

/-- The based walk retains the actual stem, original cycle and reversed stem in that order. -/
theorem based_eq (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :
    (geometry.based index).val = ((geometry.stem index).surfaceEdges ++
      (geometry.bank.cycles index).path.surfaceEdges) ++ CutPath.reverse (geometry.stem index).surfaceEdges :=
  (geometry.walks_eq index).1.trans ((geometry.bank.cycles index).basedWalk_eq (geometry.stem index))

/-- The based source list reuses both original caches, reversing only the same stem source occurrences. -/
theorem based_sources_eq (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :
    geometry.basedSources index = ((geometry.stemSources index).sources ++ (geometry.sources index).sources) ++
      (geometry.stemSources index).sources.reverse.map SourceEdge.reverse :=
  (geometry.walks_eq index).2

/-- The complete based cut-edge word is supported on the same original boundary. -/
theorem based_supported (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :
    CutPath.Supported sewn.polygon.patch.cut.boundary
      (((geometry.stem index).cutEdges ++ (geometry.bank.cycles index).path.cutEdges) ++
        CutPath.reverse (geometry.stem index).cutEdges) :=
  CutPath.supported_append
    (CutPath.supported_append (fun edge member => Or.inl (geometry.stem_positive index edge member))
      (fun edge member => Or.inl (SourceBanks.cycle_positive geometry.bank index edge member)))
    (CutPath.supported_reverse (fun edge member => Or.inl (geometry.stem_positive index edge member)))

/-- All three ordered source parts project to the same retained based surface walk.

The forward and backward stems share the original face indices. The last
part reverses their order and swaps their two corners; it does not select
new boundary owners or identify unrelated projected endpoints.
-/
theorem based_sources_project (geometry : normalized.CycleGeometry) (index : Fin normalized.word.alphabet.count) :
    (geometry.basedSources index).map (fun source => source.project (fun face => (triangles.get face).val)) =
      (geometry.based index).val := by
  have stemEq :
      (geometry.stemSources index).sources.map (fun source => source.project (fun face => (triangles.get face).val)) =
        (geometry.stem index).surfaceEdges :=
    (geometry.stemSources index).sources_project.trans (geometry.stem index).projection_eq.symm
  have cycleEq :
      (geometry.sources index).sources.map (fun source => source.project (fun face => (triangles.get face).val)) =
        (geometry.bank.cycles index).path.surfaceEdges :=
    (geometry.sources index).sources_project.trans (geometry.bank.cycles index).path.projection_eq.symm
  have projected := SourceEdge.project_based (fun face : Fin prepared.triangleCount => (triangles.get face).val)
    (geometry.stemSources index).sources (geometry.sources index).sources
    (geometry.stem index).surfaceEdges (geometry.bank.cycles index).path.surfaceEdges stemEq cycleEq
  exact (congrArg (List.map (fun source : SourceEdge prepared.triangleCount =>
    source.project (fun face : Fin prepared.triangleCount => (triangles.get face).val)))
      (geometry.based_sources_eq index)).trans (projected.trans (geometry.based_eq index).symm)

end CycleGeometry

set_option cleanup.letToHave false in
/-- Cache actual chord occurrences, stems, source owners and based component walks before primitive sampling. -/
def prepareCycleGeometry (normalized : sewn.Normalization) : normalized.CycleGeometry :=
  let word := normalized.word
  let cut := sewn.polygon.patch.cut
  let count := word.alphabet.count
  let faceCount := prepared.triangleCount
  let bank := ChordCycleBank.build word cut.closed
  have anchorEq : bank.anchor = cut.anchor := ChordCycleBank.build_anchor word cut.closed
  let stems := DependentVector.ofFn (size := count) fun index : Fin count =>
    coordinateStem ((bank.coordinates index).stem cut.closed) (bank.cycles index).start
      (congrArg ClosedCutCycle.start
        ((bank.cycles_eq index).trans (congrArg (bank.coordinates index).cycle anchorEq)))
  let stemSources := DependentVector.ofFn (size := count) fun index : Fin count =>
    PathSources.build (faceCount := faceCount) cut (stems.get index).val.cutEdges (fun edge member => Or.inl
      ((bank.coordinates index).stem_positive cut.closed edge
        ((congrArg (fun edges => edge ∈ edges) (stems.get index).property).mp member)))
  let sources := DependentVector.ofFn (size := count) fun index : Fin count =>
    SourceBanks.sourceBank (faceCount := faceCount) cut bank index
  let walks := vectorOfFn (n := count) fun index : Fin count =>
    let stem := (stems.get index).val
    let stemOwners := stemSources.get index
    let cycleOwners := sources.get index
    ((bank.cycles index).basedWalk stem,
      (stemOwners.sources ++ cycleOwners.sources) ++ stemOwners.sources.reverse.map SourceEdge.reverse)
  ⟨bank, anchorEq, stems, stemSources, sources, walks, fun index =>
    ⟨congrArg Subtype.val (congrArg Prod.fst (vectorOfFn_apply _ index)),
      congrArg Prod.snd (vectorOfFn_apply _ index)⟩⟩

/-- Read the saved normal reduction's integral cycle-row matrix over `normalized.word`. -/
@[expose] def cycleRows (normalized : sewn.Normalization) :
    Matrix.IntegralMatrix normalized.word.alphabet.count :=
  normalized.normal.normal.reduction.cycleRows

section

attribute [local irreducible]
  CellPreparation.triangleVertexCount
  CellPreparation.triangleCount
  TrianglePairs.Triangles.get
  Sewing
  Sewing.forest
  Sewing.polygon
  Sewing.pairing
  Normalization
  Normalization.word
  Normalization.integral
  Normalization.normal
  BoundaryWord.ProjectedEdgePairing.boundaryWord
  pairedLetters
  wordSignature
  DependentVector.get
  Data.Vector.get
  OrientedEdge.map
  Reduction.cycleRows
  CutCycleChain.negate
  pivot
  cycleRows

set_option genInjectivity false in
/-- Actual cycle-row chains and their genus-indexed oriented handles on one retained chord geometry.

The matrix is computed once from the saved reduction, then every row and
handle reuses that same matrix and original component bank. The first
handle is minus the last pivot row; the second is the first pivot row.
-/
structure Cycles (normalized : sewn.Normalization) : Type 1 where
  /-- Fixed original chord geometry shared by all cycle rows and handles. -/
  geometry : normalized.CycleGeometry
  /-- Integral cycle-row matrix retained once before cycle callbacks. -/
  weights : Matrix.IntegralMatrix normalized.word.alphabet.count
  /-- Exact identity of the retained matrix with the saved normal reduction's cycle matrix. -/
  weights_eq : weights = normalized.cycleRows
  /-- Cached integer combinations of the component paths for each alphabet row. -/
  rows : Data.Vector
    (CutCycleChain sewn.polygon.patch.cut.vertexLabels
      (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels)))
    normalized.word.alphabet.count
  /-- Each cached row has the same actual components and retained weights. -/
  rows_eq : ∀ row, rows row = ⟨normalized.word.alphabet.count, geometry.bank.cycles, weights row⟩
  /-- Genus-indexed pairs of oriented handle chains. -/
  handles : Data.Vector
    (CutCycleChain sewn.polygon.patch.cut.vertexLabels
      (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels)) ×
     CutCycleChain sewn.polygon.patch.cut.vertexLabels
      (sewn.polygon.patch.cut.boundary.map (OrientedEdge.map sewn.polygon.patch.cut.vertexLabels)))
    curve.genusCertificate.genus
  /-- Exact identity of each oriented handle pair from the pivoted row chains. -/
  handles_eq : ∀ index, handles index =
    ⟨(rows (normalized.pivot index).2).negate, rows (normalized.pivot index).1⟩

end

namespace Cycles

section

variable {normalized : sewn.Normalization}

/-- Read an actual cached integer combination of the same component paths. -/
@[expose] def row (cycles : normalized.Cycles) (index : Fin normalized.word.alphabet.count) :=
  cycles.rows index

/-- Each cached row has the same actual components and retained weights. -/
theorem row_eq (cycles : normalized.Cycles) (index : Fin normalized.word.alphabet.count) :
    cycles.row index = ⟨normalized.word.alphabet.count, cycles.geometry.bank.cycles, cycles.weights index⟩ :=
  cycles.rows_eq index

/-- Each cached row retains the original alphabet count. -/
theorem row_count (cycles : normalized.Cycles) (index : Fin normalized.word.alphabet.count) :
    (cycles.row index).count = normalized.word.alphabet.count :=
  congrArg CutCycleChain.count (cycles.row_eq index)

/-- Read the cached first oriented handle chain. -/
@[expose] def first (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :=
  (cycles.handles index).1

/-- Read the cached second oriented handle chain. -/
@[expose] def last (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :=
  (cycles.handles index).2

/-- The first handle is the original negative last pivot row. -/
theorem first_eq (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    cycles.first index = (cycles.row (normalized.pivot index).2).negate :=
  congrArg Prod.fst (cycles.handles_eq index)

/-- The second handle is the original first pivot row. -/
theorem last_eq (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    cycles.last index = cycles.row (normalized.pivot index).1 :=
  congrArg Prod.snd (cycles.handles_eq index)

/-- The cached first handle retains the original alphabet count. -/
theorem first_count (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    (cycles.first index).count = normalized.word.alphabet.count :=
  (congrArg CutCycleChain.count (cycles.first_eq index)).trans (cycles.row_count (normalized.pivot index).2)

/-- The cached second handle retains the original alphabet count. -/
theorem last_count (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    (cycles.last index).count = normalized.word.alphabet.count :=
  (congrArg CutCycleChain.count (cycles.last_eq index)).trans (cycles.row_count (normalized.pivot index).1)

/-- Read the same first chain's saved weights with their proved original alphabet bound.

This exact equality transport retains the stored vector. It neither copies
its entries nor reconstructs the original chain or matrix.
-/
@[expose] def firstWeights (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    Data.Vector Int normalized.word.alphabet.count :=
  (congrArg (Data.Vector Int) (cycles.first_count index)).mp (cycles.first index).weights

/-- Read the same second chain's saved weights with their proved original alphabet bound. -/
@[expose] def lastWeights (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    Data.Vector Int normalized.word.alphabet.count :=
  (congrArg (Data.Vector Int) (cycles.last_count index)).mp (cycles.last index).weights

/-- The first chain's reindexed saved weights are the original oriented first handle weights. -/
theorem first_weights (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    cycles.firstWeights index = normalized.normal.normal.firstWeights (normalized.pivot index) := by
  have saved := (cycles.first_eq index).trans
    (congrArg CutCycleChain.negate (cycles.row_eq (normalized.pivot index).2))
  have read := CutCycleChain.weights_transport_eq _ _ saved (cycles.first_count index) rfl
  change cycles.firstWeights index =
    vectorOfFn (fun column => -cycles.weights (normalized.pivot index).2 column) at read
  apply read.trans
  apply vector_ext
  intro column
  exact ((vectorOfFn_apply _ column).trans
    (congrArg (fun weight : Int => -weight)
      (congrArg (fun matrix => matrix (normalized.pivot index).2 column) cycles.weights_eq))).trans
        (vectorOfFn_apply _ column).symm

/-- The second chain's reindexed saved weights are the original oriented second handle weights. -/
theorem last_weights (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus) :
    cycles.lastWeights index = normalized.normal.normal.lastWeights (normalized.pivot index) := by
  have saved := (cycles.last_eq index).trans (cycles.row_eq (normalized.pivot index).1)
  have read := CutCycleChain.weights_transport_eq _ _ saved (cycles.last_count index) rfl
  change cycles.lastWeights index = cycles.weights (normalized.pivot index).1 at read
  exact read.trans (congrArg (fun matrix => matrix (normalized.pivot index).1) cycles.weights_eq)

/-- Each actual first handle chain has zero surface vertex boundary. -/
theorem first_closed (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus)
    (vertex : Fin prepared.triangleVertexCount) : (cycles.first index).boundary vertex = 0 :=
  (cycles.first index).boundary_zero vertex

/-- Each actual second handle chain has zero surface vertex boundary. -/
theorem last_closed (cycles : normalized.Cycles) (index : Fin curve.genusCertificate.genus)
    (vertex : Fin prepared.triangleVertexCount) : (cycles.last index).boundary vertex = 0 :=
  (cycles.last index).boundary_zero vertex

/-- The signed crossings of any two actual first handle chains vanish. -/
theorem first_first_intersection (cycles : normalized.Cycles) (first last : Fin curve.genusCertificate.genus) :
    cycles.geometry.bank.intersection (cycles.firstWeights first) (cycles.firstWeights last) = 0 := by
  exact (congrArg₂ cycles.geometry.bank.intersection
    (cycles.first_weights first) (cycles.first_weights last)).trans
      ((ChordCycleBank.intersection_eq_pairing cycles.geometry.bank normalized.integral
        (normalized.normal.normal.firstWeights (normalized.pivot first))
        (normalized.normal.normal.firstWeights (normalized.pivot last))).trans
          (normalized.normal.normal.first_first _ _ (normalized.pivot_mem first) (normalized.pivot_mem last)))

/-- The signed crossings of any two actual second handle chains vanish. -/
theorem last_last_intersection (cycles : normalized.Cycles) (first last : Fin curve.genusCertificate.genus) :
    cycles.geometry.bank.intersection (cycles.lastWeights first) (cycles.lastWeights last) = 0 := by
  exact (congrArg₂ cycles.geometry.bank.intersection
    (cycles.last_weights first) (cycles.last_weights last)).trans
      ((ChordCycleBank.intersection_eq_pairing cycles.geometry.bank normalized.integral
        (normalized.normal.normal.lastWeights (normalized.pivot first))
        (normalized.normal.normal.lastWeights (normalized.pivot last))).trans
          (normalized.normal.normal.last_last _ _ (normalized.pivot_mem first) (normalized.pivot_mem last)))

/-- The actual first/second crossing table is the genus-indexed identity. -/
theorem first_last_intersection (cycles : normalized.Cycles) (first last : Fin curve.genusCertificate.genus) :
    cycles.geometry.bank.intersection (cycles.firstWeights first) (cycles.lastWeights last) =
      if first = last then 1 else 0 := by
  have crossed := (congrArg₂ cycles.geometry.bank.intersection
    (cycles.first_weights first) (cycles.last_weights last)).trans
      ((ChordCycleBank.intersection_eq_pairing cycles.geometry.bank normalized.integral
        (normalized.normal.normal.firstWeights (normalized.pivot first))
        (normalized.normal.normal.lastWeights (normalized.pivot last))).trans
          (normalized.normal.normal.first_last _ _ (normalized.pivot_mem first) (normalized.pivot_mem last)))
  by_cases same : first = last
  · cases same
    exact (crossed.trans (ite_eq_left rfl)).trans (ite_eq_left rfl).symm
  · exact (crossed.trans (ite_eq_right (fun equal => same (normalized.pivot_injective equal)))).trans
      (ite_eq_right same).symm

end

end Cycles

section

attribute [local irreducible]
  CellPreparation.triangleVertexCount
  CellPreparation.triangleCount
  TrianglePairs.Triangles.get
  Sewing
  Sewing.forest
  Sewing.polygon
  Sewing.pairing
  Normalization
  Normalization.word
  Normalization.integral
  Normalization.normal
  BoundaryWord.ProjectedEdgePairing.boundaryWord
  pairedLetters
  wordSignature
  DependentVector.get
  Data.Vector.get
  OrientedEdge.map
  Reduction.cycleRows
  CutCycleChain.negate
  pivot
  cycleRows

set_option cleanup.letToHave false in
/-- Construct the actual genus-sized oriented cycle family from the same saved normal form.

Chord geometry is prepared once. The original cycle-row matrix is bound
once before either row or handle callback, and all chains share the same
actual component paths. No primitive values or topology certificates are
requested and no normal form, word or integral signature is rebuilt.
-/
def prepareCycles (normalized : sewn.Normalization) : normalized.Cycles :=
  let geometry := normalized.prepareCycleGeometry
  let count := normalized.word.alphabet.count
  let genus := curve.genusCertificate.genus
  let weights := normalized.cycleRows
  let rows := vectorOfFn (n := count) fun index : Fin count =>
    (⟨count, geometry.bank.cycles, weights index⟩ : CutCycleChain _ _)
  let handles := vectorOfFn (n := genus) fun index : Fin genus =>
    let pair := normalized.pivot index
    ((rows pair.2).negate, rows pair.1)
  ⟨geometry, weights, rfl, rows, vectorOfFn_apply _, handles, vectorOfFn_apply _⟩

end

end

end Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles.Sewing.Normalization

public section

namespace Purelib.Curves.Superelliptic

/-- The actual curve sewing, its same saved normalization and the complete retained cycle preparation.

This exact tuple retains the original component, triangle, polygon, word
and cycle owners. It supplies no alternate surface or primitive samples.
-/
@[expose] def Curve.CyclePreparation {sheets : Nat} (curve : Curve sheets) : Type 2 :=
  (saved : curve.SewnCells) × (normal : saved.sewing.Normalization) × normal.Cycles

/-- Prepare the actual cut-cycle handles directly from the curve, retaining each original stage once. -/
def Curve.prepareCycles {sheets : Nat} (curve : Curve sheets) : curve.CyclePreparation :=
  let saved := curve.prepareSewing
  let normal := saved.sewing.normalize
  let cycles := normal.prepareCycles
  ⟨saved, normal, cycles⟩

namespace Curve.CyclePreparation

variable {sheets : Nat} {curve : Curve sheets}

/-- Read the same original sewn cell and triangle banks. -/
@[expose] def saved (prepared : curve.CyclePreparation) : curve.SewnCells := prepared.1

/-- Read the same retained original cyclic word, integral pairing and normal trace. -/
@[expose] def normal (prepared : curve.CyclePreparation) : prepared.saved.sewing.Normalization := prepared.2.1

/-- Read the original cycle geometry, rows and oriented handles on that same normalization. -/
@[expose] def cycles (prepared : curve.CyclePreparation) : prepared.normal.Cycles := prepared.2.2

end Curve.CyclePreparation

end Purelib.Curves.Superelliptic

end
