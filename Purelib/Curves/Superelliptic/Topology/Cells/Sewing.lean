module

public import Purelib.Curves.Superelliptic.Topology.Cells.Triangles
import Purelib.Topology.Surface.Cut.BoundaryPairs
public import Purelib.Topology.Surface.Word.PairedWord
import Purelib.Topology.Mesh.EdgeCancellation.Boundary
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Surface.Sewing.SewingForest
import Purelib.Topology.Surface.Sewing.SewingConnected
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Topology.Surface.Word.ProjectedEdgePairs
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Topology.Surface.Word.NormalForm
import Purelib.Data.List.Map
import Purelib.Data.List.Membership

/-!
# One cut polygon from the actual closed component triangle bank

The original finite sewing procedure retains every stored triangle once.
Its sole polygon is paired along actual projected sides, and its complete
pairing has no remaining physical boundary. This does not identify its
generators with a symplectic basis or supply geometric chart coverage.
-/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles

open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Mesh
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingConnected.SewingForest (SinglePolygon singlePolygon)
open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon (edgePairing boundary_iff)
open Purelib.Topology.Surface.Word.ProjectedEdgePairs (ProjectedEdgePairing)
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord (CutBoundaryWord)
open Purelib.Topology.Surface.Cut.BoundaryWord.ProjectedEdgePairing (boundaryWord)
open Purelib.Topology.Surface.Word.NormalForm (WordNormalForm)
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord (pairedLetters)
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord.IntegralPairing (wordSignature wordNormalForm)
open Purelib.Data.List

variable {sheets : Nat} {curve : Curve sheets} {prepared : curve.CellPreparation}
  {pairs : prepared.TrianglePairs}

/-- Every occurrence of the actual closed triangle bank has its opposite in that same bank. -/
private theorem reverse_mem (triangles : pairs.Triangles) (edge : OrientedEdge prepared.triangleVertexCount)
    (member : edge ∈ triangleEdgeOccurrences (fun index => (triangles.get index).val)) :
    edge.reverse ∈ triangleEdgeOccurrences (fun index => (triangles.get index).val) := by
  let closed := triangles.triangulate
  have same := triangleEdgeOccurrences_congr closed.property.2
  have original : edge ∈ triangleEdgeOccurrences closed.val.faces :=
    (congrArg (fun edges => edge ∈ edges) same).mpr member
  have internal := (EdgeReordering.mem_iff closed.val.incidence edge).mp original
  rewrite [closed.property.1] at internal
  change edge ∈ pairedEdgeOccurrences closed.val.internalEdges at internal
  have reversed := EdgeCancellation.paired_reverse_mem closed.val.internalEdges edge internal
  exact (congrArg (fun edges => edge.reverse ∈ edges) same).mp
    ((EdgeReordering.mem_iff closed.val.incidence edge.reverse).mpr
      (Membership.mem_append.mpr (.inr reversed)))

/-- Actual bounded side nondegeneracy applies to every stored edge occurrence. -/
private theorem occurrence_nonloop (triangles : pairs.Triangles)
    (edge : OrientedEdge prepared.triangleVertexCount)
    (member : edge ∈ triangleEdgeOccurrences (fun index => (triangles.get index).val)) :
    edge.start ≠ edge.finish := by
  obtain ⟨face, side, same⟩ := (triangleEdgeOccurrences_mem_iff _ _).mp member
  exact (congrArg (fun actual : OrientedEdge prepared.triangleVertexCount => actual.start ≠ actual.finish) same).mp
    (triangles.nonloop face side)

/-- Pairing the original sole cut polygon leaves no unpaired physical boundary. -/
private theorem pairing_closed (triangles : pairs.Triangles)
    {forest : SewingForest (fun index => (triangles.get index).val)}
    (polygon : SinglePolygon forest)
    (pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary) :
    pairing.boundary = [] := by
  cases found : pairing.boundary with
  | nil => rfl
  | cons edge tail =>
      have member : edge ∈ pairing.boundary := by
        rewrite [found]
        exact List.mem_cons_self
      have mapped := Map.mem_map_of_mem
        (f := VertexSewing.OrientedEdge.map polygon.patch.cut.vertexLabels) member
      have classified := (boundary_iff polygon triangles.edgeOccurrences_nodup pairing _).mp mapped
      exact (classified.2 (triangles.reverse_mem _ classified.1)).elim

public section

/-- The same original sewing forest, its sole polygon and the complete pairing of that polygon.

This exact tuple retains the original mathematical owners. The pairing's
empty residual boundary is proved from the actual closed triangle bank,
without accepting a connectivity, closing or pairing certificate.
-/
@[expose] def Sewing (triangles : pairs.Triangles) : Type :=
  (forest : SewingForest (fun index => (triangles.get index).val)) ×
    (polygon : SinglePolygon forest) ×
      {pairing : ProjectedEdgePairing polygon.patch.cut.vertexLabels polygon.patch.cut.boundary //
        pairing.boundary = []}

/-- Construct one original cut polygon and pair all its actual sides from the retained triangle bank.

The original forest procedure runs once. The saved face paths construct
its dual connection internally, and unique directed occurrences force
that same forest to contain one polygon. Its original pairing is then
constructed once and retained with its exact empty-boundary law.
-/
def sew (triangles : pairs.Triangles) : triangles.Sewing :=
  let faces := fun index => (triangles.get index).val
  let forest := SewingForest.build faces
  let connection := triangles.dualConnection
  let polygon := singlePolygon forest triangles.edgeOccurrences_nodup connection
  let pairing := edgePairing polygon (triangles.occurrence_nonloop)
  ⟨forest, polygon, pairing, triangles.pairing_closed polygon pairing⟩

namespace Sewing

variable {triangles : pairs.Triangles}

/-- Read the same completed original forest. -/
@[expose] def forest (sewn : triangles.Sewing) := sewn.1

/-- Read the sole polygon of that same retained forest. -/
@[expose] def polygon (sewn : triangles.Sewing) := sewn.2.1

/-- Read the complete pairing retained by the original sewing construction. -/
@[expose] def pairing (sewn : triangles.Sewing) := sewn.2.2.val

/-- The same retained pairing has no remaining physical boundary. -/
theorem boundary_eq_nil (sewn : triangles.Sewing) : sewn.pairing.boundary = [] := sewn.2.2.property

/-- The sole polygon covers every original flat triangle exactly once. -/
theorem coverage (sewn : triangles.Sewing) :
    List.Perm sewn.polygon.patch.faceIndices (List.ofFn fun index : Fin prepared.triangleCount => index) :=
  sewn.polygon.coverage

/-- The sole polygon retains the full original triangle count. -/
theorem face_count (sewn : triangles.Sewing) : sewn.polygon.patch.faceIndices.length = prepared.triangleCount :=
  sewn.polygon.face_count

/-- The actual cut polygon has two more directed boundary sides than retained triangles. -/
theorem boundary_count (sewn : triangles.Sewing) :
    sewn.polygon.patch.cut.boundary.length = prepared.triangleCount + 2 := sewn.polygon.boundaryCount

/-- Twice the retained pair count equals the actual cut polygon's complete side count. -/
theorem pairs_count (sewn : triangles.Sewing) :
    2 * sewn.pairing.pairs.length = prepared.triangleCount + 2 := by
  have counted := sewn.pairing.length_eq
  rewrite [sewn.boundary_eq_nil] at counted
  rewrite [List.length_nil, Nat.zero_add] at counted
  exact counted.symm.trans sewn.boundary_count

/-- The actual cyclic word, its retained integral pairing and its complete algebraic surgery normal form.

The word retains its equality to the canonical word of the saved pairing.
Each later entry retains its original owner and depends on the preceding
saved value. Its geometric cycle interpretation is a separate obligation.
-/
@[expose] def Normalization (sewn : triangles.Sewing) : Type :=
  (word : { value : CutBoundaryWord sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.boundary //
    value = boundaryWord sewn.pairing }) ×
    (integral : IntegralPairing.CutBoundaryWord word.val) ×
      WordNormalForm (pairedLetters word.val) (wordSignature integral)

/-- Extract and normalize the same paired cut word, retaining every original intermediate value.

The cyclic word and integer pairing are constructed once from the saved
pairing. Original word surgery consumes that same integer matrix and
returns its handles and complete finite surgery trace internally.
-/
def normalize (sewn : triangles.Sewing) : sewn.Normalization :=
  let word := boundaryWord sewn.pairing
  let integral := IntegralPairing.CutBoundaryWord.build word
  ⟨⟨word, rfl⟩, integral, wordNormalForm integral⟩

namespace Normalization

variable {sewn : triangles.Sewing}

/-- Read the same original cyclic cut word. -/
@[expose] def word (normalized : sewn.Normalization) := normalized.1.val

/-- The retained word is the canonical cyclic word of the same saved side pairing. -/
theorem word_eq (normalized : sewn.Normalization) :
    normalized.word = boundaryWord sewn.pairing := normalized.1.property

/-- Read the integral pairing retained for that exact original word. -/
@[expose] def integral (normalized : sewn.Normalization) := normalized.2.1

/-- Read the original normal form and complete surgery trace of the saved paired word. -/
@[expose] def normal (normalized : sewn.Normalization) := normalized.2.2

end Normalization

/-- The normalization factory retains the actual cyclic word of the same saved side pairing. -/
theorem normalize_word (sewn : triangles.Sewing) : sewn.normalize.word = boundaryWord sewn.pairing :=
  sewn.normalize.word_eq

end Sewing

end

end Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles

public section

namespace Purelib.Curves.Superelliptic

set_option genInjectivity false in
/-- The actual cell preparation, both retained triangle banks and their original complete polygon sewing.

This nominal record keeps each construction's original mathematical owner and
indices. It introduces no alternate surface or connectivity certificate.
-/
structure Curve.SewnCells {sheets : Nat} (curve : Curve sheets) where
  /-- Original polygon-cell preparation. -/
  cells : curve.CellPreparation
  /-- Retained triangle pairs indexed by those original cells. -/
  pairs : cells.TrianglePairs
  /-- Complete flat bank of retained triangles. -/
  triangles : pairs.Triangles
  /-- Original completed forest, sole polygon and complete side pairing. -/
  sewing : triangles.Sewing

/-- Construct the actual complete cut-polygon sewing directly from the curve.

Original infinity components, polygon cells, triangle pairs, flat triangles,
forest and side pairing are each prepared once and retained. No closing,
connectivity or pairing witness is accepted from the caller.
-/
def Curve.prepareSewing {sheets : Nat} (curve : Curve sheets) : curve.SewnCells :=
  let cells := curve.prepareCells
  let pairs := cells.prepareTrianglePairs
  let triangles := pairs.flatten
  let sewn := triangles.sew
  ⟨cells, pairs, triangles, sewn⟩

end Purelib.Curves.Superelliptic

end
