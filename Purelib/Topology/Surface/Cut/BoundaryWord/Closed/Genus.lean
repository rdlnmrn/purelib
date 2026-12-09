module

public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Normalization
public import Purelib.Topology.Surface.Cut.BoundaryWord.Closed.Coverage
public import Purelib.Topology.Polygon.Stokes.ActiveVertices
import Purelib.Topology.Surface.Cut.BoundaryPairs.Closed
import Purelib.Topology.Surface.Cut.VertexModel
import Purelib.Topology.Surface.Word.VertexCancellation
import Purelib.Topology.Surface.Word.ZeroReduction

/-! # Actual handle count on the original active vertices of a closed cut -/

namespace Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord

open Purelib.Topology.Mesh
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryPairs.SewingForest.SinglePolygon (occurrence_nonloop)
open Purelib.Topology.Surface.Sewing (SewingForest)
open Purelib.Topology.Surface.Sewing.SewingConnected
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord
open Purelib.Topology.Surface.Word.Vertices (WordVertexModel)
open Purelib.Topology.Surface.Word.VertexCancellation.WordCancellation (trace_balance)
open Purelib.Topology.Surface.Word

variable {vertexCount faceCount : Nat} {mesh : Triangulation vertexCount faceCount}
  {forest : SewingForest mesh.faces} {polygon : SewingForest.SinglePolygon forest}

/-- The original active vertices and handles give the closed triangle count.

The complete pairing determines the same word as the saved normalization.
Vertex-preserving face walks identify all cut sources of each original
active vertex. The terminal cancellation of the stored normal-form trace
then gives the exact handle balance on those same bounded active labels.
-/
public theorem handle_count_balance
    (retained : ClosedCutWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary)
    (normalized : retained.Normalization) (active : mesh.ActiveVertices) (closed : mesh.boundary = [])
    (unique : (triangleEdgeOccurrences mesh.faces).Nodup) (connected : CornerWalks.VertexConnection mesh.faces) :
    2 * active.labels.length + 4 * normalized.2.pivots.length = faceCount + 4 := by
  have modelPair := VertexModel.activeVertexModel_exists polygon active unique
    (occurrence_nonloop mesh closed unique) connected retained.pairing retained.1.property
  have modelRead : Nonempty (WordVertexModel (pairedLetters retained.word) active.labels.length) :=
    (congrArg (fun word : CutBoundaryWord polygon.patch.cut.vertexLabels polygon.patch.cut.boundary =>
      Nonempty (WordVertexModel (pairedLetters word) active.labels.length)) retained.word_eq).mpr modelPair
  obtain ⟨model⟩ := modelRead
  let normal := normalized.2
  let cancellation := ZeroReduction.WordSurgeryTrace.terminalCancellation normal.trace
    (pairedLetters_unique retained.word) (pairedLetters_closed retained.word)
  have balance := trace_balance normal.trace cancellation model (pairedLetters_unique retained.word)
  have wordCount := (congrArg List.length retained.pairedLetters_eq).trans
    (letters_length_eq_faces (polygon := polygon) retained)
  change 2 * active.labels.length + 4 * normal.pivots.length = faceCount + 4
  exact balance.trans (congrArg (· + 2) wordCount)

end Purelib.Topology.Surface.Cut.BoundaryWord.ClosedCutWord
