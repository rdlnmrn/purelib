module

public import Purelib.Curves.Superelliptic.Topology.Cells.Sewing
public import Purelib.Curves.Superelliptic.Differentials.Basic
import Purelib.Curves.Superelliptic.Topology.Cells.Triangles
import Purelib.Curves.Superelliptic.Topology.Profile
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.BoundaryWord
import Purelib.Topology.Surface.Cut.IntegralPairing
import Purelib.Topology.Surface.Word.PairedWord
import Purelib.Topology.Surface.Word.NormalForm
import Purelib.Topology.Surface.Word.Vertices
import Purelib.Topology.Surface.Cut.VertexModel
import Purelib.Topology.Surface.Cut.BoundaryPairs
import Purelib.Topology.Surface.Word.PairedWordCount
import Purelib.Topology.Surface.Word.VertexCancellation
import Purelib.Topology.Surface.Word.ZeroReduction
import Purelib.Tactic.QuotientFreeOmega

/-!
# The computed genus of the actual retained cut-word normal form

Every original triangle vertex is present on the sewn boundary. Its exact
cut gluing supplies the original word's universal vertex model. The saved
normal trace and its original terminal cancellation then recover the same
Euler count, including degree-one and disconnected infinity-link cases.
-/

namespace Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles.Sewing

open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Cut
open Purelib.Topology.Surface.Cut.BoundaryWord.ProjectedEdgePairing (boundaryWord)
open Purelib.Topology.Surface.Cut.VertexModel (vertexModel_exists)
open Purelib.Topology.Surface.Word
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord
open Purelib.Topology.Surface.Word.PairedWord.CutBoundaryWord.IntegralPairing (wordSignature)
open Purelib.Topology.Surface.Word.PairedWordCount.ProjectedEdgePairing (pairedLetters_length)
open Purelib.Topology.Surface.Word.NormalForm (WordNormalForm)
open Purelib.Topology.Surface.Word.Vertices (WordVertexModel)
open Purelib.Topology.Surface.Word.VertexCancellation.WordCancellation (trace_balance)

variable {sheets : Nat} {curve : Curve sheets} {prepared : curve.CellPreparation}
  {pairs : prepared.TrianglePairs} {triangles : pairs.Triangles}

/-- The actual saved word, integral and normal values give the corrected curve genus.

Only the model-existence proposition and scalar word length are transported
through the retained word identity. The supplied integral, normal form
and trace keep their original actual-word types throughout.
-/
private theorem word_handles_eq_genus (sewn : triangles.Sewing)
    (word : BoundaryWord.CutBoundaryWord sewn.polygon.patch.cut.vertexLabels sewn.polygon.patch.cut.boundary)
    (same : word = boundaryWord sewn.pairing)
    (integral : IntegralPairing.CutBoundaryWord word)
    (normal : WordNormalForm (pairedLetters word) (wordSignature integral)) :
    normal.pivots.length = curve.genusCertificate.genus := by
  obtain ⟨connected⟩ := triangles.vertex_connection
  have nonloop := BoundaryPairs.triangleEdgeOccurrences_nonloop
    (fun index => (triangles.get index).val)
    (fun index => ⟨triangles.nonloop index 0, triangles.nonloop index 1, triangles.nonloop index 2⟩)
  have original := vertexModel_exists sewn.polygon triangles.edgeOccurrences_nodup nonloop connected
    triangles.vertex_occurs sewn.pairing sewn.boundary_eq_nil
  have retained : Nonempty (WordVertexModel (pairedLetters word) prepared.triangleVertexCount) :=
    (congrArg (fun input : BoundaryWord.CutBoundaryWord sewn.polygon.patch.cut.vertexLabels
      sewn.polygon.patch.cut.boundary =>
        Nonempty (WordVertexModel (pairedLetters input) prepared.triangleVertexCount)) same).mpr original
  obtain ⟨model⟩ := retained
  let cancellation := ZeroReduction.WordSurgeryTrace.terminalCancellation normal.trace
    (pairedLetters_unique word) (pairedLetters_closed word)
  have balance := trace_balance normal.trace cancellation model (pairedLetters_unique word)
  have wordCount := (congrArg (fun input : BoundaryWord.CutBoundaryWord sewn.polygon.patch.cut.vertexLabels
    sewn.polygon.patch.cut.boundary => (pairedLetters input).length) same).trans (pairedLetters_length sewn.pairing)
  have boundaryCount := sewn.pairs_count
  have euler := prepared.triangle_euler_balance
  omega0

public section

namespace Normalization

/-- The saved normalization retains exactly the curve's computed number of handles.

Its original cached word identity identifies the same saved word with the
actual pairing word. The integral and normal-form values remain those
already stored in that tuple; no word signature or normal is rebuilt.
-/
theorem handles_eq_genus {sewn : triangles.Sewing} (normalized : sewn.Normalization) :
    normalized.normal.pivots.length = curve.genusCertificate.genus :=
  word_handles_eq_genus sewn normalized.word normalized.word_eq normalized.integral normalized.normal

/-- The same saved normalization has exactly the original curve's full differential index dimension.

The actual retained cut word and normal-form pivot order stay unchanged.
Its original handle-count law and the original arithmetic dimension
comparison identify only their bounds, without a cycle or basis transport.
-/
theorem handles_eq_differentialDimension {sewn : triangles.Sewing} (normalized : sewn.Normalization) :
    normalized.normal.pivots.length = curve.differentialDimension :=
  normalized.handles_eq_genus.trans curve.differentialDimension_eq_genus.symm

end Normalization

/-- The actual automatic normal-form factory returns exactly the curve's computed genus of retained handles. -/
theorem normalize_handles_eq_genus (sewn : triangles.Sewing) :
    sewn.normalize.normal.pivots.length = curve.genusCertificate.genus :=
  Normalization.handles_eq_genus sewn.normalize

end

end Purelib.Curves.Superelliptic.Curve.CellPreparation.TrianglePairs.Triangles.Sewing
