module

public import Purelib.Curves.Superelliptic.Branches.Perimeter
public import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.List.Flatten
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Closed boundary words of the original fine outer return components -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (EdgeReordering OrientedEdge)
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.Sewing.Vertices.Meshes.Incidence.BoundaryPreparation

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}

/-- The same original fine return and its retained full component decomposition. -/
@[expose] def decomposition (perimeter : attached.Perimeter) :=
  FrameSources.Prefixes.components perimeter.prefixes

/-- An original first-return packet on the actual retained fine perimeter action. -/
public abbrev Component (perimeter : attached.Perimeter) :=
  (base : Fin sheets) × (FrameSources.Prefixes.returned perimeter.prefixes).Orbit base

/-- Read the component's directed edges on the actual capped vertex bank.

The original first-return order selects complete original signed fine sheet
words. The map is the same inclusion used by the attached cap mesh.
-/
def componentWord (perimeter : attached.Perimeter) (component : perimeter.Component) :
    List (OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :=
  let words := perimeter.sheetWords
  let vertex := Fin.castAdd caps.counts.total (n := fineRealized.vertices.count)
  (component.2.labels.flatMap words.get).map (VertexSewing.OrientedEdge.map vertex)

/-- The bounded original component word reads the retained sheet blocks followed by the original vertex inclusion. -/
theorem componentWord_eq (perimeter : attached.Perimeter) (component : perimeter.Component) :
    perimeter.componentWord component = (component.2.labels.flatMap perimeter.sheetWords.get).map
      (VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)) := (rfl)

/-- Each retained round contains exactly the number of saved directed boundary occurrences. -/
theorem componentWord_length (perimeter : attached.Perimeter) (component : perimeter.Component) :
    (perimeter.componentWord component).length = component.2.labels.length * attached.2.1.positions.length := by
  let words := perimeter.sheetWords
  exact (Map.length_map _ _).trans (Flatten.flatMap_length_of_constant component.2.labels words.get
    attached.2.1.positions.length fun sheet _ => words.length sheet)

/-- The directed component word closes at the inclusion of its original fine anchor vertex. -/
theorem componentWord_endpoints (perimeter : attached.Perimeter) (component : perimeter.Component) :
    ∃ base, PathEndpoints OrientedEdge.start OrientedEdge.finish (perimeter.componentWord component) base base := by
  let vertex := Fin.castAdd caps.counts.total (n := fineRealized.vertices.count)
  let stored := perimeter.sheetWords
  have path := FrameSources.SheetWords.component_endpoints perimeter.incoming stored component
  let word := component.2.labels.flatMap stored.get
  let pair (edge : OrientedEdge fineRealized.vertices.count) := (vertex edge.start, vertex edge.finish)
  let edge (endpoints : Fin (fineRealized.vertices.count + caps.counts.total) ×
      Fin (fineRealized.vertices.count + caps.counts.total)) :
      OrientedEdge (fineRealized.vertices.count + caps.counts.total) := ⟨endpoints.1, endpoints.2⟩
  have projected := (path.mapVertices vertex).map (targetStart := OrientedEdge.start)
    (targetFinish := OrientedEdge.finish) edge (fun _ => rfl) (fun _ => rfl)
  have same : (word.map pair).map edge = perimeter.componentWord component := Map.map_map edge pair word
  exact ⟨_, Eq.mp (congrArg (fun edges => PathEndpoints OrientedEdge.start OrientedEdge.finish edges _ _) same)
    projected⟩

/-- Every signed edge of the actual residual occurs with its full multiplicity in the ordered component words. -/
theorem componentWords_reordering (perimeter : attached.Perimeter) :
    EdgeReordering attached.1.val.family.attachment.indexed.triangulation.boundary
      (perimeter.decomposition.components.flatMap perimeter.componentWord) := by
  let vertex := Fin.castAdd caps.counts.total (n := fineRealized.vertices.count)
  let includeEdge := VertexSewing.OrientedEdge.map vertex
  let words := perimeter.sheetWords
  let packets := perimeter.decomposition.components
  let word := fun (component : perimeter.Component) => component.2.labels.flatMap words.get
  have residual := FrameSources.SheetWords.reordering perimeter.incoming words
  have original : (packets.flatMap word).map includeEdge = packets.flatMap perimeter.componentWord := by
    have byBlocks := congrArg (List.map includeEdge) (Flatten.flatMap_eq packets word)
    have mapBlocks := Flatten.map_flatten includeEdge (packets.map word)
    have mapWords := congrArg List.flatten (Map.map_map (List.map includeEdge) word packets)
    exact byBlocks.trans (mapBlocks.trans (mapWords.trans
      (Flatten.flatMap_eq packets perimeter.componentWord).symm))
  exact Eq.mp (congrArg (fun target => EdgeReordering
    attached.1.val.family.attachment.indexed.triangulation.boundary target) original)
    (Eq.mpr (congrArg (fun source => EdgeReordering source ((packets.flatMap word).map includeEdge))
      attached.1.property) (VertexSewing.EdgeReordering.map vertex residual))

/-- Each original component contains at least its first sheet's original native source word. -/
theorem componentWord_positive (perimeter : attached.Perimeter) (component : perimeter.Component) :
    0 < (perimeter.componentWord component).length := by
  have sources : 0 < attached.2.1.positions.length :=
    Nat.lt_of_lt_of_eq attached.2.1.keys_positive attached.2.1.positions_length.symm
  exact Nat.lt_of_lt_of_eq (Nat.mul_pos component.2.labels_positive sources)
    (perimeter.componentWord_length component).symm

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
