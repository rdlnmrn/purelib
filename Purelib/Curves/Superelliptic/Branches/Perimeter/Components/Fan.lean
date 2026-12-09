module

import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions
public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Positions.Indices
import Purelib.Topology.Polygon.Stokes.BoundaryFan
import Purelib.Topology.Chain.PathBoundary.Cyclic
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Indexed incidence of one original infinity return component -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle Triangulation)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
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

/-- Append the original endpoint labels into the bank with its own new fan center. -/
private theorem includePath {count : Nat} {word : List (OrientedEdge count)} {a b : Fin count}
    (path : PathEndpoints OrientedEdge.start OrientedEdge.finish word a b) :
    PathEndpoints (fun edge => edge.start.castSucc) (fun edge => edge.finish.castSucc)
      word a.castSucc b.castSucc := by
  induction path with
  | nil point => exact .nil point.castSucc
  | cons _ tail => exact .cons tail

/-- The original retained first vertex supplies the closed-path proof of this exact return word. -/
private theorem fanPath (perimeter : attached.Perimeter) (component : perimeter.Component) :
    let word := perimeter.componentWord component
    let first : Fin word.length := ⟨0, perimeter.componentWord_positive component⟩
    let vertex := (word.get first).start.castSucc
    PathEndpoints (fun edge => edge.start.castSucc) (fun edge => edge.finish.castSucc) word vertex vertex := by
  let word := perimeter.componentWord component
  let first : Fin word.length := ⟨0, perimeter.componentWord_positive component⟩
  obtain ⟨_, path⟩ := perimeter.componentWord_endpoints component
  have base := path.get_first first rfl
  exact includePath ((path.castStart base.symm).castFinish base.symm)

/-- One indexed disk incident to the original complete signed return word.

The original capped vertex labels enter unchanged via their initial
inclusion. This component appends its one center and retains the signed
word's face order, including each distinct visit to any repeated label.
-/
def componentFan (perimeter : attached.Perimeter) (component : perimeter.Component) :
    Triangulation (fineRealized.vertices.count + caps.counts.total + 1) (perimeter.componentWord component).length :=
  Triangulation.ofClosedPath (fanPath perimeter component) (perimeter.componentWord_positive component)
    (Fin.last (fineRealized.vertices.count + caps.counts.total))

/-- The local fan retains precisely the original rim word under the initial inclusion. -/
theorem componentFan_boundary (perimeter : attached.Perimeter) (component : perimeter.Component) :
    (perimeter.componentFan component).boundary =
      (perimeter.componentWord component).map (VertexSewing.OrientedEdge.map Fin.castSucc) :=
  Triangulation.ofClosedPath_boundary (fanPath perimeter component) (perimeter.componentWord_positive component)
    (Fin.last (fineRealized.vertices.count + caps.counts.total))

/-- The original bounded word position is the actual fan face's opposite directed edge. -/
theorem componentFan_face (perimeter : attached.Perimeter) (component : perimeter.Component)
    (index : Fin (perimeter.componentWord component).length) :
    let edge := (perimeter.componentWord component).get index
    (perimeter.componentFan component).faces index =
      ⟨Fin.last (fineRealized.vertices.count + caps.counts.total), edge.start.castSucc, edge.finish.castSucc⟩ :=
  Triangulation.ofClosedPath_face (fanPath perimeter component) (perimeter.componentWord_positive component)
    (Fin.last (fineRealized.vertices.count + caps.counts.total)) index

/-- A retained address of this actual fan face in the original signed return word. -/
abbrev FaceAddress (perimeter : attached.Perimeter) (component : perimeter.Component)
    (index : Fin (perimeter.componentWord component).length) :=
  {source : Fin component.2.labels.length × Fin attached.2.1.positions.length //
    perimeter.componentSourcePosition component source.1 source.2 = index}

/-- Each fan face reads the original fine signed occurrence together with its retained incoming sheet.

The decoder uses the exact face position in the original component word.
The first-return round and fine prefix both determine the directed edge
through the original attached vertex inclusion.
-/
theorem componentFan_source (perimeter : attached.Perimeter) (component : perimeter.Component)
    {index : Fin (perimeter.componentWord component).length}
    (address : perimeter.FaceAddress component index) :
    let source := address.val
    let sheet := (perimeter.incoming.values source.2).forward (component.2.get source.1)
    let edge := VertexSewing.OrientedEdge.map (Fin.castAdd caps.counts.total)
      (fineRealized.identified.occurrenceEdge (attached.2.2.get source.2) sheet)
    (perimeter.componentFan component).faces index =
      ⟨Fin.last (fineRealized.vertices.count + caps.counts.total), edge.start.castSucc, edge.finish.castSucc⟩ := by
  let word := perimeter.componentWord component
  let triangle (edge : OrientedEdge (fineRealized.vertices.count + caps.counts.total)) :
      OrientedTriangle (fineRealized.vertices.count + caps.counts.total + 1) :=
    ⟨Fin.last (fineRealized.vertices.count + caps.counts.total), edge.start.castSucc, edge.finish.castSucc⟩
  have wordRead := (congrArg word.get address.property).symm.trans
    (perimeter.componentWord_get_source component address.val.1 address.val.2)
  exact (perimeter.componentFan_face component index).trans (congrArg triangle wordRead)

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
