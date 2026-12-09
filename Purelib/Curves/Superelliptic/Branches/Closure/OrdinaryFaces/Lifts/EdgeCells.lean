module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts.Edges
public import Purelib.Topology.Surface.Triangulation.Edge
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Polygon.Stokes.EdgeReordering
import Purelib.Topology.Polygon.Stokes.Occurrences
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Real closed internal cells of the compact ordinary sheet sides -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Triangulation (Slot)
open Purelib.Data.List
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

/-- The paired word retains either the supplied direction or its reverse in the original edge bank. -/
private theorem paired_orientation {vertices : Nat} (edge : OrientedEdge vertices) :
    ∀ pairs : List (OrientedEdge vertices), edge ∈ pairedEdgeOccurrences pairs →
      edge ∈ pairs ∨ edge.reverse ∈ pairs
  | [], member => nomatch member
  | head :: tail, member => by
      rcases Membership.mem_cons.mp member with same | remaining
      · cases same
        exact .inl List.mem_cons_self
      · rcases Membership.mem_cons.mp remaining with flipped | remaining
        · exact .inr (by
            rw [flipped, OrientedEdge.reverse_reverse]
            exact List.mem_cons_self)
        · rcases paired_orientation edge tail remaining with forward | backward
          · exact .inl (List.mem_cons_of_mem _ forward)
          · exact .inr (List.mem_cons_of_mem _ backward)

/-- Locate the oriented occurrence's original bounded internal-cell index and original sign. -/
private def locateClosedEdge {vertices faces : Nat} (mesh : Triangulation vertices faces)
    (edge : OrientedEdge vertices) (present : edge ∈ pairedEdgeOccurrences mesh.internalEdges) :
    {position : Fin mesh.internalEdges.length × Bool //
      (Slot.interior position.1 position.2 : Slot mesh).edge = edge} := by
  if forward : edge ∈ mesh.internalEdges then
    let index := Membership.indexOf edge mesh.internalEdges forward
    exact ⟨(index, false), Membership.indexOf_getElem edge mesh.internalEdges forward⟩
  else
    have backward : edge.reverse ∈ mesh.internalEdges :=
      (paired_orientation edge mesh.internalEdges present).resolve_left forward
    let index := Membership.indexOf edge.reverse mesh.internalEdges backward
    exact ⟨(index, true),
      (congrArg OrientedEdge.reverse (Membership.indexOf_getElem edge.reverse mesh.internalEdges backward)).trans
        (OrientedEdge.reverse_reverse edge)⟩

/-- In a closed triangulation, every original directed side occurs in the paired internal-edge word. -/
private theorem closed_faceSide_paired {vertices faces : Nat} (mesh : Triangulation vertices faces)
    (closed : mesh.boundary = []) (face : Fin faces) (side : Fin 3) :
    (mesh.faces face).edge side ∈ pairedEdgeOccurrences mesh.internalEdges := by
  let edge := (mesh.faces face).edge side
  have member := (triangleEdgeOccurrences_mem_iff mesh.faces edge).mpr ⟨face, side, rfl⟩
  have ordering := mesh.incidence
  rw [closed] at ordering
  exact (EdgeReordering.mem_iff ordering edge).mp member

/-- Locate an original face side in a supplied compact mesh with its exact owner equality. -/
@[inline] private def locateClosedSide {vertices faces : Nat} (mesh original : Triangulation vertices faces)
    (same : mesh = original) (closed : original.boundary = []) (face : Fin faces) (side : Fin 3) :
    {position : Fin mesh.internalEdges.length × Bool //
      (Slot.interior position.1 position.2 : Slot mesh).edge = (original.faces face).edge side} := by
  have retained := Eq.mpr (congrArg (fun current => current.boundary = []) same) closed
  let selected := locateClosedEdge mesh _ (closed_faceSide_paired mesh retained face side)
  exact ⟨selected.val, selected.property.trans (congrArg (fun current => (current.faces face).edge side) same)⟩

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {saved : realized.Collars start requested} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized} {attached : FrameAttachment fineRealized caps}
  {perimeter : attached.Perimeter}

/-- Locate an original ordinary sheet edge in the retained compact internal bank.

The supplied compact triangulation is the same retained closure of this
perimeter. Its existing edge bank is searched in order, returning its
bounded internal index and the sign of the lifted side.
-/
public def compactLiftedEdgeCell (closed : perimeter.Closure)
    (compact : Triangulation closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices.labels.length
      closed.2.val.attachment.triangles.length)
    (same : compact = compactClosure closed)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (side : Fin 3) (sheet : Fin sheets) :
    {position : Fin compact.internalEdges.length × Bool //
      (Slot.interior position.1 position.2 : Slot compact).edge =
        compactLiftedEdge closed coordinates cell leaf half side sheet} :=
  locateClosedSide compact (compactClosure closed) same (compactClosure_boundary closed)
    (compactLiftedFace closed coordinates cell leaf half sheet) side

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
