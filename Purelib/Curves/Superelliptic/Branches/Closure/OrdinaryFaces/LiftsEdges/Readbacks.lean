module

public import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Lifts.Edges
import Purelib.Curves.Superelliptic.Branches.Closure.OrdinaryFaces.Projection
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.DirectedSides
import Purelib.RootIsolation.Power.MeshCoords
import Purelib.Data.Rat.Fraction
import Purelib.Topology.Polygon.Stokes.Relabeling
import Purelib.Topology.Surface.Sewing.VertexSewing

/-! # Original signed readback and sheet uniqueness of compact ordinary edges -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Sewing
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement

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

/-- The directed side of an original triangle follows its two exact vertex inclusions. -/
private theorem project_edge {source compact middle ambient : Nat}
    (original : OrientedTriangle source) (lifted : OrientedTriangle compact)
    (active : Fin compact → Fin ambient) (first : Fin source → Fin middle) (last : Fin middle → Fin ambient)
    (same : lifted.map active = (original.map first).map last) (side : Fin 3) :
    (lifted.edge side).map active = ((original.edge side).map first).map last := by
  have edgeMap {before after : Nat} (embed : Fin before → Fin after)
      (triangle : OrientedTriangle before) :
      (triangle.map embed).edge side = (triangle.edge side).map embed := by
    unfold OrientedTriangle.edge OrientedTriangle.map
    split
    · rfl
    · split <;> rfl
  exact (edgeMap active lifted).symm.trans
    ((congrArg (fun triangle => triangle.edge side) same).trans
      ((edgeMap last (original.map first)).trans (congrArg (OrientedEdge.map last) (edgeMap first original))))

/-- An inclusion into an extended finite bank reflects equality of the retained endpoints. -/
private theorem castAdd_injective (old extra : Nat) : Function.Injective (Fin.castAdd (n := old) extra) :=
  fun _ _ equal => Fin.ext (congrArg (fun index : Fin (old + extra) => index.val) equal)

/-- Different original sheets give different directed edges in the same compact closure.

Both inclusions and compaction preserve the two original endpoints. The
ordinary triangle-side injectivity law recovers the original sheet label.
-/
public theorem compactLiftedEdge_injective (closed : perimeter.Closure)
    (coordinates : Refinement.Coordinates fine.2.val) (cell : Fin prepared.faces.regulars.length)
    (leaf : Fin (coordinates.get cell).count) (half : Fin 2) (side : Fin 3) :
    Function.Injective (compactLiftedEdge closed coordinates cell leaf half side) := by
  intro first last same
  let assembly := attached.1.val.assembly
  let mesh := fine.2.val.mesh cell
  let localCoordinates := coordinates.get cell
  let ordinary (sheet : Fin sheets) :=
    assembly.encode cell (Mesh.Coordinates.encode mesh localCoordinates ⟨leaf, sheet, half⟩)
  let active := closed.2.val.attachment.indexed.triangulation.enumerateActiveVertices
  have read (sheet : Fin sheets) :=
    project_edge _ _ active.original (Fin.castAdd caps.counts.total)
      (Fin.castAdd perimeter.decomposition.components.length)
      (compactOrdinaryFace_project closed (ordinary sheet)) side
  have projected := (read first).symm.trans ((congrArg (OrientedEdge.map active.original) same).trans (read last))
  have beforeInfinity := VertexSewing.OrientedEdge.map_injective (Fin.castAdd _) (castAdd_injective _ _) projected
  have native := VertexSewing.OrientedEdge.map_injective (Fin.castAdd _) (castAdd_injective _ _) beforeInfinity
  exact (assembly.leaf_edge_injective coordinates cell leaf first last half half side side native).1

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
