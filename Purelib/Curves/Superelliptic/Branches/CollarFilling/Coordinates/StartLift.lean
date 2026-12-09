module

import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Images
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.PreparedCap
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.SourceFaces
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.Labels
import Purelib.Data.Fin.Family.Prefix
import Purelib.Topology.Surface.Sewing.VertexSewing

open Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces

/-! # Global lift of the same saved cap side start -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Geometry.Rational (Box)
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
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
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}
  {common : Nat} {fine : CellMeshes.Refinement cells (cells.depth + common)}
  {fineExteriors : CellMeshes.Refinement.Exteriors fine}
  {fineSewing : fineExteriors.Sewing}
  {fineVertices : CellMeshes.Refinement.VertexBank fine}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {square : Box}
  {overlaps : BranchOverlaps cycle start square}
  {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}
  {blockSize_eq : collar.count = blockSizes block.val}

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

/-- The start of an original mapped triangle side reads the same original vertex label. -/
private theorem mapped_start {source target : Nat} (labels : Fin source → Fin target)
    (triangle : Stokes.OrientedTriangle source) (side : Fin 3) :
    ((VertexSewing.OrientedTriangle.map labels triangle).edge side).start = labels (triangle.edge side).start := by
  unfold Stokes.OrientedTriangle.edge VertexSewing.OrientedTriangle.map
  split
  · rfl
  · split <;> rfl

/-- A mapped side start uses the retained global lift of its original local label.

The actual stored source face identifies the bounded vertex. The
saved native label table gives the original input to the global lift.
-/
theorem edge_start_lift
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (face : Fin cap.triangles.length) (side : Fin 3) :
    ∃ input : Fin (fineVertices.count + blockSizes block.val),
      ((cap.indexed.triangulation.faces face).edge side).start =
        Fin.cast (congrArg (Nat.add fineVertices.count) blockTotal_eq.symm)
          (Fin.Family.lift fineVertices.count blockCount blockSizes block input) := by
  let source := cap.sourceFace face
  let labels := cap.labels
  let result := cap.subdivisionTail.fillingTail.closureTail.labelledResult
  let vertex := (source.edge side).start
  have read := (cap.indexed.triangulation_faces face).trans (cap.indexed_face face)
  have start : ((cap.indexed.triangulation.faces face).edge side).start = labels vertex :=
    (congrArg (fun triangle => (triangle.edge side).start) read).trans (mapped_start labels source side)
  let input := Fin.cast (congrArg (Nat.add fineVertices.count) blockSize_eq) (result.1.val vertex)
  have lift := (cap.label_apply vertex).trans (result.2.1.1.property (result.1.val vertex))
  exact ⟨input, start.trans lift⟩

end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation.PreparedCapAt

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

end
