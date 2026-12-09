module

public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Coordinates.FacePositions.Indices
import Purelib.Algebra.FiniteSum.Family

/-! # The ordered annular and inner sums of the original native cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Purelib.Algebra.FiniteSum.Fin
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Topology.Mesh.IndexedQuadrilaterals
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces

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

namespace ParameterPath.Polygon.Collar.SeparatedBalancedPreparation

variable {cycle : lifted.Cycle base} {start : Nat}
  {square : Geometry.Rational.Box} {overlaps : BranchOverlaps cycle start square}
  {requested : Fraction.Rational} {budget : Fraction.Rational} {path : ParameterPath overlaps budget}
  {polygon : ParameterPath.Polygon path} {directions : polygon.CornerDirections}
  {collar : ParameterPath.Polygon.Collar polygon directions}
  {fineIdentified : fineSewing.Vertices fineVertices}
  {blockCount : Nat} {blockSizes : Nat → Nat} {blockTotal : Nat}
  {blockTotal_eq : blockTotal = Fin.Family.total blockCount blockSizes} {block : Fin blockCount}

namespace PreparedCapAt

variable {blockSize_eq : collar.count = blockSizes block.val}

set_option cleanup.letToHave false in
/-- Sum all original cap faces as their ordered annular rows and the original inner filling.

Both parts use the exposed native occurrence indices. The finite sum
preserves repetitions in the actual saved face vector.
-/
public theorem sumFin_faces {Value : Type} [CommRing Value]
    (cap : PreparedCapAt path polygon collar common fine fineExteriors fineVertices fineIdentified
      blockCount blockSizes blockTotal blockTotal_eq block blockSize_eq)
    (values : Fin cap.triangles.length → Value) :
    sumFin values =
      sumFin (fun row : Fin collar.count =>
        sumFin (fun slot : Fin (cap.interior + 2) => values (cap.annularIndex row slot))) +
      sumFin (fun face : Fin (collar.count - 3 + 1) => values (cap.innerFaceIndex face)) := by
  let sizes := fun _ : Nat => cap.interior + 2
  let annular := Fin.Family.total collar.count sizes
  let inner := collar.count - 3 + 1
  let native (position : Fin (annular + inner)) := values (Fin.cast cap.triangles_length.symm position)
  let outer (row : Fin collar.count) (slot : Fin (sizes row.val)) := values (cap.annularIndex row slot)
  have first (index : Fin annular) :
      native (Fin.castAdd inner index) =
        outer (Fin.Family.decode collar.count sizes index).1 (Fin.Family.decode collar.count sizes index).2 := by
    let position := Fin.Family.decode collar.count sizes index
    show native (Fin.castAdd inner index) =
      native (Fin.castAdd inner (Fin.Family.encode collar.count sizes position))
    exact congrArg (fun read => native (Fin.castAdd inner read)) (Fin.Family.encode_decode _ _ _).symm
  have last (index : Fin inner) : native (Fin.natAdd annular index) = values (cap.innerFaceIndex index) :=
    congrArg values (cap.innerFaceIndex_eq index).symm
  calc
    _ = sumFin native := (sumFin_cast cap.triangles_length.symm values).symm
    _ = sumFin (fun index : Fin annular => native (Fin.castAdd inner index)) +
        sumFin (fun index : Fin inner => native (Fin.natAdd annular index)) := sumFin_split native
    _ = _ := congrArg₂ (· + ·) ((sumFin_congr first).trans (sumFin_family collar.count sizes outer))
      (sumFin_congr last)

end PreparedCapAt
end ParameterPath.Polygon.Collar.SeparatedBalancedPreparation
end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
