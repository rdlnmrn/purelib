module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks
import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Vertices
import Purelib.Topology.Chain.PathBoundary.Cyclic
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Rat.Fraction

/-! # Cyclic endpoint and label laws of the original installed disk rim -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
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

/-- An installed disk's signed rim positions retain their cyclic endpoint meetings. -/
public theorem componentWordAt_cyclic (perimeter : attached.Perimeter)
    (row : Fin perimeter.decomposition.components.length) (index : Fin (perimeter.componentWordAt row).length) :
    ((perimeter.componentWordAt row).get index).finish =
      ((perimeter.componentWordAt row).get
        (cyclicSuccessor ((Nat.zero_le index.val).trans_lt index.isLt) index)).start := by
  let component := perimeter.decomposition.components.get row
  have positive : 0 < (perimeter.componentWordAt row).length := perimeter.componentWord_positive component
  obtain ⟨_, path⟩ := perimeter.componentWord_endpoints component
  exact path.closed_successor positive index

/-- The original start labels distinguish the bounded positions on each installed disk rim. -/
public theorem componentWordAt_start_injective (perimeter : attached.Perimeter)
    (row : Fin perimeter.decomposition.components.length) :
    Function.Injective (fun index : Fin (perimeter.componentWordAt row).length =>
      ((perimeter.componentWordAt row).get index).start) := by
  intro first last equal
  exact Fin.ext (perimeter.componentWordAt_start_owner (first := row) (last := row)
    (before := first) (after := last) equal).2

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
