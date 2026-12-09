module

public import Purelib.Curves.Superelliptic.Branches.Perimeter.Components.Disks
public import Purelib.Topology.Surface.DiskClosure
import Purelib.Data.Vector.Dependent
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction

/-! # Simultaneous indexed closure by the original infinity return disks -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (EdgeReordering)
open Purelib.Topology.Surface.Boundary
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

/-- The complete original rim list reorders the actual capped frame boundary. -/
public theorem componentWordAt_reordering (perimeter : attached.Perimeter) :
    EdgeReordering attached.1.val.family.attachment.indexed.triangulation.boundary
      (List.ofFn perimeter.componentWordAt).flatten := by
  let packets := perimeter.decomposition.components
  have listed : List.ofFn perimeter.componentWordAt = packets.map perimeter.componentWord :=
    OfFn.Basic.ofFn_map_cast packets rfl perimeter.componentWord
  have flattened := (congrArg List.flatten listed).trans
    (Flatten.flatMap_eq packets perimeter.componentWord).symm
  exact Eq.mp (congrArg (EdgeReordering _) flattened.symm) perimeter.componentWords_reordering

/-- One actual disk per original return component, attached with no residual boundary. -/
public abbrev Closure (perimeter : attached.Perimeter) : Type 1 :=
  BoundaryCaps.DiskClosure attached.1.val.family.attachment.indexed.triangulation perimeter.componentWordAt

/-- Prepare every original component disk once and consume all capped-frame rim occurrences. -/
public def prepareClosure (perimeter : attached.Perimeter) : perimeter.Closure :=
  BoundaryCaps.closeDisks attached.1.val.family.attachment.indexed.triangulation perimeter.componentWordAt
    (DependentVector.ofFn perimeter.prepareComponentDisk) perimeter.componentWordAt_reordering

/-- The same retained assembled incidence is closed. -/
public theorem closure_boundary {perimeter : attached.Perimeter} (closed : perimeter.Closure) :
    closed.2.val.attachment.indexed.triangulation.boundary = [] := closed.2.property

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment.Perimeter
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
