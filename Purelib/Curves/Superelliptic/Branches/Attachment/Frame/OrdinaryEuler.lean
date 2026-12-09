module

public import Purelib.Curves.Superelliptic.Branches.Attachment.Frame.Active
public import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation
import Purelib.Curves.Superelliptic.Branches.Mesh.Incidence.BaseTriangulation.Readings
import Purelib.Data.Rat.Fraction
import Purelib.Geometry.Rational.Box.Basic

/-! # Euler characteristic of the original fine host before capping -/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Geometry.Rational (Box)
open Purelib.Data.List
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Sewing
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Purelib.Topology.Polygon.Stokes
open Purelib.Topology.Surface.Boundary.BoundaryCaps.Attachment (FamilyPreparation)

namespace LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}

variable {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}
  {caps : Caps saved fine fineRealized}

/-- The compact fine host in the original cap attachment has the degree-scaled base Euler characteristic.

Both the compact host and its active labels are read from the same original
fine attachment. The computed base triangulation uses that same refinement,
with its residual word accounted for by the actual lifted boundary.
-/
theorem host_eulerCharacteristic_eq_base (attached : FrameAttachment fineRealized caps)
    (anchor : Fin attached.1.val.assembly.count) :
    let active := attached.prepareActiveIncidence anchor
    active.2.2.1.val.eulerCharacteristic =
      (sheets : Int) * fine.2.val.baseTriangulation.triangulation.eulerCharacteristic :=
  let active := attached.prepareActiveIncidence anchor
  let source := active.2.2.1
  let boundary := attached.1.val.boundary
  (congrArg (fun triangulation => triangulation.eulerCharacteristic) source.property).trans
    ((active.1.compact_euler_eq_counts anchor).trans (boundary.activeEuler_eq_base active.1))

end LiftedMeshes.VertexPreparation.Collars.Caps.FrameAttachment
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
