module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Topology.Mesh.CornerWalks
import Purelib.Curves.Superelliptic.Branches.CollarFilling.Preparation.Vertices
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.Balanced.Separation
import Purelib.Curves.Superelliptic.Branches.PolygonCollar.InnerBoundary
import Purelib.Data.Rat.Fraction

/-! # Corner walks of each actual retained branch cap -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Mesh
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes
open Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps
open ParameterPath.Polygon.Collar
open SeparatedBalancedPreparation (PreparedCapAt)

namespace LiftedMeshes.VertexPreparation.Collars.Caps

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- The original saved cap row has connected stars in its actual common face labels.

The saved separation already certifies the original inner boundary's
embedding. The exact hole boundary supplies outer label injectivity.
The resulting paths reuse the same saved collar and ear filling.
-/
public theorem vertex_connection (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length) :
    Nonempty (CornerWalks.VertexConnection (caps.get hole).indexed.triangulation.faces) := by
  let geometry := (saved.2.2.get hole).geometry
  let localGeometry := geometry.localPreparation
  let separated := geometry.result
  let polygon := localGeometry.2.2.1
  let collar := localGeometry.2.2.2.2.val
  have embedded : InnerEmbedded polygon collar :=
    Eq.mp (congrArg (fun actual => InnerEmbedded polygon actual) geometry.result_collar)
      separated.1.property.2.2.2.2.1
  exact PreparedCapAt.vertex_connection (caps.get hole) (caps.boundaries.get hole) embedded

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
