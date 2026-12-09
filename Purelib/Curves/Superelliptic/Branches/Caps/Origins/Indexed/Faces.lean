module

public import Purelib.Curves.Superelliptic.Branches.Caps.Origins.Indexed
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # Reading the original indexed cap faces at their saved hole -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

namespace IndexedOriginRows

variable {caps : Caps saved fine fineRealized} {origins : PlacedOrigins caps}

set_option cleanup.letToHave false in
/-- Read the same paired list and indexed cap at a native saved hole. -/
@[expose] public def dataAtHole (rows : IndexedOriginRows caps origins) (hole : Fin prepared.faces.holes.length) :
    let total := caps.counts.total + caps.counts.count
    (triangles : List (Stokes.OrientedTriangle (fineRealized.vertices.count + total))) ×
      BoundaryCaps.Indexed triangles :=
  (DependentVector.get rows hole).val

/-- Read the native indexed data at the hole selected by the original family cast. -/
private def data (rows : IndexedOriginRows caps origins) (family : Fin caps.counts.count) :
    let total := caps.counts.total + caps.counts.count
    (triangles : List (Stokes.OrientedTriangle (fineRealized.vertices.count + total))) ×
      BoundaryCaps.Indexed triangles :=
  rows.dataAtHole (Fin.cast caps.counts.count_eq family)

/-- Read the actual indexed block's ordered triangles at the original family index. -/
public def triangles (rows : IndexedOriginRows caps origins) (family : Fin caps.counts.count) :
    List (Stokes.OrientedTriangle (fineRealized.vertices.count + (caps.counts.total + caps.counts.count))) :=
  (rows.data family).1

/-- Read the same saved indexed cap without preparing another mesh. -/
public def indexed (rows : IndexedOriginRows caps origins) (family : Fin caps.counts.count) :
    BoundaryCaps.Indexed (rows.triangles family) :=
  (rows.data family).2

/-- The family index reads the boundary of the same selected indexed cap. -/
public theorem indexed_boundary_readback (rows : IndexedOriginRows caps origins) (family : Fin caps.counts.count) :
    (rows.indexed family).triangulation.boundary =
      (rows.dataAtHole (Fin.cast caps.counts.count_eq family)).2.triangulation.boundary := (rfl)

end IndexedOriginRows

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
