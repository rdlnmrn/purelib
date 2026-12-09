module

public import Purelib.Curves.Superelliptic.Branches.Caps.Origins.Placement
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Installation.Indexed
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # Indexed incidence of the original placed branch cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation (PreparedCapAt)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- Placed refinements retain exactly the original saved cap bank. -/
public abbrev PlacedOrigins (caps : Caps saved fine fineRealized) : Type 1 :=
  DependentVector (fun hole => OriginRow caps hole (caps.get hole))

set_option cleanup.letToHave false in
/-- An indexed cap retains its exact placed mesh and the opposite of its original fine hole word. -/
@[expose] public def IndexedOriginRow (caps : Caps saved fine fineRealized)
    (hole : Fin prepared.faces.holes.length) (placed : OriginRow caps hole (caps.get hole)) : Type :=
  let row := saved.2.2.get hole
  PreparedCapAt.IndexedOriginOnBoundary
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole) (caps.boundaries.get hole) placed

set_option cleanup.letToHave false in
/-- Index the same stored face vector and retain the original seam comparison with the indexed cap. -/
private def indexOriginRow (caps : Caps saved fine fineRealized)
    (hole : Fin prepared.faces.holes.length) (placed : OriginRow caps hole (caps.get hole)) :
    IndexedOriginRow caps hole placed :=
  let row := saved.2.2.get hole
  PreparedCapAt.indexOriginOnBoundary
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) (caps.get hole) (caps.boundaries.get hole) placed

/-- The indexed family keeps the exact original placed cap at every bounded hole. -/
public abbrev IndexedOriginRows (caps : Caps saved fine fineRealized) (origins : PlacedOrigins caps) : Type 1 :=
  DependentVector (fun hole => IndexedOriginRow caps hole (origins.get hole))

set_option cleanup.letToHave false in
/-- Index each original placed cap once by traversing the actual placed spine.

This materializes only its ordered triangle list. The face vector
and complete incidence are retained from the supplied cap.
-/
public def indexOriginRows (caps : Caps saved fine fineRealized) (origins : PlacedOrigins caps) :
    IndexedOriginRows caps origins :=
  origins.mapValues (target := IndexedOriginRow caps) (indexOriginRow caps)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
