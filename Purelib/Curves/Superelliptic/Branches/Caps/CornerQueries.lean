module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Primitive.CornerBank
import Purelib.Curves.Superelliptic.Branches.Collars.Labels

/-! Materialized corner-query banks over the original saved collar-cap family. -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}

namespace LiftedMeshes.VertexPreparation.Collars

variable {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Fraction.Rational}

namespace Caps

open Collar.SeparatedBalancedPreparation (FaceQuery)

variable {squareAt : Fin prepared.faces.holes.length → Geometry.Rational.Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- Each original hole retains the corner-query bank of its exact saved cap and chart geometry. -/
@[expose] public def CornerBanks (caps : Caps saved fine fineRealized) : Type 5 :=
  DependentVector fun hole : Fin prepared.faces.holes.length =>
    FaceQuery.CornerBank (saved.2.2.get hole).geometry (caps.get hole)

/-- Materialize one corner-query bank per original saved cap at the retained hole count.

Each callback reads its own original collar geometry and cap once.
Only the dimension transports through the retained hole-count identity.
-/
public def prepareCornerBanks (caps : Caps saved fine fineRealized) : caps.CornerBanks :=
  let count := caps.counts.count
  let count_eq := caps.counts.count_eq
  let entries := DependentVector.ofFn (size := count) fun index =>
    let hole := Fin.cast count_eq index
    let geometry := (saved.2.2.get hole).geometry
    let cap := caps.get hole
    FaceQuery.prepareCornerBank geometry cap
  DependentVector.cast count_eq entries

namespace CornerBanks

/-- Read the exact stored query bank at the saved cap's original bounded hole. -/
public def get {caps : Caps saved fine fineRealized} (banks : caps.CornerBanks)
    (hole : Fin prepared.faces.holes.length) :
    FaceQuery.CornerBank (saved.2.2.get hole).geometry (caps.get hole) :=
  DependentVector.get banks hole

end CornerBanks

end Caps
end LiftedMeshes.VertexPreparation.Collars
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
