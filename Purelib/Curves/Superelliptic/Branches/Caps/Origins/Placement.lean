module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Curves.Superelliptic.Branches.CollarFilling.Origin.Installation.Family
import Purelib.Curves.Superelliptic.Branches.Collars.Labels
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # The same saved collar rows with distinct installed origins -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement
open Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps.ParameterPath.Polygon
open Collar.SeparatedBalancedPreparation (PreparedCapAt preparePlacedOriginCap)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation} {start : Nat} {requested : Rational}
  {squareAt : Fin prepared.faces.holes.length → Box}
  {saved : realized.Collars start requested squareAt} {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

set_option cleanup.letToHave false in
/-- One actual cap refines its inner ear and places its origin at its saved row index.

The common prefix is the original ordinary and cap label bank. The
selected new label uses exactly the original bounded hole's family cast.
-/
@[expose] public def OriginRow (caps : Caps saved fine fineRealized) (hole : Fin prepared.faces.holes.length)
    (cap : CapRow saved fine fineRealized caps.counts hole) : Type :=
  let row := saved.2.2.get hole
  PreparedCapAt.PlacedOriginInsertion
    (path := row.geometry.retainedPath)
    (polygon := row.geometry.polygon)
    (collar := row.geometry.collar) cap (Fin.cast caps.counts.count_eq.symm hole)

set_option cleanup.letToHave false in
/-- Refine and place one supplied saved cap at exactly its original hole. -/
private def prepareOriginRow (caps : Caps saved fine fineRealized) (atLeastTwo : 2 ≤ sheets)
    (hole : Fin prepared.faces.holes.length) (cap : CapRow saved fine fineRealized caps.counts hole) :
    OriginRow caps hole cap :=
  let row := saved.2.2.get hole
  preparePlacedOriginCap row.geometry cap atLeastTwo (Fin.cast caps.counts.count_eq.symm hole)

set_option cleanup.letToHave false in
/-- Prepare each origin once by traversing the original stored cap spine.

Each result retains its own supplied cap, exact located ear insertion,
and placed mesh. The original indices assign one more shared label to
each row after the same unchanged old prefix.
-/
public def prepareOriginRows (caps : Caps saved fine fineRealized) (atLeastTwo : 2 ≤ sheets) :
    DependentVector (fun hole => OriginRow caps hole (caps.get hole)) :=
  caps.2.2.mapValues (target := OriginRow caps) (prepareOriginRow caps atLeastTwo)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars.Caps
