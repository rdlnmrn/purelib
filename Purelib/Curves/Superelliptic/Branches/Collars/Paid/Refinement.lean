module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
public import Purelib.Curves.Superelliptic.Branches.Collars.Refinement
import Purelib.Curves.Superelliptic.Branches.Mesh.Vertices

/-! # The original cap and ordinary model geometry at the selected paid radii -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars

open Purelib.Data
open Purelib.Geometry.Rational (Box)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- Prepare the shared ordinary model geometry from the actual saved selected collar rows. -/
private def prepareSelectedModelGeometry
    {domains : ChartDomains original}
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    {squareAt : Fin prepared.faces.holes.length → Box}
    {start : Nat} {requested : Rational} (saved : realized.Collars start requested squareAt)
    (current modelStart : Nat) :
    (scalars : ModelScalars prepared) × ModelGeometry saved scalars current modelStart :=
  let polynomial := curve.polynomial
  let scalars := prepareModelScalars prepared polynomial rfl
  ⟨scalars, prepareModelGeometry prepared realized saved scalars atLeastTwo current modelStart⟩

/-- Prepare the actual original collars and shared ordinary model geometry on the selected paid caps.

The same retained collar bank first reads each selected cap's own cell
payment. One common depth extension then uses the stored collar depths
and original model source bounds to construct the real caps and models.
-/
public def prepareModelCollarsAtCaps (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (start : Nat) (requested : Rational) (positive : 0 < requested) (current modelStart : Nat) :
    let branch := fun (hole : Fin prepared.faces.holes.length) => (prepared.faces.holes[hole.val]'hole.isLt).index
    let squareAt := fun hole => (paid (branch hole)).cap.box
    (saved : {saved : realized.Collars start requested squareAt //
      ∀ hole, (saved.2.2.get hole).overlaps.cap = (paid (branch hole)).cap}) ×
    (scalars : ModelScalars prepared) × ModelGeometry saved.val scalars current modelStart :=
  let saved := prepareCollarsAtCaps domains prepared realized paid start requested positive
  ⟨saved, prepareSelectedModelGeometry prepared realized atLeastTwo saved.val current modelStart⟩

set_option cleanup.letToHave false in
/-- Prepare the original selected cap and ordinary geometry at depths paying the individual signed reserves.

The existing shared extension consumes the same selected collars and their
actual depths. Each strict reserve is retained with the cap equality for
the original branch, before the common Models are built.
-/
public def prepareModelCollarsAtCapsForEnergy (domains : ChartDomains original)
    (prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩)
    (realized : prepared.VertexPreparation) (atLeastTwo : 2 ≤ sheets)
    (paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index)
    (start : Nat) (requested : Rational) (positive : 0 < requested) (current modelStart : Nat)
    (slope reserve : Fin curve.polynomial.natDegree → Rational)
    (slopeNonnegative : ∀ branch, 0 ≤ slope branch) (reservePositive : ∀ branch, 0 < reserve branch) :
    (saved : EnergyCollars realized paid start requested slope reserve) ×
    (scalars : ModelScalars prepared) × ModelGeometry saved.val scalars current modelStart :=
  let saved := prepareCollarsAtCapsForEnergy domains prepared realized paid start requested positive
    slope reserve slopeNonnegative reservePositive
  ⟨saved, prepareSelectedModelGeometry prepared realized atLeastTwo saved.val current modelStart⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
