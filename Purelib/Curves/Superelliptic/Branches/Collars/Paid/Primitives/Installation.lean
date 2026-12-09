module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid.Primitives.Source
public import Purelib.Curves.Superelliptic.Branches.Caps.Primitives
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box

/-! # Installation of paid branch primitives on their actual cap rows -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original}
  {prepared : LiftedMeshes domains.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
  {realized : prepared.VertexPreparation}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {stage start : Nat}
  {requested : Rational}

namespace PaidBranchPrimitives

variable {paid : (index : Fin curve.polynomial.natDegree) → domains.CapPayment index}
  {saved : realized.Collars start requested
    (fun hole => (paid (prepared.faces.holes[hole.val]'hole.isLt).index).cap.box)}
  {fine : saved.Refinement}
  {fineRealized : prepared.VertexPreparation ⟨prepared.cells.depth + fine.1, fine.2.val⟩}

/-- Retag a stored primitive on the original physical cap in the selected collar row. -/
private def entryAt (bank : PaidBranchPrimitives paid rows stage)
    (hole : Fin prepared.faces.holes.length)
    (retained : (saved.2.2.get hole).overlaps.cap = (paid (prepared.faces.holes[hole.val]'hole.isLt).index).cap) :
    BranchPrimitiveOn (saved.2.2.get hole).overlaps.cap rows stage :=
  onEqualCap retained (bank.get (prepared.faces.holes[hole.val]'hole.isLt).index)

set_option cleanup.letToHave false in
/-- Install the retained branch primitives on their exact original selected cap rows.

The existing collar payment equates each actual physical cap with the
branch cache's cap. Transport retains the whole primitive without
recomputing its polynomial, box ceiling or center model.
-/
public def install (bank : PaidBranchPrimitives paid rows stage) (caps : Caps saved fine fineRealized)
    (retained : ∀ hole,
      (saved.2.2.get hole).overlaps.cap = (paid (prepared.faces.holes[hole.val]'hole.isLt).index).cap) :
    caps.BranchPrimitives rows stage :=
  DependentVector.ofFn fun hole => entryAt bank hole (retained hole)

set_option cleanup.letToHave false in
/-- The actual installed primitive has precisely the pre-geometry slope on the same envelope. -/
public theorem install_slope (bank : PaidBranchPrimitives paid rows stage) (caps : Caps saved fine fineRealized)
    (retained : ∀ hole, (saved.2.2.get hole).overlaps.cap = (paid (prepared.faces.holes[hole.val]'hole.isLt).index).cap)
    (hole : Fin prepared.faces.holes.length) (envelope : Box) :
    Bounds.Box.denseLipschitzBound ((bank.install caps retained).get hole).primitive.value envelope =
      bank.slope envelope (prepared.faces.holes[hole.val]'hole.isLt).index := by
  let read (entry : BranchPrimitiveOn (saved.2.2.get hole).overlaps.cap rows stage) := entry.2.value
  have same : (bank.install caps retained).get hole = entryAt bank hole (retained hole) :=
    DependentVector.ofFn_get (fun position => entryAt bank position (retained position)) hole
  have retainedValue := congrArg read same
  let original := bank.get (prepared.faces.holes[hole.val]'hole.isLt).index
  have selectedValue := onEqualCap_value (retained hole) original
  exact congrArg (fun polynomial => Bounds.Box.denseLipschitzBound polynomial envelope)
    (retainedValue.trans selectedValue)

end PaidBranchPrimitives

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.Collars
