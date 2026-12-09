module

public import Purelib.Curves.Superelliptic.Branches.Caps
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Branches.Punctures.BranchIndices
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Data.Fin.Bijection.Basic
import Purelib.Data.Rat.Fraction.Field

/-! # Sum of reserved losses over the original branch indices -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Bijection)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Framed (ChartDomains)
open PuncturedFaces.CellMeshes.Refinement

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

/-- Summing the reserved loss over the actual native cap rows pays each original branch exactly once. -/
public theorem reserved_rows_sum_eq (caps : Caps saved fine fineRealized)
    (reserve : Fin curve.polynomial.natDegree → Rational) :
    let branch (row : Fin caps.counts.count) :=
      let hole := Fin.cast caps.counts.count_eq row
      (prepared.faces.holes[hole.val]'hole.isLt).index
    sumFin (fun row => reserve (branch row)) = sumFin reserve := by
  intro branch
  let castRows := Bijection.cast caps.counts.count_eq
  let branches := prepared.faces.branchIndices
  let indices := Bijection.comp branches castRows
  have indexed (row : Fin caps.counts.count) : indices.forward row = branch row :=
    (Bijection.comp_forward branches castRows row).trans
      ((congrArg branches.forward (Bijection.cast_forward caps.counts.count_eq row)).trans
        (prepared.faces.branchIndices_forward (Fin.cast caps.counts.count_eq row)))
  exact (sumFin_congr fun row => congrArg reserve (indexed row).symm).trans
    (sumFin_bijection indices reserve)

end LiftedMeshes.VertexPreparation.Collars.Caps
end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
