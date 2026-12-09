module

public import Purelib.Curves.Superelliptic.Branches.Collars.Paid
public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.RequestFamily.Frame

/-! # Original source support of the installed selected collar caps -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.EnergyCollars

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Curve.RowPolynomials.BranchPolynomial

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {floor start : Nat} {requested : Rational}
  {sourceCaps : (index : Fin curve.polynomial.natDegree) → Cap neighborhoods index}
  {allowance slope reserve : Fin curve.polynomial.natDegree → Rational}

set_option cleanup.letToHave false in
/-- The actual retained collar cap inherits both sides of the selected density cap's original support payment.

The collar's cap equality identifies the same saved physical cap on
its original source envelope. The strict interior and necessary gap
are both read from the original selection.
-/
public theorem source_support_of_selections
    (positive : ∀ index, 0 < allowance index)
    {narrower : ∀ index,
      ((DensitySelection.prepareSelections rows sourceCaps floor allowance positive).get index).cap.radius ≤
        neighborhoods.capRadius index}
    (frame : DensitySelection.CapFrame
      (DensitySelection.prepareSelections rows sourceCaps floor allowance positive) narrower original)
    {prepared : LiftedMeshes frame.1.val.bank ⟨sheets, neighborhoods.sheetsPositive⟩}
    {realized : prepared.VertexPreparation}
    (saved : EnergyCollars realized frame.paidAt start requested slope reserve)
    (hole : Fin prepared.faces.holes.length) :
    let branch := (prepared.faces.holes[hole.val]'hole.isLt).index
    let physical := (saved.val.2.2.get hole).overlaps.cap
    physical.box.StrictInterior (sourceCaps branch).box ∧
      physical.radius ≤ Box.Interior.strictBoxGap physical.box (sourceCaps branch).box := by
  intro branch physical
  let envelope := (sourceCaps branch).box
  let support (cap : Cap neighborhoods branch) :=
    cap.box.StrictInterior envelope ∧ cap.radius ≤ Box.Interior.strictBoxGap cap.box envelope
  have selected := DensitySelection.prepareSelections_source_support (rows := rows)
    (sourceCaps := sourceCaps) (floor := floor) (allowance := allowance) positive branch
  exact Eq.mpr (congrArg support (saved.property hole).1) selected

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.LiftedMeshes.VertexPreparation.EnergyCollars
