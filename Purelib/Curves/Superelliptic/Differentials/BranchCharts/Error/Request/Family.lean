module

public import Purelib.Curves.Superelliptic.Differentials.BranchCharts.Error.Request
public import Purelib.Data.Vector.Dependent
import Purelib.Curves.Superelliptic.Charts.Branch.Cap.Support
import Purelib.Data.Nat.Order

/-! # Common-stage models on the retained selected branch caps -/

namespace Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensitySelection

open Purelib.Data
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Rational (Box)
open Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Branches.Neighborhoods (Cap)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {coefficients : GaussianVector curve.differentialDimension}
  {original : Branches.Neighborhoods curve} {floor : Nat}
  {sourceCaps : (index : Fin curve.polynomial.natDegree) → Cap original index}
  {allowance : Fin curve.polynomial.natDegree → Rational}
  {rows : curve.RowPolynomials coefficients}

/-- Select the physical caps of the supplied density requests once in original branch order.

Every entry keeps its exact source cap and the same common supplied
floor. The per-branch allowance drives the original spatial selector.
-/
public def prepareSelections (rows : curve.RowPolynomials coefficients)
    (sourceCaps : (index : Fin curve.polynomial.natDegree) → Cap original index)
    (floor : Nat) (allowance : Fin curve.polynomial.natDegree → Rational)
    (positive : ∀ index, 0 < allowance index) :
    DependentVector fun index => DensitySelection rows (sourceCaps index) floor (allowance index) :=
  DependentVector.ofFn fun index =>
    selectDensity rows (sourceCaps index) floor (allowance index) (positive index)

/-- The retained physical cap at each bounded branch already pays the gap inside its source cap.

The proof reads the radius from the saved selection vector. The original
source cap supplies the named support with its exact required width.
-/
public theorem prepareSelections_source_support (positive : ∀ index, 0 < allowance index)
    (index : Fin curve.polynomial.natDegree) :
    let physical := ((prepareSelections rows sourceCaps floor allowance positive).get index).cap
    physical.box.StrictInterior (sourceCaps index).box ∧
      physical.radius ≤ Box.Interior.strictBoxGap physical.box (sourceCaps index).box := by
  intro physical
  let select (current : Fin curve.polynomial.natDegree) :
      DensitySelection rows (sourceCaps current) floor (allowance current) :=
    selectDensity rows (sourceCaps current) floor (allowance current) (positive current)
  let read (entry : DensitySelection rows (sourceCaps index) floor (allowance index)) := entry.cap.radius * 2
  have retained : physical.radius * 2 = read (select index) :=
    congrArg read (DependentVector.ofFn_get select index)
  exact physical.strict_support_of_twice_radius_le (sourceCaps index)
    (retained.trans_le (selectDensity_twice_radius_le rows (sourceCaps index) floor (allowance index) (positive index)))

/-- The center models and their common stage on the original cap selections.

Every model reads the same selected cap center, and each bound uses that
cap's retained parameter box and its original allowance.
-/
@[expose] public def Models
    (selections : DependentVector fun index => DensitySelection rows (sourceCaps index) floor (allowance index)) :
    Type _ :=
    (stage : {value : Nat // floor ≤ value ∧ ∀ index, (selections.get index).stage ≤ value}) ×
      {models : DependentVector fun index =>
        rows.BranchPolynomial (selections.get index).cap.center.coordinate stage.val //
        ∀ index, (models.get index).errorBound (selections.get index).cap.box ≤ allowance index}

/-- Prepare each selected original cap's center model once at the common paid stage.

The stage is the maximum of the retained requests and their common
floor. Each model uses its selected cap's original stored center and
pays that cap's requested density allowance on the same cap box.
-/
public def prepareModels
    (selections : DependentVector fun index => DensitySelection rows (sourceCaps index) floor (allowance index)) :
    Models selections := by
  let weight (index : Fin curve.polynomial.natDegree)
      (paid : DensitySelection rows (sourceCaps index) floor (allowance index)) := paid.stage
  let stage := max floor (selections.maximum weight)
  have later (index : Fin curve.polynomial.natDegree) : (selections.get index).stage ≤ stage :=
    (DependentVector.get_le_maximum weight selections index).trans (Nat.Order.le_max_right floor _)
  let models := selections.mapValues
    (target := fun _ paid => rows.BranchPolynomial paid.cap.center.coordinate stage)
    fun _ paid => rows.prepareBranchPolynomial paid.cap.center.coordinate stage
  exact ⟨⟨stage, Nat.Order.le_max_left floor _, later⟩,
    models, fun index => (selections.get index).errorBound_le (later index) (models.get index)⟩

end Purelib.Curves.Superelliptic.Curve.RowPolynomials.BranchPolynomial.DensitySelection
