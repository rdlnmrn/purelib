module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryComponents.ParameterBank
public import Purelib.Curves.Superelliptic.Infinity.Parameters
public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.HigherPower
public import Purelib.Curves.Superelliptic.Infinity.FibreMatching.Reciprocal
public import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Nat.Positive
import Purelib.LinearAlgebra.Gaussian.Energy

/-!
# Matching and realization types of the original parameter row

These are the types projected from the same saved point, matching,
q-budget and fibre. Their reduction keeps the original branch indices.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.Fibres.ParameterRow

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open OuterRadius
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

universe u

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart} {requested : Nat}

/-- The retained ordinary matching family of this actual global row. -/
@[expose] def Matching {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) :
    saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _ :=
  (fun {family : saved.payment.Parameters raw.1.val raw.1.property.2 requested → Type _}
    (_original : Sigma family) => family) raw.2

/-- The complete supplied reciprocal fibre type of this original parameter row. -/
@[expose] def Fibre {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested) {degree : Nat.Positive.RootDegree}
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹) : Type _ :=
  ParameterBudget.FibreAt budget raw.1.val⁻¹ lower

/-- The branch data indexed by the actual raw row's point, degree and whole reciprocal fibre. -/
@[expose] def Data {index : Fin saved.sources.keys.length}
    (raw : BoundaryGrid.Fibre saved index requested)
    (parameters : saved.payment.Parameters raw.1.val raw.1.property.2 requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (fibre : Fibre raw budget lower) : Type _ :=
  ParameterData saved.payment raw.1.val raw.1.property.2 parameters degree budget lower fibre

/-- Eliminate the original matching and realization against the same supplied whole q fibre.

The reciprocal branch receives its retained input and frame entries.
The higher branch receives its saved roots, inputs and complete realization.
The result type is independent of the branch after those fields are supplied.
-/
@[expose] def eliminate {result : Type u}
    {index : Fin saved.sources.keys.length} (raw : BoundaryGrid.Fibre saved index requested)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree.val)
    (lower : saved.framed.bank.ambient.normSqBound⁻¹ ≤ normSq raw.1.val⁻¹)
    (fibre : Fibre raw budget lower) (data : Data raw raw.2.1 degree budget lower fibre)
    (linear : (one : curve.infinityBasePower = 1) →
      (inputs : saved.payment.ReciprocalInputs raw.1.val raw.1.property.2 one) →
      Matching raw (PSum.inl ⟨one, inputs⟩) →
      Data raw (PSum.inl ⟨one, inputs⟩) degree budget lower fibre → result)
    (higherBranch : (two : 2 ≤ saved.payment.power.val) →
      (roots : saved.payment.ParameterRoots raw.1.val raw.1.property.2 requested) →
      (inputs : roots.Inputs) →
      Matching raw (PSum.inr ⟨two, roots, inputs⟩) →
      Data raw (PSum.inr ⟨two, roots, inputs⟩) degree budget lower fibre → result) : result :=
  PSum.casesOn (motive := fun parameters =>
      Matching raw parameters → Data raw parameters degree budget lower fibre → result)
    raw.2.1
    (fun reciprocal =>
      PSigma.casesOn (motive := fun reciprocal =>
          Matching raw (PSum.inl reciprocal) →
          Data raw (PSum.inl reciprocal) degree budget lower fibre → result)
        reciprocal linear)
    (fun higherParameters =>
      PSigma.casesOn (motive := fun higherParameters =>
          Matching raw (PSum.inr higherParameters) →
          Data raw (PSum.inr higherParameters) degree budget lower fibre → result)
        higherParameters
        (fun two rootInputs =>
          Sigma.casesOn (motive := fun rootInputs =>
              Matching raw (PSum.inr ⟨two, rootInputs⟩) →
              Data raw (PSum.inr ⟨two, rootInputs⟩) degree budget lower fibre → result)
            rootInputs (higherBranch two)))
    raw.2.2 data

end BoundaryGrid.Fibres.ParameterRow
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
