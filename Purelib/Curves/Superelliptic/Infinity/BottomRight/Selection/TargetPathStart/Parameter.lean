module

public import Purelib.Curves.Superelliptic.Infinity.BottomRight.Selection.Target.Affine
public import Purelib.Curves.Superelliptic.Infinity.OrbitAnchor.PaidSample.Images
import Purelib.Approximation.Gaussian.Geometric

/-!
# The original parameter at the start of the bottom-right rim path

The retained paid sample determines the original start query. The selected
root provides its reference program in the same inverse-coordinate bank.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Charts.Infinity.Attachment.OwnerCorrespondence (Anchored ComponentAnchorOrdinary)
open Purelib.Geometry.Gaussian.UnitCircle
open Purelib.Geometry.Rational
open Purelib.RootIsolation.Progressive.Power.Unit.Circuit.Loop
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

namespace SourcePayments.Radial.BottomRightSelection

open OrbitFrameAnchor.PaidSample (rimStart)

variable {sheets : Nat} {input : CoprimeCurve sheets} {prepared : RootProducts input.toCurve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector input.toCurve.differentialDimension}
  {rows : input.toCurve.RowPolynomials coefficients} {start : Nat} {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods input.toCurve} {higher : 1 < input.toCurve.polynomial.natDegree}
  {movementStart : Nat} {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {initial requested : Nat} {payments : SourcePayments saved initial requested}
  {lower : Prepared.SourceOutputs prepared.components.loop (Quarter.unitCircuitMultiplier .fourth)}
  {cache : Prepared.SourceOutputs.ToEnd lower} {index : Fin input.toCurve.rootDegree.value}
  {normalization : Prepared.SourceOutputs.NormalizedToEnd lower cache index} {samplerStart bankStart : Nat}
  {bankBox : Box}

/-- The paid sample of the original bottom-right selection at the start of the rim path.

The sample retains the selected header, program, witness and paid floor of
the same component.
-/
@[expose] public def RimStartSample
    (component : Fin prepared.components.components.length)
    (selection : BottomRightSelection payments (ComponentCoordinates.baseOwner prepared component)
      lower cache index normalization samplerStart bankStart)
    {anchored : {value : Anchored input (ComponentCoordinates.baseOwner prepared component) //
      value.val.loop = prepared.components.loop}}
    (middle : {value : Box // saved.payment.box.StrictInterior value ∧
      value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected
        (ComponentCoordinates.baseOwner prepared component))}) : Type :=
  let sheet := ComponentCoordinates.baseOwner prepared component
  let target := anchorSelectionTarget payments sheet lower cache index normalization
    samplerStart bankStart selection
  let program := anchorSelectionSampler payments sheet lower cache index normalization
    samplerStart bankStart selection
  let witness := anchorSelectionWitness payments sheet lower cache index normalization
    samplerStart bankStart selection
  let floor := anchorSelectionFloorIndex payments sheet lower cache index normalization
    samplerStart bankStart selection
  OrbitFrameAnchor.PaidSample target program witness floor bankStart
    (Deck.Orbit.box prepared.components.loop.phase.phase.selected sheet)
    bankBox middle anchored.val.val.point.re

set_option cleanup.letToHave false in
/-- Identify the original path start with the selected bottom-right reference program. -/
public def pathStartParameter
    (component : Fin prepared.components.components.length)
    (selection : BottomRightSelection payments (ComponentCoordinates.baseOwner prepared component)
      lower cache index normalization samplerStart bankStart)
    {anchored : {value : Anchored input (ComponentCoordinates.baseOwner prepared component) //
      value.val.loop = prepared.components.loop}} {contactStart : Nat}
    (contact : ComponentAnchorOrdinary prepared.components anchored contactStart)
    (middle : {value : Box // saved.payment.box.StrictInterior value ∧
      value.StrictInterior (Deck.Orbit.box prepared.components.loop.phase.phase.selected
        (ComponentCoordinates.baseOwner prepared component))})
    (sample : RimStartSample (bankBox := bankBox) component selection (anchored := anchored) middle) :
    Equivalent (rimStart (input := input) (prepared := prepared) (saved := saved)
      (sheet := ComponentCoordinates.baseOwner prepared component) (middle := middle) contact sample).toApproximation
      selection.targetReference.toApproximation :=
  OrbitFrameAnchor.PaidSample.toRimInput_start_parameter
    (input := input) (prepared := prepared) (saved := saved)
    (sheet := ComponentCoordinates.baseOwner prepared component)
    (selection := anchorSelectionWitness payments (ComponentCoordinates.baseOwner prepared component)
      lower cache index normalization samplerStart bankStart selection) contact sample

end SourcePayments.Radial.BottomRightSelection
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
