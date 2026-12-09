module

import Purelib.Curves.Superelliptic.Infinity.PaidVertices.InteriorCuts
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Word
public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Transport
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Charts.Infinity.Components
import Purelib.Curves.Superelliptic.Infinity.PaidVertices.Points
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Preparation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeStep.Fields
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Move

/-!
# Native target readback at the interior cut of a paid word

The retained q-depth search pays the actual incoming cut displacement
at the original native allowance. The original native-step producer
then compares the stored signed Points using the cut's supplied move.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentSampling.PaidVertices

open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power (Frame)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat} {degree : Nat.Positive.RootDegree}
  {budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
    (saved.framed.bank.radius ^ 2)⁻¹ degree}

variable (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
  (vertices : PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
    (sheet := sheet) radius branch initial requested degree budget)

/-- The original signed source Point of the supplied paid word. -/
abbrev anchor
    : ComponentPoint saved radius.payment source coordinates sheet requested Subdivision.Endpoint.first :=
  vertices.endpoints.val.1

/-- The original reciprocal parameter function retained before the q-depth search. -/
abbrev parameterAt : Rational → Canonical :=
  vertices.parameter.val

/-- The original native allowance and its complete retained payment. -/
abbrev nativePayment : ComponentPoint.NativePayment (anchor radius branch vertices) degree budget :=
  vertices.native

local notation "anchorPoint" => anchor radius branch vertices
local notation "anchorDegree" => degree_read radius branch vertices
local notation "paidParameter" => parameterAt radius branch vertices
local notation "parameterRead" => parameter_read radius branch vertices
local notation "parameterLower" => ComponentPoint.parameter_lower paidParameter parameterRead

/-- Use the original paid edge allowance for two ordered Points in its signed subspan.

Both native fibres, their retained Point identities, and the supplied
move keep the exact original affine source and common chart anchor.
The same prepared pair retains its selected chord and observation payment.
-/
def prepareNativeSubspanStepWithChord
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom Subdivision.Endpoint.first (targets radius branch vertices))
    {firstClock : Subdivision.Endpoint}
    (first : ComponentPoint saved radius.payment source coordinates sheet requested firstClock)
    (firstFibre : ParameterBudget.Fibre budget paidParameter parameterLower firstClock)
    (firstOriginal : ComponentPoint.NativeStep.OriginalFrame anchorPoint degree anchorDegree first budget
      paidParameter parameterRead parameterLower firstFibre)
    {middle : Subdivision.Endpoint}
    (inside : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget paidParameter parameterRead middle)
    (leftInside : edge.left.parameter ≤ firstClock.parameter)
    (ordered : firstClock.parameter ≤ middle.parameter) (rightInside : middle.parameter ≤ edge.right.parameter)
    (moving : Frame.Move firstFibre.frame inside.2.val.frame)
    (firstComponent : first.component = (anchorPoint).component)
    (insideComponent : inside.1.component = (anchorPoint).component) :
    (step : ComponentPoint.NativeStep anchorPoint degree anchorDegree first inside.1 budget
      paidParameter parameterLower firstFibre inside.2.val moving) ×
    {chord : ComponentPoint.NativeStep.PaidParameterChord first.boundaryParameter inside.1.boundaryParameter
      firstFibre inside.2.val moving
      (first.nativeIndex degree ((first.roots.degree_eq (anchorPoint).roots).trans anchorDegree))
      (nativePayment radius branch vertices).allowance requested initial initial requested //
      chord.2.CoveredAt step.floor} :=
  ComponentPoint.prepareNativeStepWithChord saved coordinates sheet requested anchorPoint degree anchorDegree
    first inside.1 budget (nativePayment radius branch vertices) paidParameter parameterRead parameterLower
    firstFibre inside.2.val firstOriginal inside.original moving
    firstComponent insideComponent
    (subspan_native_displacement radius branch vertices edge member
      (first := firstClock) (last := middle) leftInside ordered rightInside).le
    requested initial initial requested requested requested

/-- Prepare the incoming cut move for the original paid signed point of any ramification divisor.

The original component law at any clock identifies both actual Points
with the saved anchor. The supplied move, consecutive edge occurrence,
native allowance and both complete original fibre frames remain the same.
The resulting native readback identifies the moved target with the
interior Point’s independently selected ordinary sheet.
-/
def prepareInteriorNativeStepAtClock
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom Subdivision.Endpoint.first (targets radius branch vertices))
    (first : ComponentPoint saved radius.payment source coordinates sheet requested edge.left)
    (firstFibre : ParameterBudget.Fibre budget paidParameter parameterLower edge.left)
    (firstOriginal : ComponentPoint.NativeStep.OriginalFrame anchorPoint degree anchorDegree first budget
      paidParameter parameterRead parameterLower firstFibre)
    {middle : Subdivision.Endpoint}
    (inside : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget paidParameter parameterRead middle)
    (before : edge.left.parameter < middle.parameter) (after : middle.parameter < edge.right.parameter)
    (moving : Frame.Move firstFibre.frame inside.2.val.frame) :
    ComponentPoint.NativeStep anchorPoint degree anchorDegree first inside.1 budget
      paidParameter parameterLower firstFibre inside.2.val moving :=
  (prepareNativeSubspanStepWithChord radius branch vertices edge member first firstFibre firstOriginal
    inside (Basic.le_refl _) before.le after.le moving (point_component radius branch vertices first)
    (point_component radius branch vertices inside.1)).1

/-- Prepare the original singleton-component incoming cut comparison with its retained ramification witness. -/
def prepareInteriorNativeStep
    (edge : Subdivision.ParameterEdge)
    (member : edge ∈ Subdivision.parameterEdgesFrom Subdivision.Endpoint.first (targets radius branch vertices))
    (first : ComponentPoint saved radius.payment source coordinates sheet requested edge.left)
    (firstFibre : ParameterBudget.Fibre budget paidParameter parameterLower edge.left)
    (firstOriginal : ComponentPoint.NativeStep.OriginalFrame anchorPoint degree anchorDegree first budget
      paidParameter parameterRead parameterLower firstFibre)
    {middle : Subdivision.Endpoint}
    (inside : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget paidParameter parameterRead middle)
    (before : edge.left.parameter < middle.parameter) (after : middle.parameter < edge.right.parameter)
    (moving : Frame.Move firstFibre.frame inside.2.val.frame) (one : curve.ramificationDivisor = 1) :
    ComponentPoint.NativeStep anchorPoint degree anchorDegree first inside.1 budget
      paidParameter parameterLower firstFibre inside.2.val moving :=
  (prepareNativeSubspanStepWithChord radius branch vertices edge member first firstFibre firstOriginal
    inside (Basic.le_refl _) before.le after.le moving
    (prepared.components.component_eq_of_ramification_one one first.component (anchorPoint).component)
    (prepared.components.component_eq_of_ramification_one one inside.1.component (anchorPoint).component)).1

end BoundaryGrid.ComponentSampling.PaidVertices
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
