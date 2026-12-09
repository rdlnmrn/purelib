module

public import Purelib.Curves.Superelliptic.Infinity.VertexPayments.Clock
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks.Ordered
public import Purelib.Curves.Superelliptic.Infinity.SourcePerimeter.CornerClocks.Lift
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Readings
import Purelib.Curves.Superelliptic.Branches.MeshBoundary.Frame
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Data.List.DependentProduct
import Purelib.Data.Rat.Fraction
import Purelib.Data.Vector.Dependent
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation

/-!
# Ordered corner contacts of the original signed parameter lift

Each scheduled rational endpoint retains its actual signed Point once.
All four original corner slots at that clock read the same value. A hit
retains both the exact positive-ray name and the decision for the original
native root. A positive comparison is a corner contact. Its incident
side transitions require the same moving lift on the neighboring spans.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {initial requested : Nat}

namespace CornerVisits

variable {extra : Option (List Rational)} {payment : OuterRadius retained extra}

/-- Transport the same signed endpoint cache to the certified hit at its own clock. -/
private def atHit {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (slot : Fin 4) (hit : CornerHit saved source slot endpoint.parameter) :
    ComponentPoint saved payment source coordinates sheet requested (cornerClockEndpoint saved source slot hit) :=
  entry.atParameter (cornerClockEndpoint_parameter saved source slot hit).symm

/-- The retained hit reference and the exact original signed owner comparison at its same clock. -/
@[expose] def Comparison {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (slot : Fin 4) (hit : CornerHit saved source slot endpoint.parameter) : Type _ :=
  let actual := entry.atParameter (cornerClockEndpoint_parameter saved source slot hit).symm
  let Lift := @CornerLift sheets curve prepared charts coefficients rows start retained neighborhoods
    higher movementStart saved extra payment source slot endpoint.parameter hit coordinates sheet requested
  (lift : Lift actual) ×
    let native := actual.nativeIndex actual.roots.degree.val rfl
    let original := ComponentPoint.Inputs.parameter actual.inputs native
    let name := (CoherentNamed.ofApproximation original.toApproximation).name
    let agrees := NamedEquivalent lift.2.1.val.toApproximation.toNamed name
    PSum agrees (agrees → False)

/-- One original slot is excluded at this clock or retains its actual signed comparison.

An agreeing name certifies the contact at the stated clock. The order of
incident collar sides remains unresolved at such a contact until the
moving incoming and outgoing lifts are compared.
-/
abbrev AtSlot {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (slot : Fin 4) : Type _ :=
  PSum (¬ CornerHit saved source slot endpoint.parameter)
    (PSigma fun hit : CornerHit saved source slot endpoint.parameter => Comparison entry slot hit)

/-- Classify an exact clock in one original corner slot using the same supplied signed Point. -/
private def prepareSlot {endpoint : Subdivision.Endpoint}
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (hits : CornerHits saved source) (slot : Fin 4) (higherPower : 2 ≤ curve.infinityBasePower) :
    AtSlot entry slot :=
  match hits.atClock slot endpoint.parameter with
  | .isFalse offRay => .inl offRay
  | .isTrue hit =>
      let actual := atHit entry slot hit
      let lift := @prepareCornerLift sheets curve prepared charts coefficients rows start retained neighborhoods
        higher movementStart saved extra payment source slot endpoint.parameter hit coordinates sheet requested
        actual higherPower
      let checked := @CornerLift.compareSigned sheets curve prepared charts coefficients rows start retained
        neighborhoods higher movementStart saved extra payment source slot endpoint.parameter hit coordinates sheet
        requested actual lift
      .inr ⟨hit, lift, checked⟩

end CornerVisits

namespace SourceVertexPayments

variable {branch : BranchPayments retained saved.radius} {bank : Fibres.ParameterBank saved requested}

set_option genInjectivity false in
/-- The ordered clock word with its original signed Point, q owner and four slot checks at each clock. -/
structure CornerVisitWord
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank) where
  /-- The ordered corner-hit table on the retained signed source occurrence. -/
  hits : CornerHits saved source
  /-- The distinct rational target endpoints read from the retained corner-hit table. -/
  targets : {value : List Subdivision.Endpoint // value = hits.targets}
  /-- The per-clock scheduled point, component point and four-slot classifications. -/
  entries : List.DependentProduct targets.val fun index =>
    let endpoint := targets.val.get index
    (cached : ScheduledPoint payments endpoint) ×
      (entry : {value : ComponentPoint saved saved.radius.payment source coordinates sheet requested endpoint //
        value = ScheduledPoint.point payments cached}) ×
      DependentVector fun slot : Fin 4 => CornerVisits.AtSlot entry.val slot

section Preparation

variable (curve prepared charts rows retained)

/-- Visit every distinct ordered clock of the supplied original signed occurrence and physical sheet.

Each distinct clock computes or reads its Point once. Its original
four-slot table then distinguishes ordinary-ray exclusion, another
native root, and a contact at the signed root. Coincident slots never
trigger another preparation of the endpoint cache.
-/
def prepareCornerVisits
    (payments : SourceVertexPayments saved branch source coordinates sheet initial requested bank)
    (higherPower : 2 ≤ curve.infinityBasePower) : CornerVisitWord payments :=
  let hits := prepareCornerHits saved source
  let targets := hits.targets
  ⟨hits, ⟨targets, rfl⟩, List.DependentProduct.ofFn targets fun index =>
    let cached := atScheduledClock curve prepared charts rows retained payments (targets.get index)
    let entry := ScheduledPoint.point payments cached
    ⟨cached, ⟨entry, rfl⟩, DependentVector.ofFn fun slot => CornerVisits.prepareSlot entry hits slot higherPower⟩⟩

end Preparation

end SourceVertexPayments

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
