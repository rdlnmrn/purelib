module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Construction.Header
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Nat.Positive
import Purelib.Curves.Superelliptic.Infinity.Parameters.Realization.Reciprocal
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Observation

/-!
# Reciprocal boundary point construction

The original signed observation uses the supplied reciprocal matching.
Its retained header reads the same degree, complete q fibre and name entries.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.RootIsolation.Power (Frame)

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

section ComponentPointProducer

variable (curve prepared charts rows retained)

namespace ComponentPoint

/-- Assemble one reciprocal Point from its same retained observation and original realization.

All eight original fields are supplied values or their original cheap
reciprocal tags. The complete signed comparison, observation and q-frame
realization are retained together with the same parameter input bank.
-/
private def ofReciprocal
    {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients) {start : Nat}
    (retained : ReciprocalPreparation charts rows start)
    {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint)
    (point : Point saved payment source endpoint) (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point.val point.property.2 one)
    (matched : ReciprocalInputs.FibreMatchingAt inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    (readings : Readings (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) (endpoint := endpoint))
    (compared : Compared (point := point) (requested := requested)
      (PSum.inl ⟨one, degree⟩) (ULift.up inputs) matched readings)
    (observation : Observation (point := point) (requested := requested)
      (PSum.inl ⟨one, degree⟩) (ULift.up inputs) matched readings compared)
    (realization : Realization (point := point) (requested := requested)
      (PSum.inl ⟨one, degree⟩) (ULift.up inputs)) :
    ComponentPoint saved payment source coordinates sheet requested endpoint :=
  ComponentPoint.mk point (PSum.inl ⟨one, degree⟩) (ULift.up inputs) matched readings compared observation realization

end ComponentPoint

/-- Add the actual reciprocal signed observation to the same supplied ordinary and q-fibre caches.

The actual reciprocal inputs, ordinary matching, whole q fibre and
original occurrence-name entries are supplied as retained values. Only
the signed samples and normalization are prepared. The same bank, budget
and entries stay in the Point realization field without another root,
input, frame or occurrence-name preparation.
-/
def prepareReciprocalComponentPoint
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint)
    (point : ComponentPoint.Point saved payment source endpoint)
    (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point.val point.property.2 one)
    (matched : ReciprocalInputs.FibreMatchingAt inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    {lowerBound ceiling : Rational} (budget : ParameterBudget lowerBound ceiling degree.val)
    {paid : lowerBound ≤ normSq point.val⁻¹} (fibre : ParameterBudget.FibreAt budget point.val⁻¹ paid)
    (entries : OuterRadius.ReciprocalInputs.FrameEntries inputs fibre) :
    ComponentPoint saved payment source coordinates sheet requested endpoint := by
  let roots : ComponentPoint.Roots (requested := requested) point := PSum.inl ⟨one, degree⟩
  let liftedInputs : ComponentPoint.Inputs (point := point) roots := ULift.up inputs
  let occurrence := saved.occurrences.get source
  let readings := Occurrence.samples saved.meshes.cells saved.meshes.refined occurrence coordinates
    sheet endpoint.parameter endpoint.inside
  let compared := ReciprocalInputs.FibreMatchingAt.compareSignedSamples matched readings point.property.1
  let observation : ComponentPoint.Observation (point := point) (requested := requested)
      roots liftedInputs matched readings compared :=
    ComponentPoint.Observation.ofReciprocal curve prepared charts rows retained saved payment source coordinates
      sheet requested endpoint point one inputs matched degree readings compared
  let realization : ComponentPoint.Realization (point := point) (requested := requested) roots liftedInputs :=
    ⟨lowerBound, ceiling, budget, paid, fibre, entries⟩
  exact ComponentPoint.ofReciprocal curve prepared charts rows retained saved payment source coordinates sheet
    requested endpoint point one inputs matched degree readings compared observation realization

end ComponentPointProducer

section ComponentPointHeaderReadbacks

variable (curve prepared charts rows retained)

/-- The reciprocal constructor retains its exact supplied input and full q-realization header.

The original scalar branch, positive degree and ULift input cache remain
unchanged. Its same lower bound, ceiling, budget, paid proof, complete
FibreAt and FrameEntries form the retained realization; no preparation is
called by this field readback.
-/
theorem prepareReciprocalComponentPoint_cacheHeader
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (requested : Nat) (endpoint : Subdivision.Endpoint)
    (point : ComponentPoint.Point saved payment source endpoint)
    (one : curve.infinityBasePower = 1)
    (inputs : payment.ReciprocalInputs point.val point.property.2 one)
    (matched : ReciprocalInputs.FibreMatchingAt inputs)
    (degree : {value : Nat.Positive.RootDegree // value.value = curve.infinityBasePower})
    {lowerBound ceiling : Rational} (budget : ParameterBudget lowerBound ceiling degree.val)
    {paid : lowerBound ≤ normSq point.val⁻¹} (fibre : ParameterBudget.FibreAt budget point.val⁻¹ paid)
    (entries : OuterRadius.ReciprocalInputs.FrameEntries inputs fibre) :
    ComponentPoint.cacheHeader
      (prepareReciprocalComponentPoint curve prepared charts rows retained saved payment source coordinates sheet
        requested endpoint point one inputs matched degree budget fibre entries) =
      ⟨point, PSum.inl ⟨one, degree⟩, ULift.up inputs, matched,
        ⟨lowerBound, ceiling, budget, paid, fibre, entries⟩⟩ := by
  rfl

end ComponentPointHeaderReadbacks

end PointSetup

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
