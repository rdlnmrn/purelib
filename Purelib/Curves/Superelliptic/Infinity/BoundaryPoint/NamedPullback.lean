module

import Purelib.Curves.Superelliptic.Infinity.Coordinates.NamedPullback
public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Refinement.Images
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.AffineEntries
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Matching
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison

/-! # Named Laurent comparison on the actual signed boundary Point -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid.ComponentPoint

open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (exact_agreesWith)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)

variable {sheets : Nat} {curve : Curve sheets} {products : RootProducts curve}
  {charts : ComponentCoordinates products} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
  {requested : Nat} {endpoint : Subdivision.Endpoint}

/-- Read the weighted Laurent pullback at the signed Point's chosen native component and original ordinary samples.

The stored label and position identify exactly the parameter and unit
programs used by both images. The same signed edge's division-safe tail
retains its ordinary sheet, paired with the actual affine input. The
component floor prepares the originally selected inverse output once.
-/
public def namedCoefficient_affine
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (weights : Fin curve.differentialDimension → CoherentNamed)
    (unitFloor : ValuePreparation (charts.coordinates entry.position.val.1))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings)) :
    let position := entry.position.val
    let native := Roots.nativeIndex entry.roots position.1 position.2
    let input := Inputs.parameter entry.inputs native
    let inputApart := Inputs.apart entry.inputs native
    let output := Inputs.get entry.inputs position.1 position.2
    let parameter := input.prepared inputApart
    let parameterApart := input.preparedApart inputApart
    let originalBase := Occurrence.Samples.input (time := endpoint.parameter) (inside := endpoint.inside) entry.readings
    let base := CoherentNamed.ofApproximation originalBase.toApproximation
    NamedEquivalent (curve.infinityCoefficientCombinationAlong weights parameter (unitFloor.value output)
        (unitFloor.apart output)).name
      (CoherentNamed.mul (curve.coefficientCombination weights base sheetTail.value sheetTail.apart)
        (Charts.Infinity.baseDerivativeOfParameter curve parameter parameterApart)).name := by
  let position := entry.position.val
  let native := Roots.nativeIndex entry.roots position.1 position.2
  let input := Inputs.parameter entry.inputs native
  let inputApart := Inputs.apart entry.inputs native
  let output := Inputs.get entry.inputs position.1 position.2
  let originalBase := Occurrence.Samples.input (time := endpoint.parameter) (inside := endpoint.inside) entry.readings
  let base := CoherentNamed.ofApproximation originalBase.toApproximation
  let original := (Matching.get entry.matched entry.label).image.val
  let image := charts.image position.1 input output inputApart
  have chosen : original = image := entry.selected_image_eq
  have xSamples : ∀ stage, originalBase.sample stage = entry.point.val := fun stage =>
    (Occurrence.Samples.input_sample (time := endpoint.parameter) (inside := endpoint.inside)
      entry.readings stage).trans entry.point.property.1.symm
  have exactX := exact_agreesWith entry.point.val originalBase xSamples
  have first : NamedEquivalent original.1.name base.name :=
    (Matching.get entry.matched entry.label).baseEquivalent.trans exactX
  have second : NamedEquivalent original.2.name sheetTail.value.name :=
    entry.valueAgreement.trans sheetTail.equivalent
  exact charts.namedCoefficient_affine position.1 weights input output inputApart unitFloor
    base sheetTail.value sheetTail.apart
    (first.symm.transport rfl (congrArg (fun value : CoherentNamed × CoherentNamed => value.1.name) chosen))
    (second.symm.transport rfl (congrArg (fun value : CoherentNamed × CoherentNamed => value.2.name) chosen))

end BoundaryGrid.ComponentPoint
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
