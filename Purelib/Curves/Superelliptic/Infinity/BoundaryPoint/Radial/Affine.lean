module

import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.ModelError.Reading
public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.ModelError
public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NamedPullback
import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback.Derivative
import Purelib.Curves.Superelliptic.Differentials.Reciprocal.Comparison.Reading
import Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence

/-! # Synchronized affine coefficient and signed base tangent of the original Point -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib.Algebra.FiniteSum.Fin (sumFin)
open Purelib.Approximation.Gaussian.Coherent.Additive.Sum (sumNamed_respects)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Geometric.Coherent.Comparison (exact_agreesWith mul_agreesWith)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence (coherentMul_respects)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Order (max_eq_natMax)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {widths : Option (List Rational)} {payment : OuterRadius retained widths}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

/-- Read the signed affine tangent at the same original reciprocal sample as the disk coefficient. -/
@[expose] public def boundaryTangent
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) : Canonical :=
  -(curve.infinityBasePower : Canonical) *
    (entry.boundaryParameter.sample stage)⁻¹ ^ (curve.infinityBasePower + 1)

/-- Read the complete weighted affine density at the fixed base of this Point and its original signed sheet. -/
@[expose] public def affineBoundaryReading
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint) (stage : Nat) : Canonical :=
  let original := Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings
  sumFin fun row => (rows.val row).eval entry.point.val * (original.sample stage)⁻¹ ^ (row.val + 1)

set_option cleanup.letToHave false in
/-- Construct the affine density times its original signed tangent on the retained Point's clocks.

The base is the exact affine point stored with the signed sample.
Both the same original affine sheet and the same reciprocal parameter
are clamped at the floors paid by their retained owners. The result
agrees with the actual disk coefficient name, with all original weights.
-/
public def prepareAffineBoundaryReading
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (floor : ValuePreparation (charts.coordinates entry.position.val.1))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings)) :
    let position := entry.position.val
    let native := entry.roots.nativeIndex position.1 position.2
    let q := Inputs.parameter entry.inputs native
    let qApart := Inputs.apart entry.inputs native
    let unit := Inputs.get entry.inputs position.1 position.2
    (reading : {value : GeometricApproximation // ∀ stage,
      value.sample stage = entry.affineBoundaryReading (max sheetTail.1 stage) *
        entry.boundaryTangent (max floor.val stage)}) ×
    NamedEquivalent reading.val.toApproximation.toNamed
      (curve.infinityCoefficientCombinationAlong (fun index => Coherence.exact (coefficients index))
        (q.prepared qApart) (floor.value unit) (floor.apart unit)).name := by
  let position := entry.position.val
  let native := entry.roots.nativeIndex position.1 position.2
  let q := Inputs.parameter entry.inputs native
  let qApart := Inputs.apart entry.inputs native
  let parameter := q.prepared qApart
  let slopeName := Charts.Infinity.baseDerivativeOfParameter curve parameter (q.preparedApart qApart)
  let baseInput := Occurrence.Samples.input (time := endpoint.parameter) (inside := endpoint.inside) entry.readings
  let base := CoherentNamed.ofApproximation baseInput.toApproximation
  let fixed := Coherence.exact entry.point.val
  let weights (index : Fin curve.differentialDimension) := Coherence.exact (coefficients index)
  let original := curve.coefficientCombination weights base sheetTail.value sheetTail.apart
  let affine := curve.coefficientCombination weights fixed sheetTail.value sheetTail.apart
  let reading := rows.prepareAffineReading entry.point.val sheetTail
  let tangent := Charts.Infinity.prepareBaseDerivativeReading curve q qApart floor.val
  let product := reading.1.val.mul tangent.1.val
  have baseSamples (stage : Nat) : baseInput.sample stage = entry.point.val :=
    (Occurrence.Samples.input_sample (time := endpoint.parameter) (inside := endpoint.inside)
      entry.readings stage).trans entry.point.property.1.symm
  have baseRead : NamedEquivalent base.name fixed.name :=
    (exact_agreesWith entry.point.val baseInput baseSamples).symm
  let term (point : CoherentNamed) (index : Fin curve.differentialDimension) :=
    (weights index).mul ((Differential.ofIndex curve index).coefficient point sheetTail.value sheetTail.apart)
  have equalTerms := sumNamed_respects (term base) (term fixed) fun index =>
    coherentMul_respects (weights index) (weights index) _ _ (NamedEquivalent.refl _)
      ((Differential.ofIndex curve index).coefficient_respects_coordinates base fixed
        sheetTail.value sheetTail.value sheetTail.apart sheetTail.apart baseRead (NamedEquivalent.refl _))
  have originalRead := curve.coefficientCombination_eq_sum weights base sheetTail.value sheetTail.apart
  have fixedRead := curve.coefficientCombination_eq_sum weights fixed sheetTail.value sheetTail.apart
  have affineRead : NamedEquivalent original.name affine.name :=
    equalTerms.transport (congrArg CoherentNamed.name originalRead.symm)
      (congrArg CoherentNamed.name fixedRead.symm)
  have originalName := entry.namedCoefficient_affine weights floor sheetTail
  have weighted := coherentMul_respects original affine slopeName slopeName affineRead (NamedEquivalent.refl _)
  have productName := mul_agreesWith affine slopeName reading.1.val tangent.1.val product
    reading.2.symm tangent.2.symm (reading.1.val.mul_sample tangent.1.val)
  have qRead : entry.boundaryParameter = q :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  have sample (stage : Nat) : product.sample stage = entry.affineBoundaryReading (max sheetTail.1 stage) *
      entry.boundaryTangent (max floor.val stage) :=
    (reading.1.val.mul_sample tangent.1.val stage).trans
      (congrArg₂ (· * ·) (reading.1.property stage) ((tangent.1.property stage).trans
        (congrArg (fun stream : GeometricApproximation => -(curve.infinityBasePower : Canonical) *
          (stream.sample (max floor.val stage))⁻¹ ^ (curve.infinityBasePower + 1)) qRead.symm)))
  exact ⟨⟨product, sample⟩, productName.symm.trans (weighted.symm.trans originalName.symm)⟩

set_option cleanup.letToHave false in
/-- Pay the affine and disk coefficient comparison at one later original sample clock.

The comparison uses both retained geometric programs and their named
pullback identity. Its finite stage pays both independently chosen
observations, above the original sheet and unit floors.
-/
public def prepareAffineBoundaryComparison
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (floor : ValuePreparation (charts.coordinates entry.position.val.1))
    (sheetTail : GeometricApproximation.ApartTail
      (Occurrence.Samples.geometric (time := endpoint.parameter) (inside := endpoint.inside) entry.readings))
    (target : Rational) (positive : 0 < target) :
    {paid : Nat // ∀ stage, paid ≤ stage →
      normSq (entry.affineBoundaryReading stage * entry.boundaryTangent stage -
        entry.mixedBoundaryReading stage) ≤ target} := by
  let affine := entry.prepareAffineBoundaryReading floor sheetTail
  let disk := entry.prepareMixedBoundaryReading floor
  let comparison := affine.1.val.equivalent_of_named disk.1.val (affine.2.trans disk.2.symm)
  let start := Nat.max sheetTail.1 floor.val
  let observed := comparison.compare start start target positive
  let paid := Nat.max observed.leftIndex observed.rightIndex
  refine ⟨paid, ?_⟩
  intro stage later
  have left : observed.leftIndex ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans later
  have right : observed.rightIndex ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans later
  have floorLater : floor.val ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans (observed.left_ge.trans left)
  have sheetLater : sheetTail.1 ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans (observed.left_ge.trans left)
  have floorClock : max floor.val stage = stage := (max_eq_natMax _ _).trans (Nat.max_eq_right floorLater)
  have sheetClock : max sheetTail.1 stage = stage := (max_eq_natMax _ _).trans (Nat.max_eq_right sheetLater)
  have affineRead := (affine.1.property stage).trans (congrArg₂ (· * ·)
    (congrArg entry.affineBoundaryReading sheetClock)
    (congrArg entry.boundaryTangent floorClock))
  have diskRead := (disk.1.property stage).trans (congrArg entry.mixedBoundaryReading floorClock)
  exact (congrArg₂ (fun first last : Canonical => normSq (first - last)) affineRead diskRead).symm.trans_le
    (observed.close left right).le

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
