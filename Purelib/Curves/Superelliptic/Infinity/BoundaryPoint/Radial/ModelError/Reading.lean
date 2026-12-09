module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Radial.ModelError
import Purelib.Curves.Superelliptic.Differentials.Polynomial.Infinity.Reading.Program
public import Purelib.Curves.Superelliptic.Differentials.Charts.Infinity.NamedPullback
public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive.Value
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence

/-! # The synchronized original signed coefficient at the selected native q and unit clocks -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)



open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Fin.Bijection.CompleteDecomposition (Position)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Sequence.Name.Equivalence (approximationEquivalent_toNamed)
open Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive (ValuePreparation)
open Purelib.Algebra.FiniteSum.Fin (sumFin_congr)

namespace ComponentPoint

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  {saved : BoundaryGrid retained neighborhoods higher movementStart}
  {extra : Option (List Rational)} {payment : OuterRadius retained extra}
  {source : Fin saved.sources.positions.length}
  {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {requested : Nat}
  {endpoint : Subdivision.Endpoint}

set_option cleanup.letToHave false in
/-- Retain the same moving disk coefficient program used by the actual signed Point.

The original q input and progressive unit are clamped at the same already
paid unit floor. The named comparison uses the exact selected q name and
the same division-safe unit as the signed affine coefficient readback.
At every geometric stage the new program reads the existing synchronized
mixed scalar at the original common clock.
-/
public def prepareMixedBoundaryReading
    (entry : ComponentPoint saved payment source coordinates sheet requested endpoint)
    (floor : ValuePreparation (charts.coordinates entry.position.val.1)) :
    let position := entry.position.val
    let label := entry.roots.nativeIndex position.1 position.2
    let q := Inputs.parameter entry.inputs label
    let qApart := Inputs.apart entry.inputs label
    let unit := Inputs.get entry.inputs position.1 position.2
    (value : {program : GeometricApproximation // ∀ stage,
      program.sample stage = entry.mixedBoundaryReading (max floor.val stage)}) ×
    NamedEquivalent value.val.toApproximation.toNamed
      (curve.infinityCoefficientCombinationAlong (fun index => Coherence.exact (coefficients index))
        (q.prepared qApart) (floor.value unit) (floor.apart unit)).name := by
  let position := entry.position.val
  let label := entry.roots.nativeIndex position.1 position.2
  let q := Inputs.parameter entry.inputs label
  let qApart := Inputs.apart entry.inputs label
  let unit := Inputs.get entry.inputs position.1 position.2
  let qTail := q.tail floor.val
  let unitTail := floor.retained unit
  let unitPossible := floor.possibleApart unit
  let qRead := (approximationEquivalent_toNamed (q.tail_equivalent floor.val)).symm.trans
    (q.preparedEquivalent qApart)
  let unitRead := unitTail.preparedEquivalent unitPossible
  let reading := retained.weighted.prepareMovingReading qTail unitTail (q.prepared qApart)
    (floor.value unit) unitPossible (floor.apart unit) qRead unitRead
  have boundaryRead : entry.boundaryParameter = q :=
    congrArg (fun chosen : Position prepared.components.decomposition =>
      Inputs.parameter entry.inputs (entry.roots.nativeIndex chosen.1 chosen.2)) entry.selected_position
  have sample (stage : Nat) :
      reading.1.val.sample stage = entry.mixedBoundaryReading (max floor.val stage) := by
    have qSample : qTail.sample stage = entry.boundaryParameter.sample (max floor.val stage) :=
      (q.tail_sample floor.val stage).trans
        (congrArg (fun source : GeometricApproximation => source.sample (max floor.val stage)) boundaryRead.symm)
    have unitSample : unitTail.sample stage = unit.geometric.sample (max floor.val stage) :=
      floor.retained_sample unit stage
    exact (reading.1.property stage).trans (sumFin_congr fun row =>
      congrArg₂ (fun parameter reading : Canonical =>
        (retained.weighted.val row).eval parameter * (reading⁻¹) ^ (row.val + 1)) qSample unitSample)
  exact ⟨⟨reading.1.val, sample⟩, reading.2⟩

end ComponentPoint
end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
