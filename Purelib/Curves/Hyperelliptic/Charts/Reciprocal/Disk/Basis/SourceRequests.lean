module

meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Endpoints
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EndpointComparison
import Mathlib.Algebra.Ring.Defs
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Gaussian.Sequence
import Purelib.Approximation.Request.PairedFloors
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.CoordinateSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.PolynomialPullback
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ComparisonBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Coordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Inverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Data.Vector.Dependent
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Normalization.InverseModelRootChannels
import Purelib.Riemann.Normalization.InverseModelRootRequests
import Purelib.Riemann.Normalization.InverseModelRootSamples
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.SquareRootChannelOwnership
import Purelib.Riemann.Topology.SquareRootContinuationChain
import Purelib.Tactic.Ring
public import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Algebra.FiniteSum.Fin
public import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Riemann.Readings.AffineBasisEnergy
import Purelib.Riemann.Readings.PreparedObservationCoercivity
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Mathlib.Data.Nat.Basic
import Mathlib.Order.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalRootNames
import Purelib.Polynomial.Dense.Gaussian.Primitive.Certificate

section

open Purelib.Algebra

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib

open Purelib.Geometry

open Purelib.Riemann

public section

/-! Every basis primitive is compared on one retained root coordinate.
The reading request is independent of the eventual coefficient vector. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.ChartReadings
open Purelib.LinearAlgebra.Gaussian.Energy
open Purelib.Approximation.Rational.Budget.Aggregate
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Data.Rat.Fraction.Compatibility

variable {genus index : Nat} {curve : Basic.HyperellipticCurve genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {point : Normalization.InverseRootPolynomial.Gaussian} {owner : Topology.SquareRootContinuationChain.Owner
    ((HyperellipticReciprocal.polynomial curve).eval point)}
  {overlap : Coordinates.Overlap cap point owner} {box :
    Rational.Box}

set_option genInjectivity false in
/-- One original basis polynomial's endpoint and chart request on the exact retained root overlap.

Both entries retain the same root overlap, original basis sample and positive chart-reading target. -/
structure BasisChartEntry (overlap : Coordinates.Overlap cap point owner)
    (sample : Cap.Primitives.Sample cap differential index box) (target :
      Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The original basis endpoint on the same retained root overlap. -/ endpoint :
    Coordinates.Overlap.Endpoint overlap sample
  /-- The actual chart request for that exact retained endpoint. -/ request :
    ChartReadings.ChartRequest endpoint target floor

constructive_injectivity BasisChartEntry

/-- The actual retained chart requests for every original basis polynomial on one shared root overlap. -/
@[expose] def BasisChartEntries (overlap : Coordinates.Overlap cap point owner)
    (polynomials : RegularBasisPolynomials cap index box)
      (target : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) :=
  Data.Vector.DependentVector (fun row : Fin genus =>
    BasisChartEntry overlap (polynomials.get row) target floor)

set_option genInjectivity false in
/-- A coefficient-independent chart comparison request retaining all original basis endpoints and one sufficient common
stage.

The individual original endpoint requests share the retained per-term allowance and a common maximum stage above the
supplied floor. -/
structure BasisChartRequest (overlap : Coordinates.Overlap cap point owner)
    (polynomials : RegularBasisPolynomials cap index box)
      (target : Normalization.InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The original coefficient-independent target is positive. -/ positive : 0 < target
  /-- The retained local allowance for each original basis polynomial. -/ tolerance :
    Normalization.InverseRootPolynomial.Coordinate
  /-- The local tolerance is the original aggregate allocation over the genus. -/ tolerance_eq : tolerance =
    perTerm target genus
  /-- The actual chart requests on the same retained overlap and original basis polynomials. -/ entries :
    BasisChartEntries overlap polynomials tolerance floor
  /-- The common sufficient endpoint-reading stage. -/ stage : Nat
  /-- The stage is the maximum of the supplied floor and original retained entry stages. -/ stage_eq : stage = max floor
    (entries.maximum fun _ entry => entry.request.stage)

constructive_injectivity BasisChartRequest

namespace BasisChartRequest

variable {polynomials : RegularBasisPolynomials cap index
  box} {target : Normalization.InverseRootPolynomial.Coordinate} {floor : Nat}

/-- Prepare every original basis endpoint on the same root overlap and cache their maximum sufficient stage. -/
@[expose] def build (overlap : Coordinates.Overlap cap point owner) (polynomials :
  RegularBasisPolynomials cap index box)
    (target : Normalization.InverseRootPolynomial.Coordinate) (positive : 0 < target) (floor : Nat) :
      BasisChartRequest overlap polynomials target floor :=
  let tolerance := perTerm target genus
  let entries : BasisChartEntries overlap polynomials tolerance
    floor := Data.Vector.DependentVector.ofFn fun row =>
    let endpoint := Coordinates.Overlap.Endpoint.build overlap (polynomials.get
      row)
    ⟨endpoint, ChartReadings.ChartRequest.build endpoint tolerance
      (perTerm_positive positive genus) floor⟩
  ⟨positive, tolerance, rfl, entries, max floor (entries.maximum fun _ entry => entry.request.stage), rfl⟩

/-- The common retained chart-reading stage meets the supplied floor.

The retained common stage is the original maximum of the supplied floor and the stages of its stored entry requests. -/
theorem floor_le (request : BasisChartRequest overlap
  polynomials target floor) : floor ≤ request.stage := by
  rw [request.stage_eq]
  exact Data.Nat.Order.le_max_left _ _

set_option genInjectivity false in
/-- The direct endpoint values and chart values share exactly the supplied
root reading; their discrepancy budget is cached for all coefficient vectors.

Direct values, chart values and their discrepancies are cached at the same retained coordinate and stage, with a
coefficient-independent paid weighted budget. -/
structure Evaluation (request : BasisChartRequest overlap
  polynomials target floor)
    (coordinate : Normalization.InverseRootPolynomial.Gaussian) (stage : Nat) where
  /-- The cached direct endpoint values on the shared original root coordinate. -/ direct : Data.Vector
    Normalization.InverseRootPolynomial.Gaussian genus
  /-- Each direct value is the original endpoint approximation at the retained stage. -/ direct_eq : ∀ row, direct row =
    ((request.entries.get row).endpoint.approximation).sample stage
  /-- The cached original basis polynomial values at the same root coordinate. -/ chart : Data.Vector
    Normalization.InverseRootPolynomial.Gaussian genus
  /-- Each chart value is the corresponding original polynomial evaluation. -/ chart_eq : ∀ row, chart row =
    (polynomials.get row).primitive.value.eval coordinate
  /-- The cached direct-minus-chart discrepancies for the original basis entries. -/ discrepancies :
    Data.Vector Normalization.InverseRootPolynomial.Gaussian genus
  /-- Each cached discrepancy is exactly the original direct value minus its chart value. -/ discrepancies_eq : ∀ row,
    discrepancies row = direct row - chart row
  /-- The coefficient-independent weighted-norm budget on the actual retained discrepancies. -/ budget :
    Readings.AffineBasisEnergy.WeightedNormBudget discrepancies
  /-- The original discrepancy budget scale fits the supplied target. -/ paid : budget.scale ≤ target

constructive_injectivity Evaluation

/-- Consume a retained coordinate from any differential on this exact owner.
No root is sampled a second time, and no equality of different owners is used.

Every row consumes the supplied original coordinate once; the original endpoint and chart readings provide the same
cached discrepancy budget. -/
@[expose] def evaluate (request : BasisChartRequest overlap
  polynomials target floor)
    {differential : Differentials.Basic.Differential genus} {sample :
      Cap.Primitives.Sample cap differential index box}
    {endpoint : Coordinates.Overlap.Endpoint overlap sample} {stage : Nat} (reading
      : ChartReadings.Endpoint.Reading endpoint stage)
    (branch : HyperellipticReciprocal.originOrder curve = 1) (later : request.stage ≤
      stage) :
    Evaluation request reading.coordinate
      stage := open Purelib.Data.Rat in by
  let rows := Data.Vector.DependentVector.ofFn fun row : Fin genus =>
    let entry := request.entries.get row
    let root : ChartReadings.Endpoint.Reading entry.endpoint stage :=
      ⟨reading.coordinate, reading.coordinate_eq, reading.coordinate * entry.endpoint.coefficient, rfl⟩
    let after := (request.entries.get_le_maximum (fun _ entry => entry.request.stage) row).trans
      ((Data.Nat.Order.le_max_right _ _).trans (request.stage_eq.symm.trans_le later))
    (⟨root, entry.request.evaluate root after⟩ : (root :
      ChartReadings.Endpoint.Reading entry.endpoint stage) ×
      entry.request.Evaluation root)
  let direct := Data.Vector.Basic.vectorOfFn fun row => (rows.get row).1.value
  let chart := Data.Vector.Basic.vectorOfFn fun row => (rows.get row).2.value
  let discrepancies := Data.Vector.Basic.vectorOfFn fun row => direct row - chart row
  let budget := Readings.AffineBasisEnergy.WeightedNormBudget.build discrepancies
  have directEq (row : Fin genus) : direct row = (request.entries.get row).endpoint.approximation.sample stage := by
    rw [Data.Vector.Basic.vectorOfFn_apply]
    exact (rows.get row).1.sample_eq
  have chartEq (row : Fin genus) : chart row = (polynomials.get row).primitive.value.eval reading.coordinate := by
    rw [Data.Vector.Basic.vectorOfFn_apply, (rows.get row).2.value_eq, branch,
      ite_eq_right (show (1 : Nat) ≠ 0 by decide)]
    rw [(rows.get row).1.coordinate_eq, reading.coordinate_eq]
  have each (row : Fin genus) : Gaussian.Norm.Basic.normSq (discrepancies row) ≤ request.tolerance := by
    rw [Data.Vector.Basic.vectorOfFn_apply]
    dsimp only [direct, chart]
    rw [Data.Vector.Basic.vectorOfFn_apply, Data.Vector.Basic.vectorOfFn_apply]
    exact (rows.get row).2.accurate.le
  have paid : budget.scale ≤ target := by
    rw [budget.scale_eq]
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ each)
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
    rw [FiniteSum.Fin.Rational.sum_constant, request.tolerance_eq] at bound
    exact bound.trans (count_mul_perTerm_lt request.positive genus).le
  exact ⟨direct, directEq, chart, chartEq, discrepancies, Data.Vector.Basic.vectorOfFn_apply _, budget, paid⟩

/-- Homogeneous endpoint comparison, including the zero coefficient vector. -/
theorem Evaluation.accurate {request : BasisChartRequest
  overlap polynomials target floor}
    {coordinate : Normalization.InverseRootPolynomial.Gaussian} {stage : Nat} (evaluated :
      Evaluation request coordinate stage)
    (coefficients : GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun row => coefficients row * evaluated.direct row) -
      polynomials.value coefficients coordinate) ≤ target * Readings.PreparedObservationCoercivity.coefficientNormSq
        coefficients := open Purelib.Data.Rat in by
  have readback : FiniteSum.Fin.sumFin (fun row => coefficients row * evaluated.direct row) -
      polynomials.value coefficients coordinate = FiniteSum.Fin.sumFin (fun row => coefficients row *
        evaluated.discrepancies row) := by
    unfold RegularBasisPolynomials.value
    rw [← FiniteSum.Fin.sumFin_sub]
    apply FiniteSum.Fin.sumFin_congr
    intro row
    rw [evaluated.discrepancies_eq, evaluated.chart_eq]
    ring1
  have nonnegative : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ => (0 : Normalization.InverseRootPolynomial.Coordinate)) _
      (fun row => normSq_nonneg (coefficients row)))
  rw [readback]
  exact (evaluated.budget.bound coefficients).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct evaluated.paid nonnegative).trans_eq (by ring1))

/-- Owner transport alone controls the retained direct endpoint values. -/
theorem Evaluation.source_direct_accurate {request :
  BasisChartRequest overlap polynomials target floor}
    {coordinate : Normalization.InverseRootPolynomial.Gaussian} {stage : Nat} (evaluated :
      Evaluation request coordinate stage)
    (source : Data.Vector Normalization.InverseRootPolynomial.Gaussian genus)
    (bounded : ∀ row, Gaussian.Norm.Basic.normSq (source row - evaluated.direct row) ≤ 4 * request.tolerance)
    (coefficients : GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun row => coefficients row * source row) -
      FiniteSum.Fin.sumFin (fun row => coefficients row * evaluated.direct row)) ≤ 4 * target *
        Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := open Purelib.Data.Rat in by
  let errors := fun row => source row - evaluated.direct row
  let budget := Readings.AffineBasisEnergy.WeightedNormBudget.build errors
  have scale : budget.scale ≤ 4 * target := by
    rw [budget.scale_eq]
    have bound := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (FiniteSum.Rational.Order.Positivity.sumFin_mono _ _ bounded)
      (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le genus))
    rw [FiniteSum.Fin.Rational.sum_constant] at bound
    have paid := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (count_mul_perTerm_lt request.positive genus).le (by
          decide : (0 : Normalization.InverseRootPolynomial.Coordinate) ≤ 4)
    rw [← request.tolerance_eq] at paid
    exact bound.trans ((show (genus : Normalization.InverseRootPolynomial.Coordinate) * ((genus :
      Normalization.InverseRootPolynomial.Coordinate) * (4 * request.tolerance)) =
      4 * ((genus : Normalization.InverseRootPolynomial.Coordinate) * ((genus :
        Normalization.InverseRootPolynomial.Coordinate) * request.tolerance)) by ring1).trans_le paid)
  have readback : FiniteSum.Fin.sumFin (fun row => coefficients row * source row) -
      FiniteSum.Fin.sumFin (fun row => coefficients row * evaluated.direct row) = FiniteSum.Fin.sumFin (fun row =>
        coefficients row * errors row) := by
    rw [← FiniteSum.Fin.sumFin_sub]
    exact FiniteSum.Fin.sumFin_congr (fun row => by dsimp only [errors]; ring1)
  have nonnegative : 0 ≤ Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
    FiniteSum.Fin.sumFin_zero.symm.trans_le
    (FiniteSum.Rational.Order.Positivity.sumFin_mono (fun _ => (0 : Normalization.InverseRootPolynomial.Coordinate)) _
      (fun row => normSq_nonneg (coefficients row)))
  rw [readback]
  exact (budget.bound coefficients).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct scale nonnegative).trans_eq (by ring1))

/-- Combine owner-transport bounds for the actual source pullback values
with the cached chart comparison. The tolerance is fixed before coefficients. -/
theorem Evaluation.source_accurate {request : BasisChartRequest
  overlap polynomials target floor}
    {coordinate : Normalization.InverseRootPolynomial.Gaussian} {stage : Nat} (evaluated :
      Evaluation request coordinate stage)
    (source : Data.Vector Normalization.InverseRootPolynomial.Gaussian genus)
    (bounded : ∀ row, Gaussian.Norm.Basic.normSq (source row - evaluated.direct row) ≤ 4 * request.tolerance)
    (coefficients : GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (FiniteSum.Fin.sumFin (fun row => coefficients row * source row) -
      polynomials.value coefficients coordinate) ≤
      10 * target * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients := open Purelib.Data.Rat in by
  have sourceClose := evaluated.source_direct_accurate source bounded coefficients
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans
    ((Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct
      sourceClose (evaluated.accurate coefficients))
      (by decide : (0 : Normalization.InverseRootPolynomial.Coordinate) ≤ 2)).trans_eq (by ring1))

end BasisChartRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.ChartReadings

end

section

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib.Geometry

open Purelib.Riemann

public section

/-! Transport actual cell pullback endpoints to the basis bank's retained
root owner. Root-owner agreement is operational, never equality of samples. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Approximation.Gaussian.Equivalence (Equivalent Comparison)
open Purelib.Data.Gaussian.Basic.Canonical
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus count otherCount index : Nat} {curve : Basic.HyperellipticCurve genus}
  {differential other : Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {otherParent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve other}
  {patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent}
  {otherPatch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch otherParent}
  {data : UniformReciprocalModels.Data patch count} {otherData :
    UniformReciprocalModels.Data otherPatch otherCount}
  {edge otherEdge : Branches.ClearSheetContinuation.Subdivision.ParameterEdge}
  {cell : UniformReciprocalCover.Cell data edge} {otherCell :
    UniformReciprocalCover.Cell otherData otherEdge}
  {model : UniformReciprocalRootChannels.RootModel cell} {otherModel :
    UniformReciprocalRootChannels.RootModel otherCell} {parameter otherParameter :
    Normalization.InverseRootPolynomial.Coordinate}
  {anchor : ArcOwners.Point cap model parameter} {source :
    ArcOwners.Point cap otherModel otherParameter}
  {regular : RegularBounds.Data cap}
  {bounds : EndpointComparison.Data regular source}
  {target : Normalization.InverseRootPolynomial.Coordinate} {floor : Nat} {box : Rational.Box}
  {sample : Cap.Primitives.Sample cap other index box}

set_option genInjectivity false in
/-- The source request precedes polynomial selection. Only owner transport
is selected afterwards, and it changes the reading stage, not the polynomials. -/
structure SourceEndpointTransport (joined : ArcOwners.Join anchor source)
    (request : EndpointComparison.Request bounds target floor) (destination :
      Coordinates.Overlap.Endpoint anchor.coordinates sample) where
  /-- The endpoint of the original source root owner with the same retained primitive sample. -/ original :
    Coordinates.Overlap.Endpoint source.coordinates sample
  /-- The requested comparison between the original and destination endpoint approximation streams. -/ comparison :
    Comparison original.approximation destination.approximation floor floor target
  /-- The cached sufficient stage for the source reading and both comparison readings. -/ stage : Nat
  /-- The stage is exactly the maximum of the original coordinate and retained comparison indices. -/ stage_eq : stage =
    max request.coordinate.rightIndex (max comparison.leftIndex comparison.rightIndex)

constructive_injectivity SourceEndpointTransport

namespace SourceEndpointTransport

variable {joined : ArcOwners.Join anchor source} {request :
  EndpointComparison.Request bounds target floor}
  {destination : Coordinates.Overlap.Endpoint anchor.coordinates sample}

/-- Construct the original source endpoint and its owner-agreement comparison to the retained destination, then cache
one sufficient reading stage. -/
@[expose] def build (joined : ArcOwners.Join anchor source) (request :
  EndpointComparison.Request bounds target floor)
    (destination : Coordinates.Overlap.Endpoint anchor.coordinates sample) :
      SourceEndpointTransport joined request destination :=
  let original := Coordinates.Overlap.Endpoint.build source.coordinates sample
  let agrees : Equivalent original.approximation destination.approximation :=
    original.sampled_agreement.symm.trans
      (Equivalent.trans (joined.primitiveEquivalent sample).symm destination.sampled_agreement)
  let comparison := agrees.compare floor floor target request.positive
  ⟨original, comparison, max request.coordinate.rightIndex (max comparison.leftIndex comparison.rightIndex), rfl⟩

/-- The source cell keeps its own inverse polynomial. The destination is
the same endpoint later consumed by the shared-coordinate basis evaluation. -/
theorem accurate (transport : SourceEndpointTransport
  joined request destination)
    {comparison : ArcSamples.Data regular otherCell}
    (retained : ArcSamples.Sample comparison sample)
    (modelLater : request.index ≤ index) {stage : Nat} (later : transport.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (retained.pullback.value.eval (otherParent.edge.point otherParameter)⁻¹ -
      destination.approximation.sample stage) < 4 * target := open Purelib.Data.Rat in by
  have indices := transport.stage_eq.symm.trans_le later
  have originalClose := request.accurate retained transport.original modelLater ((Data.Nat.Order.le_max_left _
    _).trans indices)
  have transportIndices := (Data.Nat.Order.le_max_right _ _).trans indices
  have transported := transport.comparison.close ((Data.Nat.Order.le_max_left _ _).trans transportIndices)
    ((Data.Nat.Order.le_max_right _ _).trans transportIndices)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via _ _ _).trans_lt
    ((Fraction.Order.Arithmetic.mul_lt_mul_of_pos_left_direct (by
        decide : (0 : Normalization.InverseRootPolynomial.Coordinate) < 2)
      (Fraction.Order.Arithmetic.add_lt_add_direct originalClose transported)).trans_eq (by ring1))

end SourceEndpointTransport

namespace SourceEndpointTransport

/-- Specialize owner transport to a cached basis entry, preserving both
the original source sample and the root coordinate used by the energy fan. -/
theorem basis_source_accurate
    {row : Fin genus} {otherParent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve
      (Periods.PeriodMatrix.standardDifferential row)}
    {otherPatch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch otherParent}
    {otherData : UniformReciprocalModels.Data otherPatch otherCount}
    {otherCell : UniformReciprocalCover.Cell otherData otherEdge} {otherModel :
      UniformReciprocalRootChannels.RootModel otherCell}
    {source : ArcOwners.Point cap otherModel otherParameter} (joined :
      ArcOwners.Join anchor source)
    {bounds : EndpointComparison.Data regular source}
    {polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}
    {basisTarget : Normalization.InverseRootPolynomial.Coordinate} {basisFloor : Nat}
    {basis : Basis.ChartReadings.BasisChartRequest anchor.coordinates polynomials
      basisTarget basisFloor}
    {request : EndpointComparison.Request bounds target floor}
    (transport : SourceEndpointTransport joined request
      (basis.entries.get row).endpoint)
    {comparison : ArcSamples.Data regular otherCell}
    (retained : ArcSamples.Sample comparison (polynomials.get row))
    {coordinate : Normalization.InverseRootPolynomial.Gaussian} {stage : Nat} (evaluated : basis.Evaluation coordinate
      stage)
    (modelLater : request.index ≤ index) (later : transport.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (retained.pullback.value.eval (otherParent.edge.point otherParameter)⁻¹ -
      evaluated.direct row) < 4 * target := by
  rw [evaluated.direct_eq]
  exact transport.accurate retained modelLater later

end SourceEndpointTransport

end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

end

section

open Purelib.Algebra

open Purelib.Approximation

open Purelib.Curves

open Purelib.Data

open Purelib

open Purelib.Geometry

open Purelib.Riemann

public section

/-! A common request for the actual source endpoint of every basis row.
The source polynomial threshold is selected before sampling; root-owner
transport selects a later reading threshold on the same polynomial bank. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests

open Purelib.Riemann.Normalization

open Purelib.Data.Gaussian.Basic.Canonical

open Purelib.Algebra.FiniteSum.Fin (sumFin)

variable {genus anchorCount : Nat} {curve : Basic.HyperellipticCurve genus} {differential :
  Differentials.Basic.Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {anchorParent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {anchorPatch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch anchorParent} {anchorData :
    UniformReciprocalModels.Data anchorPatch anchorCount}
  {anchorEdge : Branches.ClearSheetContinuation.Subdivision.ParameterEdge} {anchorCell :
    UniformReciprocalCover.Cell anchorData anchorEdge}
  {model : UniformReciprocalRootChannels.RootModel anchorCell} {parameter :
    InverseRootPolynomial.Coordinate} {anchor : ArcOwners.Point cap
    model parameter}
  {regular : RegularBounds.Data cap}

set_option genInjectivity false in
/-- Retained source boundary parent, patch, model data, edge and cell for one standard differential row. -/
structure BasisSourceCell (curve : Basic.HyperellipticCurve genus) (row : Fin genus) where
  /-- The original standard differential's retained boundary parent. -/
  parent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve
    (Periods.PeriodMatrix.standardDifferential row)
  /-- The retained original source patch. -/
  patch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch parent
  /-- The original source model count. -/
  count : Nat
  /-- The source data on that same original parent. -/
  data : UniformReciprocalModels.Data patch count
  /-- The actual retained source edge. -/
  edge : Branches.ClearSheetContinuation.Subdivision.ParameterEdge
  /-- The retained edge cell. -/
  cell : UniformReciprocalCover.Cell data edge

set_option genInjectivity false in
/-- A row keeps its own source preparation, cell and root model, with a
certified join to the anchor geometry used by the homogeneous energy fan. -/
structure BasisSourceOwner (regular : RegularBounds.Data cap)
    (anchor : ArcOwners.Point cap model parameter) (row : Fin genus) where
  /-- Retained source boundary parent, patch, model data, edge and cell. -/
  source : BasisSourceCell curve row
  /-- The retained source model on that cell. -/
  model : UniformReciprocalRootChannels.RootModel source.cell
  /-- The actual source parameter. -/
  parameter : InverseRootPolynomial.Coordinate
  /-- The original source point at that parameter. -/
  point : ArcOwners.Point cap model parameter
  /-- The retained joining from this source point to the chart anchor. -/
  joined : ArcOwners.Join anchor point
  /-- The cached endpoint comparison on that same joining. -/
  comparison : ArcSamples.Data regular source.cell
  /-- The original source comparison bounds. -/
  bounds : EndpointComparison.Data regular point

constructive_injectivity BasisSourceOwner

/-- The original standard differential's retained boundary parent. -/
abbrev BasisSourceOwner.parent {row : Fin genus} (owner : BasisSourceOwner regular anchor row) :
    Integration.PreparedSubdivisionModelCore.CenteredEdge curve
      (Periods.PeriodMatrix.standardDifferential row) :=
  owner.source.parent

/-- The retained original source patch. -/
abbrev BasisSourceOwner.patch {row : Fin genus} (owner : BasisSourceOwner regular anchor row) :
    Branches.UniformPrimitiveSheetCompatibility.PreparedPatch owner.parent :=
  owner.source.patch

/-- The original source model count. -/
abbrev BasisSourceOwner.count {row : Fin genus} (owner : BasisSourceOwner regular anchor row) : Nat :=
  owner.source.count

/-- The source data on that same original parent. -/
abbrev BasisSourceOwner.data {row : Fin genus} (owner : BasisSourceOwner regular anchor row) :
    UniformReciprocalModels.Data owner.patch owner.count :=
  owner.source.data

/-- The actual retained source edge. -/
abbrev BasisSourceOwner.edge {row : Fin genus} (owner : BasisSourceOwner regular anchor row) :
    Branches.ClearSheetContinuation.Subdivision.ParameterEdge :=
  owner.source.edge

/-- The retained edge cell. -/
abbrev BasisSourceOwner.cell {row : Fin genus} (owner : BasisSourceOwner regular anchor row) :
    UniformReciprocalCover.Cell owner.data owner.edge :=
  owner.source.cell

/-- Retain the supplied original source point and cache its endpoint comparison with the same model and bounds. -/
@[expose] def BasisSourceOwner.ofPoint {row : Fin genus}
    {sourceParent : Integration.PreparedSubdivisionModelCore.CenteredEdge curve
      (Periods.PeriodMatrix.standardDifferential row)}
    {sourcePatch : Branches.UniformPrimitiveSheetCompatibility.PreparedPatch sourceParent} {sourceCount : Nat}
    {sourceData : UniformReciprocalModels.Data sourcePatch sourceCount}
    {sourceEdge : Branches.ClearSheetContinuation.Subdivision.ParameterEdge} {sourceCell :
      UniformReciprocalCover.Cell sourceData sourceEdge}
    {sourceModel : UniformReciprocalRootChannels.RootModel sourceCell} {sourceParameter
      : InverseRootPolynomial.Coordinate}
    (point : ArcOwners.Point cap sourceModel sourceParameter) (joined :
      ArcOwners.Join anchor point)
    (comparison : ArcSamples.Data regular sourceCell) :
      BasisSourceOwner regular anchor row :=
  { source :=
      { parent := sourceParent
        patch := sourcePatch
        count := sourceCount
        data := sourceData
        edge := sourceEdge
        cell := sourceCell }
    model := sourceModel
    parameter := sourceParameter
    point
    joined
    comparison
    bounds := EndpointComparison.Data.build regular point }

/-- One retained source owner for each original standard differential in the basis. -/
@[expose] def BasisSourceOwners (regular : RegularBounds.Data cap) (anchor :
  ArcOwners.Point cap model parameter) :=
  Data.Vector.DependentVector (BasisSourceOwner regular
    anchor)

variable {owners : BasisSourceOwners regular
  anchor} {target : InverseRootPolynomial.Coordinate} {floor : Nat}

/-- The dependent vector of source comparison requests on their exact original per-row owners. -/
@[expose] def BasisSourceEntries (owners : BasisSourceOwners
  regular anchor) (tolerance : InverseRootPolynomial.Coordinate) (floor : Nat) :=
  Data.Vector.DependentVector (fun row => EndpointComparison.Request (owners.get
    row).bounds tolerance floor)

set_option genInjectivity false in
/-- A genus-paid source comparison request retaining every basis row's own source owner and a common sufficient stage.
-/
structure BasisSourceRequest (owners : BasisSourceOwners
  regular anchor) (target : InverseRootPolynomial.Coordinate) (floor : Nat) where
  /-- The whole-basis source target is positive. -/ positive : 0 < target
  /-- The retained local basis-row tolerance. -/ tolerance : InverseRootPolynomial.Coordinate
  /-- The local tolerance is the original genus-based target allocation. -/ tolerance_eq : tolerance =
    Rational.Budget.Aggregate.perTerm target genus
  /-- The actual source comparison requests on the retained per-row owners. -/ entries :
    BasisSourceEntries owners tolerance floor
  /-- The cached sufficient stage for all source requests. -/ index : Nat
  /-- The common stage is the maximum of the original floor and retained row indices. -/ index_eq : index = max floor
    (entries.maximum fun _ request => request.index)

constructive_injectivity BasisSourceRequest

namespace BasisSourceRequest

/-- Allocate the original basis target and cache every source request with one sufficient shared stage. -/
@[expose] def build (owners : BasisSourceOwners regular
  anchor) (target : InverseRootPolynomial.Coordinate) (positive : 0 < target) (floor : Nat) :
    BasisSourceRequest owners target floor :=
  let tolerance := Rational.Budget.Aggregate.perTerm target genus
  let entries : BasisSourceEntries owners tolerance floor :=
    Data.Vector.DependentVector.ofFn fun row =>
    EndpointComparison.Request.build (owners.get row).bounds tolerance
      (Rational.Budget.Aggregate.perTerm_positive positive genus) floor
  ⟨positive, tolerance, rfl, entries, max floor (entries.maximum fun _ request => request.index), rfl⟩

variable {index : Nat} {box : Rational.Box} {polynomials :
  Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box}

/-- Actual source samples indexed by their retained row owners and the corresponding polynomial models. -/
@[expose] def Samples (owners : BasisSourceOwners regular
  anchor) (polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index
  box) :=
  Data.Vector.DependentVector (fun row => ArcSamples.Sample (owners.get
    row).comparison (polynomials.get row))

/-- The exact per-row transports from retained source entries to the chart requests on their original joinings. -/
@[expose] def Transports (request : BasisSourceRequest owners
  target floor)
    {minimum : Nat} (charts : ChartReadings.BasisChartRequest
      anchor.coordinates polynomials target minimum) :=
  Data.Vector.DependentVector (fun row =>
    SourceEndpointTransport (owners.get row).joined
    (request.entries.get row) (charts.entries.get row).endpoint)

set_option genInjectivity false in
/-- The actual basis chart requests and their source transports with one shared sufficient stage. -/
structure ChartRequest (request : BasisSourceRequest owners
  target floor)
    (polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box)
      (minimum : Nat) where
  /-- The retained basis chart request. -/ charts :
    ChartReadings.BasisChartRequest anchor.coordinates polynomials target
    minimum
  /-- The actual source-to-chart transports for its original rows. -/ transports :
    Transports request charts
  /-- The cached sufficient stage for charts and transports. -/ stage : Nat
  /-- The common stage is the original maximum of the retained chart and source indices. -/ stage_eq : stage = max
    charts.stage (transports.maximum fun _ transport => transport.stage)

constructive_injectivity ChartRequest

namespace ChartRequest

variable {request : BasisSourceRequest owners
  target floor} {minimum : Nat}

/-- Prepare the basis charts once and retain each original source transport with its sufficient shared stage. -/
@[expose] def build (request : BasisSourceRequest owners
  target floor)
    (polynomials : Meshes.PuncturedGrid.Exterior.CapBasisEnergy.RegularBasisPolynomials cap index box)
      (minimum : Nat) : ChartRequest
      request polynomials minimum :=
  let charts := ChartReadings.BasisChartRequest.build anchor.coordinates
    polynomials target request.positive minimum
  let transports : Transports request
    charts := Data.Vector.DependentVector.ofFn fun row =>
    SourceEndpointTransport.build (owners.get row).joined
      (request.entries.get row) (charts.entries.get row).endpoint
  ⟨charts, transports, max charts.stage (transports.maximum fun _ transport => transport.stage), rfl⟩

set_option genInjectivity false in
/-- The actual chart evaluation and cached original source values with their rowwise transport bounds. -/
structure Evaluation (charts : ChartRequest
  request polynomials minimum)
    (samples : Samples owners polynomials)
      (coordinate : InverseRootPolynomial.Gaussian) (stage : Nat) where
  /-- The actual retained basis chart evaluation. -/ chart : charts.charts.Evaluation coordinate stage
  /-- The cached vector of original source pullback values. -/ sources : Data.Vector
    InverseRootPolynomial.Gaussian genus
  /-- Each cached source is exactly its retained original source sample value. -/ sources_eq : ∀ row, sources row =
    (samples.get row).pullback.value.eval
    ((owners.get row).parent.edge.point (owners.get row).parameter)⁻¹
  /-- Each original source value differs from its retained chart entry within the fourfold local allowance. -/
    source_close : ∀ row, Gaussian.Norm.Basic.normSq (sources row - chart.direct row) ≤ 4 *
    charts.charts.tolerance

constructive_injectivity Evaluation

/-- Read the retained source samples once; all basis chart evaluations use
exactly the already supplied anchor root, including its sampling stage. -/
@[expose] def evaluate (charts :
  ChartRequest request polynomials minimum)
  (samples : Samples owners polynomials)
    {sample : Cap.Primitives.Sample cap differential index box}
    {endpoint : Coordinates.Overlap.Endpoint anchor.coordinates sample} {stage :
      Nat} (reading : ChartReadings.Endpoint.Reading endpoint stage)
    (branch : HyperellipticReciprocal.originOrder curve = 1)
    (modelLater : request.index ≤ index) (later : charts.stage ≤ stage) :
    Evaluation charts samples
      reading.coordinate stage := by
  let chart := charts.charts.evaluate reading branch ((Data.Nat.Order.le_max_left _ _).trans
    (charts.stage_eq.symm.trans_le later))
  let sources := Data.Vector.Basic.vectorOfFn fun row => (samples.get row).pullback.value.eval
    ((owners.get row).parent.edge.point (owners.get row).parameter)⁻¹
  have close (row : Fin genus) : Gaussian.Norm.Basic.normSq (sources row - chart.direct row) ≤ 4 *
    charts.charts.tolerance := by
    rw [Data.Vector.Basic.vectorOfFn_apply]
    have afterModel := (request.entries.get_le_maximum (fun _ request => request.index) row).trans
      ((Data.Nat.Order.le_max_right _ _).trans (request.index_eq.symm.trans_le modelLater))
    have afterRoot := (charts.transports.get_le_maximum (fun _ transport => transport.stage) row).trans
      ((Data.Nat.Order.le_max_right _ _).trans (charts.stage_eq.symm.trans_le later))
    have bound := SourceEndpointTransport.basis_source_accurate (owners.get
      row).joined (charts.transports.get row)
      (samples.get row) chart afterModel afterRoot
    rw [request.tolerance_eq, ← charts.charts.tolerance_eq] at bound
    exact bound.le
  exact ⟨chart, sources, Data.Vector.Basic.vectorOfFn_apply _, close⟩

/-- The actual retained source vector compares homogeneously with the
polynomial primitive at the root coordinate used by the fan energy. -/
theorem Evaluation.accurate {charts :
  ChartRequest request polynomials minimum}
    {samples : Samples owners polynomials}
      {coordinate : InverseRootPolynomial.Gaussian} {stage : Nat}
    (evaluated : Evaluation
      charts samples coordinate stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Gaussian.Norm.Basic.normSq (sumFin (fun row => coefficients row * evaluated.sources row) -
      polynomials.value coefficients coordinate) ≤
      10 * target * Readings.PreparedObservationCoercivity.coefficientNormSq coefficients :=
  evaluated.chart.source_accurate evaluated.sources evaluated.source_close coefficients

namespace Evaluation

variable {charts :
  ChartRequest request
  polynomials minimum} {samples :
  Samples owners
  polynomials}
  {coordinate : InverseRootPolynomial.Gaussian} {stage : Nat}

set_option genInjectivity false in
/-- Cache the two endpoint combinations used by restoration. Both readbacks
remain tied to the original per-row source samples and shared root readings. -/
structure Combination (evaluated :
  Evaluation charts samples
  coordinate stage)
    (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) where
  /-- The cached finite coefficient combination of actual original source values. -/ sourceValue :
    InverseRootPolynomial.Gaussian
  /-- The cached source combination equals its exact retained finite sum. -/ source_eq : sourceValue =
    sumFin (fun row => coefficients row * evaluated.sources row)
  /-- The cached finite coefficient combination of direct chart values. -/ directValue :
    InverseRootPolynomial.Gaussian
  /-- The cached direct value equals its exact retained finite sum. -/ direct_eq : directValue = sumFin
    (fun row => coefficients row * evaluated.chart.direct row)
  /-- The cached source combination meets the fourfold homogeneous transport bound. -/ source_close :
    Gaussian.Norm.Basic.normSq (sourceValue - directValue) ≤ 4 * target *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients
  /-- The cached source combination meets the tenfold homogeneous chart-primitive bound. -/ chart_close :
    Gaussian.Norm.Basic.normSq (sourceValue - polynomials.value coefficients coordinate) ≤ 10 * target *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients
  /-- The cached direct combination meets the original homogeneous chart target. -/ direct_close :
    Gaussian.Norm.Basic.normSq (directValue - polynomials.value coefficients coordinate) ≤ target *
    Readings.PreparedObservationCoercivity.coefficientNormSq coefficients

constructive_injectivity Combination

/-- Cache the supplied finite coefficient combination of original source and direct values, retaining their exact
readbacks and paid comparison bounds. -/
@[expose] def combine (evaluated :
  Evaluation charts samples
  coordinate stage) (coefficients : LinearAlgebra.Gaussian.Energy.GaussianVector genus) :
    Combination
      evaluated coefficients :=
  ⟨sumFin (fun row => coefficients row * evaluated.sources row), rfl,
    sumFin (fun row => coefficients row * evaluated.chart.direct row), rfl,
    evaluated.chart.source_direct_accurate evaluated.sources evaluated.source_close coefficients,
    evaluated.accurate coefficients, evaluated.chart.accurate coefficients⟩

end Evaluation
end ChartRequest
end BasisSourceRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests

end
