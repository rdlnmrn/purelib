module

public import Purelib.Curves.Superelliptic.Infinity.PaidVertices.NativeTransport
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Superelliptic.Basic
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.EndpointWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreConstruction
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibrePair
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.FibreWord
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativePayment
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.NativeTransport
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.ParameterTransport.Preparation
import Purelib.Curves.Superelliptic.Infinity.Sampling
import Purelib.Curves.Superelliptic.Infinity.Sampling.BranchPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.ComponentWords
import Purelib.Curves.Superelliptic.Infinity.Sampling.HomotopyRows
import Purelib.Curves.Superelliptic.Infinity.Sampling.Payments
import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments
import Purelib.Curves.Superelliptic.Infinity.Sampling.VertexPayments.Preparation
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Nat.Order
import Purelib.Data.Nat.Positive
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Trace

/-!
# The paid word from original boundary vertex entries

The supplied endpoint entries and interior producer fill one word at the
chosen shared depth. The result retains its sampled points, parameter
transport, native steps and homotopy rows.
-/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ParameterBudget
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Approximation.Rational.Geometric
open SourceComponentSampling (BranchPayments)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors.Sewing.Vertices.Meshes.Incidence
open BoundaryPreparation.FrameSources

set_option cleanup.letToHave false in
/-- The original paid vertex word with every endpoint comparison retained by its native trace.

The comparison spine is indexed by the original cached native payments,
trace, source Point and transported word. Reading the word retains the
existing ordered vertices and all original parameter and homotopy fields.
-/
@[expose] public def ComponentSampling.PaidVertices.WithChords
    {saved : BoundaryGrid retained neighborhoods higher movementStart}
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets}
    (radius : ParameterRadius retained movementStart) (branch : BranchPayments retained radius)
    (initial requested : Nat) (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree) : Type _ :=
  (vertices : ComponentSampling.PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget) ×
    ComponentSampling.PaidVertices.NativeChords radius branch vertices

section SourceVertexProducer

variable (curve prepared charts rows retained)

set_option cleanup.letToHave false in
/-- Prepare one common positive-degree source word from the actual retained endpoint point values.

The original endpoints supply one reciprocal homotopy payment and the
original q budget. The q variation stage and the combined base-edge and
row stages choose one retained maximum floor before the same component selection
or singleton word is materialized. The original structural point producer runs once;
q-fibres, trace and component payments then consume its actual stored
values, retaining both original endpoint realizations. The native consumer
finally uses those same stored moves and branch payments; it constructs
no second trace or point bank.
-/
public def prepareSourceWordPaymentsWithChords
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling degree)
    (firstPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.first)
    (lastPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.last)
    (interior : ∀ endpoint, ComponentPoint.QEntry (saved := saved) (payment := radius.payment)
      (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint) :
    ComponentSampling.PaidVertices.WithChords (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget := by
  let left := Subdivision.Endpoint.first
  let right := Subdivision.Endpoint.last
  let occurrence := saved.occurrences.get source
  let endpoints : {actual : ComponentSampling.Endpoints (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) radius //
      actual.1.roots.degree.val = degree} := ⟨⟨firstPair.1, lastPair.1⟩, firstPair.degree_eq⟩
  have lowerPositive : 0 < saved.framed.bank.radius ^ 2 :=
    Arithmetic.pow_pos_direct saved.framed.bank.radius_positive 2
  let parameter : ComponentSampling.ParameterProgram (saved := saved) (source := source) :=
    ⟨fun time => (occurrence.point time)⁻¹, fun _time => rfl⟩
  let coefficient : ComponentSampling.ParameterCoefficient (saved := saved) (source := source) :=
    ⟨chordSampling.scale.val, chordSampling.scale.property⟩
  let native := ComponentPoint.prepareNativePayment curve prepared charts rows retained endpoints.val.1 degree budget
  let allowance := min budget.bound native.allowance
  have allowancePositive : 0 < allowance := Basic.lt_min budget.bound_positive native.allowance_positive
  have coefficientNonnegative : 0 ≤ coefficient.val := by
    exact Eq.mpr (congrArg (fun value : Rational => 0 ≤ value) coefficient.property)
      (Arithmetic.mul_nonneg_direct
        (inverseSlope_nonnegative saved.framed.bank.ambient.normSqBound_nonneg lowerPositive 1)
        (normSq_nonneg (occurrence.key.2 - occurrence.key.1)))
  have scaleNonnegative := Arithmetic.mul_nonneg_direct coefficientNonnegative
    (Arithmetic.sq_nonneg_direct ((0 : Rational) - 1))
  let qDepth := Search.Selection.build (coefficient.val * ((0 : Rational) - 1) ^ 2)
    scaleNonnegative initial allowance allowancePositive
  let floor : {value : Nat // value = Nat.max qDepth.stage (homotopy.clocks.stage + homotopy.clocks.stage)} :=
    ⟨Nat.max qDepth.stage (homotopy.clocks.stage + homotopy.clocks.stage), rfl⟩
  let sampling : ComponentSampling.BranchSampling (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) radius branch floor.val := by
    cases radius with
    | inl _seed =>
      cases branch with
      | inl _singleton => exact PUnit.unit
      | inr reciprocal =>
        exact prepareComponentSampling curve prepared charts saved reciprocal.2.1.val
          source coordinates sheet floor.val
    | inr aligned =>
      exact prepareComponentSampling curve prepared charts saved aligned.powers source coordinates sheet floor.val
  let depth := ComponentSampling.selectedDepth radius branch floor.val sampling
  have floorLater : floor.val ≤ depth := ComponentSampling.selectedDepth_lower radius branch floor.val sampling
  have qLater : qDepth.stage ≤ depth :=
    ((Nat.Order.le_max_left qDepth.stage (homotopy.clocks.stage + homotopy.clocks.stage)).trans_eq
      floor.property.symm).trans floorLater
  have allowanceSmall : allowance ≤ budget.bound := Basic.min_le_left _ _
  let targets : ComponentSampling.PaidWord radius branch floor.val sampling :=
    ⟨Subdivision.dyadicTargets depth left right, rfl⟩
  let makePair := ComponentPoint.qTarget lastPair interior
  let make := fun endpoint : Subdivision.Endpoint => (makePair endpoint).1
  let paired := ComponentPoint.prepareQEntries endpoints.val.1 degree endpoints.property budget
    parameter.val parameter.property targets.val makePair
  have points_eq : paired.val.1 = ComponentPoint.entriesOfFn targets.val make :=
    ComponentPoint.prepareQEntries_points endpoints.val.1 degree endpoints.property budget
      parameter.val parameter.property targets.val makePair
  have make_one : make right = endpoints.val.2 :=
    congrArg (fun actual : ComponentPoint.QEntry (saved := saved) (payment := radius.payment)
      (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested)
      degree budget parameter.val parameter.property right => actual.1)
      (ComponentPoint.qTarget_one lastPair interior)
  have nonempty : targets.val ≠ [] := by
    intro empty
    have length := (congrArg List.length targets.property).trans (Subdivision.dyadicTargets_length depth left right)
    rewrite [empty] at length
    exact (Nat.ne_of_gt (Nat.pow_pos (by decide : 0 < 2))).symm length
  have finalEndpoint : Subdivision.finalTarget left targets.val = right :=
    (congrArg (Subdivision.finalTarget left) targets.property).trans
      (Subdivision.dyadicTargets_finalTarget depth left right)
  let entries : ComponentSampling.VertexEntries radius branch floor.val sampling targets endpoints.val := by
    have reading := congrArg (fun stored : ComponentPoint.WordEntries (saved := saved)
      (payment := radius.payment) (source := source) (coordinates := coordinates) (sheet := sheet)
      (requested := requested) targets.val =>
      (ComponentSampling.finalPoint left endpoints.val.1 targets.val stored).component) points_eq
    have terminal := ComponentSampling.finalPoint_ofFn_component left endpoints.val.1 targets.val make nonempty
    have endpointRead := congrArg (fun endpoint : Subdivision.Endpoint => (make endpoint).component) finalEndpoint
    have pointRead := congrArg (fun actual : ComponentPoint saved radius.payment source coordinates
      sheet requested right => actual.component) make_one
    exact ⟨paired.val.1, reading.trans (terminal.trans (endpointRead.trans pointRead))⟩
  have entries_eq : entries.val = ComponentPoint.entriesOfFn targets.val make := points_eq
  let sourceFibre : {value : ParameterBudget.Fibre budget parameter.val
      (ComponentPoint.parameter_lower parameter.val parameter.property) left //
      value.original = endpoints.val.1.frameAt degree endpoints.property (parameter.val 0)
        (parameter.property 0)} := ⟨firstPair.2.val, firstPair.original⟩
  let fibres : {values : ParameterBudget.Trace.TargetFibres budget parameter.val
      (ComponentPoint.parameter_lower parameter.val parameter.property) targets.val //
      ComponentPoint.QFibresOriginal endpoints.val.1 degree endpoints.property budget
        parameter.val parameter.property (ComponentPoint.parameter_lower parameter.val parameter.property)
        left endpoints.val.1 sourceFibre.val targets.val entries.val values} :=
    ⟨paired.val.2, paired.property left endpoints.val.1 sourceFibre.val sourceFibre.property⟩
  let transport := ComponentPoint.prepareTransport endpoints.val.1 endpoints.val.2 degree endpoints.property budget
    parameter.val parameter.property coefficient.val coefficient.property initial allowance qDepth
    allowanceSmall depth qLater targets make entries.val entries_eq make_one
    sourceFibre.val fibres.val fibres.property
  let payments : ComponentSampling.VertexPayments radius branch floor.val sampling targets endpoints.val entries :=
    ComponentSampling.prepareVertexPayments curve prepared charts rows retained saved radius branch
      source coordinates sheet requested floor.val sampling targets endpoints.val entries
  have components := ComponentSampling.vertexWordComponents radius branch floor.val sampling
    targets endpoints.val entries payments
  have allowanceNative : allowance ≤ native.allowance := Basic.min_le_right _ _
  let nativeSteps := ComponentPoint.prepareNativeTransportWithChords endpoints.val.1 degree endpoints.property
    endpoints.val.2 budget native
    parameter.val parameter.property targets.val entries.val allowance allowanceNative transport components
    make entries_eq make_one nonempty finalEndpoint requested initial initial requested requested requested
  have homotopyPaid : homotopy.clocks.stage + homotopy.clocks.stage ≤ depth :=
    ((Nat.Order.le_max_right qDepth.stage (homotopy.clocks.stage + homotopy.clocks.stage)).trans_eq
      floor.property.symm).trans floorLater
  let homotopyRows := ComponentSampling.prepareHomotopyRows
    chordSampling homotopy transport depth homotopyPaid targets.property
  let vertices : ComponentSampling.PaidVertices (saved := saved) (source := source)
      (coordinates := coordinates) (sheet := sheet) radius branch initial requested degree budget :=
    ⟨endpoints, ⟨chordSampling, homotopy, parameter, coefficient⟩,
      ⟨native, qDepth, floor, sampling, targets, entries⟩,
      sourceFibre, fibres, ⟨transport, payments, nativeSteps.1, homotopyRows⟩⟩
  exact ⟨vertices, nativeSteps.2⟩

/-- Prepare the original paid source word from its actual retained endpoint point values.

The common native producer selects and stores the same source word and
endpoint Points through the original reciprocal and homotopy payments.
-/
public def prepareSourceWordPayments
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling degree)
    (firstPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.first)
    (lastPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.last)
    (interior : ∀ endpoint, ComponentPoint.QEntry (saved := saved) (payment := radius.payment)
      (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint) :
    ComponentSampling.PaidVertices (saved := saved) (source := source) (coordinates := coordinates)
      (sheet := sheet) radius branch initial requested degree budget :=
  (prepareSourceWordPaymentsWithChords curve prepared charts rows retained
    saved radius branch source coordinates sheet initial requested degree budget chordSampling homotopy
    firstPair lastPair interior).1

/-- The chord-retaining source-word producer retains the same supplied endpoint Points.

The two whole QEntry values are actual producer arguments. Reading the
existing endpoint field keeps their original Point, inputs, matching,
signed observations and realization values without reconstructing them.
-/
public theorem prepareSourceWordPaymentsWithChords_endpoints
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling degree)
    (firstPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.first)
    (lastPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.last)
    (interior : ∀ endpoint, ComponentPoint.QEntry (saved := saved) (payment := radius.payment)
      (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint) :
    (prepareSourceWordPaymentsWithChords curve prepared charts rows retained saved radius branch source coordinates
      sheet initial requested degree budget chordSampling homotopy firstPair lastPair interior).1.endpoints.val =
      (firstPair.1, lastPair.1) := by
  rfl

/-- The original source-word producer retains the same supplied endpoint Points.

The two whole QEntry values are actual producer arguments. Reading the
existing endpoint field keeps their original Point, inputs, matching,
signed observations and realization values without reconstructing them.
-/
public theorem prepareSourceWordPayments_endpoints
    (saved : BoundaryGrid retained neighborhoods higher movementStart)
    (radius : ParameterRadius retained movementStart)
    (branch : BranchPayments retained radius)
    (source : Fin saved.sources.positions.length)
    (coordinates : Occurrence.Coordinates (saved.occurrences.get source)) (sheet : Fin sheets)
    (initial requested : Nat)
    (degree : Nat.Positive.RootDegree)
    (budget : ParameterBudget saved.framed.bank.ambient.normSqBound⁻¹
      (saved.framed.bank.radius ^ 2)⁻¹ degree)
    (chordSampling : SourceOccurrences.ReciprocalChordSampling saved.occurrences source
      (saved.framed.bank.radius ^ 2) saved.framed.bank.ambient.normSqBound initial)
    (homotopy : SourceOccurrences.ReciprocalChordSampling.HomotopyPayment chordSampling degree)
    (firstPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.first)
    (lastPair : ComponentPoint.QEntry (saved := saved) (payment := radius.payment) (source := source)
      (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl)
      Subdivision.Endpoint.last)
    (interior : ∀ endpoint, ComponentPoint.QEntry (saved := saved) (payment := radius.payment)
      (source := source) (coordinates := coordinates) (sheet := sheet) (requested := requested) degree budget
      (fun time => ((saved.occurrences.get source).point time)⁻¹) (fun _ => rfl) endpoint) :
    (prepareSourceWordPayments curve prepared charts rows retained saved radius branch source coordinates sheet
      initial requested degree budget chordSampling homotopy firstPair lastPair interior).endpoints.val =
      (firstPair.1, lastPair.1) := by
  rfl

end SourceVertexProducer

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
