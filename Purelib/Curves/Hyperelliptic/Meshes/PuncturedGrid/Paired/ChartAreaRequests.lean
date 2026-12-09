module
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Integration.Path.PairedIncrementArea
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Integration.Path.PairedAreaComparison

import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank

public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SourceChartRequests
import Init.Data.List.Basic
import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OwnedPuncturedMesh
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.SourceChartComparison
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Meshes.GridLiftedMesh
import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Meshes.PuncturedGridFaces
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PrimitiveAreaBounds
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Fraction.Order

open Purelib.Data.Gaussian.Norm

public section

/-! Requested comparison of paired source increments with the actual
projected edge increments, for the original-region sewing comparison. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.ChartAreaRequests

open Purelib
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Integration.Path.PairedAreaComparison
open Purelib.Topology.Surface.Sewing

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes (PrimitivePoint)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Riemann.Meshes (FramedPuncturedGrid)
open Purelib.Riemann.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank (FaceMagnitudeBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid (SourceChartRequests)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.CanonicalEdgeValues (edgeValuation)
open Purelib.Riemann.Readings.PrimitiveAreaBounds.PrimitivePoint (Bounded)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {frames : RootIsolation.SquareRoot.Grid.RootFrames base.bank.grid} {vertices :
    RootIsolation.SquareRoot.Grid.LiftedVertices.VertexBank base.bank.grid}
  {edges : RootIsolation.SquareRoot.Grid.RootEdgeBank frames} {mesh : LiftedMesh vertices edges
    base.faces}
  {domains : FaceDomainBank frames
    base.faces.regulars} {leftDifferential rightDifferential :
    Differential genus}

set_option genInjectivity false in
/-- The complete paired source/chart area request on one retained source occurrence list.

Both original differential magnitude banks pay a shared positive allowance while preserving the paired or conjugate
reading view. -/
structure PairedChartAreaRequest
    (leftFixed : FaceMagnitudeBank domains leftDifferential) (rightFixed : FaceMagnitudeBank domains rightDifferential)
    (sources : List (SourceEdge mesh.triangles.length)) (target : Rational) where
  /-- The original complete paired area target is strictly positive. -/ positive : 0 < target
  /-- The cached complete fourth-power occurrence and magnitude weight. -/ weight : Rational
  /-- The weight is exactly the original occurrence-count expression with the maximum of both retained magnitudes. -/
    weight_eq : weight = 16 * (sources.length : Rational)^4 * (8 * max leftFixed.bound rightFixed.bound + 2)
  /-- The cached common allowance used by both original differential requests. -/ allowance : Rational
  /-- The allowance is the minimum of one and the original weighted target budget. -/ allowance_eq : allowance = min 1
    (Weighted.allowance target weight)
  /-- The original left-differential requests on the exact retained source list. -/ left : SourceChartRequests
    leftDifferential domains allowance sources
  /-- The original right-differential requests on the same retained source list. -/ right : SourceChartRequests
    rightDifferential domains allowance sources

constructive_injectivity PairedChartAreaRequest

namespace PairedChartAreaRequest

variable {leftFixed : FaceMagnitudeBank domains leftDifferential} {rightFixed : FaceMagnitudeBank domains
  rightDifferential}
  {sources : List (SourceEdge mesh.triangles.length)} {target :
    Rational}

/-- The complete original paired chart weight is nonnegative. -/
theorem weight_nonnegative (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential) (sources : List (SourceEdge
      mesh.triangles.length)) :
    0 ≤ 16 * (sources.length : Rational)^4 * (8 * max leftFixed.bound rightFixed.bound + 2) :=
  Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide)
    (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4))
    (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) (leftFixed.nonnegative.trans
      (Basic.le_max_left _ _))) (by decide))

/-- Prepare both actual original differential request banks at one common paid allowance. -/
@[expose] def build (leftFixed : FaceMagnitudeBank domains leftDifferential) (rightFixed : FaceMagnitudeBank domains
  rightDifferential)
    (sources : List (SourceEdge mesh.triangles.length)) (nonloop : ∀ source ∈ sources,
      source.first ≠ source.last)
    (target : Rational) (positive : 0 < target) : PairedChartAreaRequest leftFixed rightFixed sources target :=
  let weight := 16 * (sources.length : Rational)^4 * (8 * max leftFixed.bound rightFixed.bound + 2)
  let allowance := min 1 (Weighted.allowance target weight)
  have allowancePositive : 0 < allowance := Basic.lt_min (by decide)
    (Weighted.allowance_positive positive (weight_nonnegative leftFixed rightFixed sources))
  ⟨positive, weight, rfl, allowance, rfl,
    SourceChartRequests.build leftDifferential domains allowance allowancePositive sources nonloop,
    SourceChartRequests.build rightDifferential domains allowance allowancePositive sources nonloop⟩

/-- The maximum stage paying both original magnitude banks and both retained differential requests. -/
@[expose] def index (request : PairedChartAreaRequest leftFixed rightFixed sources target) : Nat :=
  max (max leftFixed.index rightFixed.index) (max request.left.index request.right.index)

/-- Both components use the same source list and the same later numerical stage. Full paired areas, including internal
excursions, are compared. -/
@[reducible, expose] def BankAt (differential : Differential genus) (stage : Nat) :=
  FacePrimitiveBank differential stage domains

/-- The exact original mesh's magnitude certificate on the supplied triangle readings. -/
@[reducible, expose] def RetainedMagnitude (values : Fin mesh.triangles.length → PrimitiveValues 3) :=
  EdgeMagnitude
    (owner := SourceChartComparison.ownerFromMesh mesh) values

/-- The actual triangle readings of the original retained primitive bank. -/
@[reducible, expose] def ParentReadings {differential : Differential genus} {stage : Nat}
    (bank : FacePrimitiveBank differential stage domains) := TriangleReadings
      bank mesh

/-- The paired or conjugate pair of actual original source increments selected by the retained view. -/
@[reducible, expose] def SourceValue (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (source : SourceEdge mesh.triangles.length) :=
  PairedAreaComparison.point view (source.increment leftValues) (source.increment rightValues)

/-- The corresponding paired or conjugate canonical projected-edge readings on the same original source occurrence. -/
@[reducible, expose] def ChartValue (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (source : SourceEdge mesh.triangles.length) :=
  PairedAreaComparison.point view
    (CanonicalEdgeValues.edgeValuation mesh leftValues (source.project mesh.triangulation.faces))
    (CanonicalEdgeValues.edgeValuation mesh rightValues (source.project mesh.triangulation.faces))

/-- The original source increment pairs in retained occurrence order and the selected reading view. -/
@[reducible, expose] def SourceEntries (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) := sources.map (SourceValue view
      leftValues rightValues)

/-- The canonical projected-edge increment pairs in that same original order and reading view. -/
@[reducible, expose] def ChartEntries (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) := sources.map (ChartValue view leftValues
      rightValues)

/-- The cached executable summary of the exact original source pair list. -/
@[reducible, expose] def SourceObservation (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) :=
  Observation (SourceEntries view leftValues rightValues sources)

/-- The common enlarged magnitude bound from the maximum of the two original magnitude banks. -/
@[reducible, expose] def NumericBound (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential) : Rational :=
  8 * max leftFixed.bound rightFixed.bound + 2

/-- The original ordered source/chart pairs with their retained paired or conjugate view. -/
@[reducible, expose] def PointSpecification (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) :=
  sources.map (fun occurrence => (SourceValue view leftValues rightValues occurrence, ChartValue view leftValues
    rightValues occurrence))

/-- The numerical comparison on the supplied original source observations zipped with the actual chart entries. -/
@[reducible, expose] def NumericComparison (view : View)
    (request : PairedChartAreaRequest leftFixed rightFixed sources target)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (source : SourceObservation view leftValues rightValues sources) (chart : List PrimitivePoint) :=
  Cached (List.zip source.entries chart)
    request.allowance (NumericBound leftFixed rightFixed)

set_option genInjectivity false in
/-- Provenance and magnitude readback equations for one retained differential side. -/
structure DifferentialSideLaws {differential : Differential genus}
    (fixed : FaceMagnitudeBank domains differential)
    {stage : Nat} {bank : FacePrimitiveBank differential stage domains}
    (readings : ParentReadings (mesh := mesh) bank)
    (fixedParent : FaceMagnitudeBank domains differential)
    (bankParent : BankAt differential stage)
    (magnitude : RetainedMagnitude (mesh := mesh) readings.values)
    (parent : ParentReadings (mesh := mesh) bank) : Prop where
  /-- The retained magnitude bank is exactly the supplied original bank. -/
  fixedParent_eq : fixedParent = fixed
  /-- The retained primitive bank equals the supplied original bank. -/
  bankParent_eq : bankParent = bank
  /-- The retained reading bound equals the original magnitude bank's bound. -/
  magnitude_bound : magnitude.bound = fixed.bound
  /-- The retained magnitude floor equals the original bank's floor. -/
  magnitude_index : magnitude.index = fixed.index
  /-- The retained readings are exactly the originally supplied readings. -/
  parent_eq : parent = readings

set_option genInjectivity false in
/-- Retained magnitude bank, primitive bank, magnitude certificate and triangle readings for one differential. -/
structure DifferentialSide {differential : Differential genus}
    (fixed : FaceMagnitudeBank domains differential)
    {stage : Nat} {bank : FacePrimitiveBank differential stage domains}
    (readings : ParentReadings (mesh := mesh) bank) where
  /-- The original differential magnitude bank retained by the realization. -/
  fixedParent : FaceMagnitudeBank domains differential
  /-- The actual original differential primitive bank at the shared stage. -/
  bankParent : BankAt differential stage
  /-- The magnitude certificate on the actual original triangle readings. -/
  magnitude : RetainedMagnitude (mesh := mesh) readings.values
  /-- The actual original differential triangle readings. -/
  parent : ParentReadings (mesh := mesh) bank
  /-- Provenance and magnitude readback equations for this differential side. -/
  laws : DifferentialSideLaws fixed readings fixedParent bankParent magnitude parent

set_option genInjectivity false in
/-- Retained reading view, paired chart area request and shared numerical stage. -/
structure RealizationContext (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential)
    (sources : List (SourceEdge mesh.triangles.length)) (target : Rational) where
  /-- The actual retained paired or conjugate reading view. -/
  viewParent : View
  /-- The original paired chart request retained by the comparison. -/
  requestParent : PairedChartAreaRequest leftFixed rightFixed sources target
  /-- The actual shared numerical stage of both original reading banks. -/
  sampleStage : Nat

set_option genInjectivity false in
/-- Context identity and stage-validity laws for a paired source/chart area realization. -/
structure RealizationContextLaws (view : View)
    (request : PairedChartAreaRequest leftFixed rightFixed sources target) (stage : Nat)
    (context : RealizationContext leftFixed rightFixed sources target) : Prop where
  /-- The retained view is exactly the originally supplied view. -/
  viewParent_eq : context.viewParent = view
  /-- The retained request is exactly the supplied original request. -/
  requestParent_eq : context.requestParent = request
  /-- The retained numerical stage equals the original bank stage. -/
  sampleStage_eq : context.sampleStage = stage
  /-- The actual shared stage pays the complete original request schedule. -/
  validity : request.index ≤ context.sampleStage

set_option genInjectivity false in
/-- Retained paired source observation cache and ordered source occurrence list. -/
structure SourceRetention (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) where
  /-- The supplied original paired source observation cache. -/
  sourceParent : SourceObservation view leftValues rightValues sources
  /-- The actual retained original source occurrences in order. -/
  sourceEdges : List (SourceEdge mesh.triangles.length)

set_option genInjectivity false in
/-- Acquired canonical chart increment list together with its cached executable area summary. -/
structure ChartCache where
  /-- The acquired canonical chart increment pair list. -/
  entries : List PrimitivePoint
  /-- The executable summary cached from the actual acquired chart list. -/
  summary : PairedIncrementArea.Summary entries

set_option genInjectivity false in
/-- Source retention, canonical chart readback and summary-area equality laws. -/
structure ChartComparisonLaws (view : View)
    (request : PairedChartAreaRequest leftFixed rightFixed sources target)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : ParentReadings leftBank) (rightReadings : ParentReadings rightBank)
    (source : SourceObservation view leftReadings.values rightReadings.values sources)
    (retained : SourceRetention view leftReadings.values rightReadings.values sources)
    (chartCache : ChartCache)
    (numeric : NumericComparison view request leftReadings.values rightReadings.values source chartCache.entries)
    : Prop where
  /-- The retained source observations are exactly the originally supplied cache. -/
  sourceParent_eq : retained.sourceParent = source
  /-- The retained source occurrence list equals the original request list. -/
  sourceEdges_eq : retained.sourceEdges = sources
  /-- The chart cache equals the selected view of the original canonical projected-edge readings. -/
  chart_eq : chartCache.entries = ChartEntries view leftReadings.values rightReadings.values sources
  /-- The retained numerical pair count equals the complete original source occurrence count. -/
  pairs_count : (List.zip source.entries chartCache.entries).length = sources.length
  /-- The original source summary area equals the numerical comparison's first cached area. -/
  sourceArea_eq : source.summary.areaValue = numeric.firstSummary.areaValue
  /-- The actual chart summary area equals the numerical comparison's second cached area. -/
  chartArea_eq : chartCache.summary.areaValue = numeric.secondSummary.areaValue

set_option genInjectivity false in
/-- The original request, reading parents and cached paired source/chart comparison.

Exact identities retain both magnitude banks, primitive banks, source observations, occurrence order and acquired chart
summary. -/
structure Realization (view : View)
    (request : PairedChartAreaRequest leftFixed rightFixed sources target)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : ParentReadings leftBank) (rightReadings : ParentReadings rightBank)
    (source : SourceObservation view leftReadings.values rightReadings.values sources) where
  /-- The retained reading view, paired chart area request and shared numerical stage. -/
  context : RealizationContext leftFixed rightFixed sources target
  /-- Context identity and stage-validity laws. -/
  contextLaws : RealizationContextLaws view request stage context
  /-- Retained magnitude bank, primitive bank, magnitude certificate and readings for the left differential. -/
  leftSide : DifferentialSide leftFixed leftReadings
  /-- Retained magnitude bank, primitive bank, magnitude certificate and readings for the right differential. -/
  rightSide : DifferentialSide rightFixed rightReadings
  /-- Retained paired source observation cache and ordered source occurrence list. -/
  retained : SourceRetention view leftReadings.values rightReadings.values sources
  /-- Acquired canonical chart entries and cached area summary. -/
  chartCache : ChartCache
  /-- The numerical comparison consuming the exact original source cache and acquired chart summary. -/
  numeric : NumericComparison view request leftReadings.values rightReadings.values source chartCache.entries
  /-- Source retention, canonical chart readback and summary-area equality laws. -/
  chartLaws : ChartComparisonLaws view request leftReadings rightReadings source retained chartCache numeric

constructive_injectivity Realization

namespace Realization

variable {view : View}
  {request : PairedChartAreaRequest leftFixed rightFixed sources target}
  {stage : Nat} {leftBank : FacePrimitiveBank
    leftDifferential stage domains}
  {rightBank : FacePrimitiveBank rightDifferential
    stage domains}
  {leftReadings : ParentReadings leftBank} {rightReadings : ParentReadings rightBank}
  {source : SourceObservation view leftReadings.values rightReadings.values sources}

/-- The actual retained paired or conjugate reading view. -/
abbrev viewParent (result : Realization view request leftReadings rightReadings source) : View :=
  result.context.viewParent

/-- The retained view is exactly the originally supplied view. -/
theorem viewParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.viewParent = view :=
  result.contextLaws.viewParent_eq

/-- The original paired chart request retained by the comparison. -/
abbrev requestParent (result : Realization view request leftReadings rightReadings source) :
    PairedChartAreaRequest leftFixed rightFixed sources target :=
  result.context.requestParent

/-- The retained request is exactly the supplied original request. -/
theorem requestParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.requestParent = request :=
  result.contextLaws.requestParent_eq

/-- The actual shared numerical stage of both original reading banks. -/
abbrev sampleStage (result : Realization view request leftReadings rightReadings source) : Nat :=
  result.context.sampleStage

/-- The retained numerical stage equals the original bank stage. -/
theorem sampleStage_eq (result : Realization view request leftReadings rightReadings source) :
    result.sampleStage = stage :=
  result.contextLaws.sampleStage_eq

/-- The actual shared stage pays the complete original request schedule. -/
theorem validity (result : Realization view request leftReadings rightReadings source) :
    request.index ≤ result.sampleStage :=
  result.contextLaws.validity

/-- The original left-differential magnitude bank retained by the realization. -/
abbrev leftFixedParent (result : Realization view request leftReadings rightReadings source) :
    FaceMagnitudeBank domains leftDifferential :=
  result.leftSide.fixedParent

/-- The retained left magnitude bank is exactly the supplied original bank. -/
theorem leftFixedParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.leftFixedParent = leftFixed :=
  result.leftSide.laws.fixedParent_eq

/-- The original right-differential magnitude bank retained by the realization. -/
abbrev rightFixedParent (result : Realization view request leftReadings rightReadings source) :
    FaceMagnitudeBank domains rightDifferential :=
  result.rightSide.fixedParent

/-- The retained right magnitude bank is exactly the supplied original bank. -/
theorem rightFixedParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.rightFixedParent = rightFixed :=
  result.rightSide.laws.fixedParent_eq

/-- The actual original left-differential primitive bank at the shared stage. -/
abbrev leftBankParent (result : Realization view request leftReadings rightReadings source) :
    BankAt (domains := domains) leftDifferential stage :=
  result.leftSide.bankParent

/-- The retained left primitive bank equals the supplied original bank. -/
theorem leftBankParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.leftBankParent = leftBank :=
  result.leftSide.laws.bankParent_eq

/-- The actual original right-differential primitive bank at the shared stage. -/
abbrev rightBankParent (result : Realization view request leftReadings rightReadings source) :
    BankAt (domains := domains) rightDifferential stage :=
  result.rightSide.bankParent

/-- The retained right primitive bank equals the supplied original bank. -/
theorem rightBankParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.rightBankParent = rightBank :=
  result.rightSide.laws.bankParent_eq

/-- The magnitude certificate on the actual original left triangle readings. -/
abbrev leftMagnitude (result : Realization view request leftReadings rightReadings source) :
    RetainedMagnitude (mesh := mesh) leftReadings.values :=
  result.leftSide.magnitude

/-- The retained left reading bound equals the original magnitude bank's bound. -/
theorem leftMagnitude_bound (result : Realization view request leftReadings rightReadings source) :
    result.leftMagnitude.bound = leftFixed.bound :=
  result.leftSide.laws.magnitude_bound

/-- The retained left magnitude floor equals the original bank's floor. -/
theorem leftMagnitude_index (result : Realization view request leftReadings rightReadings source) :
    result.leftMagnitude.index = leftFixed.index :=
  result.leftSide.laws.magnitude_index

/-- The magnitude certificate on the actual original right triangle readings. -/
abbrev rightMagnitude (result : Realization view request leftReadings rightReadings source) :
    RetainedMagnitude (mesh := mesh) rightReadings.values :=
  result.rightSide.magnitude

/-- The retained right reading bound equals the original magnitude bank's bound. -/
theorem rightMagnitude_bound (result : Realization view request leftReadings rightReadings source) :
    result.rightMagnitude.bound = rightFixed.bound :=
  result.rightSide.laws.magnitude_bound

/-- The retained right magnitude floor equals the original bank's floor. -/
theorem rightMagnitude_index (result : Realization view request leftReadings rightReadings source) :
    result.rightMagnitude.index = rightFixed.index :=
  result.rightSide.laws.magnitude_index

/-- The actual original left-differential triangle readings. -/
abbrev leftParent (result : Realization view request leftReadings rightReadings source) :
    ParentReadings (mesh := mesh) leftBank :=
  result.leftSide.parent

/-- The retained left readings are exactly the originally supplied readings. -/
theorem leftParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.leftParent = leftReadings :=
  result.leftSide.laws.parent_eq

/-- The actual original right-differential triangle readings. -/
abbrev rightParent (result : Realization view request leftReadings rightReadings source) :
    ParentReadings (mesh := mesh) rightBank :=
  result.rightSide.parent

/-- The retained right readings are exactly the originally supplied readings. -/
theorem rightParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.rightParent = rightReadings :=
  result.rightSide.laws.parent_eq

/-- The supplied original paired source observation cache. -/
abbrev sourceParent (result : Realization view request leftReadings rightReadings source) :
    SourceObservation view leftReadings.values rightReadings.values sources :=
  result.retained.sourceParent

/-- The retained source observations are exactly the originally supplied cache. -/
theorem sourceParent_eq (result : Realization view request leftReadings rightReadings source) :
    result.sourceParent = source :=
  result.chartLaws.sourceParent_eq

/-- The actual retained original source occurrences in order. -/
abbrev sourceEdges (result : Realization view request leftReadings rightReadings source) :
    List (SourceEdge mesh.triangles.length) :=
  result.retained.sourceEdges

/-- The retained source occurrence list equals the original request list. -/
theorem sourceEdges_eq (result : Realization view request leftReadings rightReadings source) :
    result.sourceEdges = sources :=
  result.chartLaws.sourceEdges_eq

/-- The acquired canonical chart increment pair list. -/
abbrev chart (result : Realization view request leftReadings rightReadings source) :
    List PrimitivePoint :=
  result.chartCache.entries

/-- The chart cache equals the selected view of the original canonical projected-edge readings. -/
theorem chart_eq (result : Realization view request leftReadings rightReadings source) :
    result.chart = ChartEntries view leftReadings.values rightReadings.values sources :=
  result.chartLaws.chart_eq

/-- The executable summary cached from the actual acquired chart list. -/
abbrev chartSummary (result : Realization view request leftReadings rightReadings source) :
    PairedIncrementArea.Summary result.chart :=
  result.chartCache.summary

/-- The retained numerical pair count equals the complete original source occurrence count. -/
theorem pairs_count (result : Realization view request leftReadings rightReadings source) :
    (List.zip source.entries result.chart).length = sources.length :=
  result.chartLaws.pairs_count

/-- The original source summary area equals the numerical comparison's first cached area. -/
theorem sourceArea_eq (result : Realization view request leftReadings rightReadings source) :
    source.summary.areaValue = result.numeric.firstSummary.areaValue :=
  result.chartLaws.sourceArea_eq

/-- The actual chart summary area equals the numerical comparison's second cached area. -/
theorem chartArea_eq (result : Realization view request leftReadings rightReadings source) :
    result.chartSummary.areaValue = result.numeric.secondSummary.areaValue :=
  result.chartLaws.chartArea_eq

/-- The cached actual paired source-area minus chart-area residual. -/
@[expose] def residual (result : Realization view request leftReadings rightReadings source) : Gaussian :=
  result.numeric.residual
/-- The cached complete squared-norm bound on the actual paired area residual. -/
@[expose] def areaBound (result : Realization view request leftReadings rightReadings source) : Rational :=
  result.numeric.areaBound

/-- The cached residual reads the original paired source polygon area minus the corresponding canonical chart polygon
area. -/
theorem residual_readback (result : Realization view request leftReadings rightReadings source) :
    result.residual = PairedIncrementArea.area (SourceEntries view leftReadings.values rightReadings.values sources) -
      PairedIncrementArea.area (ChartEntries view leftReadings.values rightReadings.values sources) := by
  rw [residual, result.numeric.residual_eq, ← result.sourceArea_eq, ← result.chartArea_eq,
    source.area_readback, result.chartSummary.area_eq, result.chart_eq]

/-- The cached complete area bound equals the original retained weight times its common allowance. -/
theorem budget_identity (result : Realization view request leftReadings rightReadings source) :
    result.areaBound = request.weight * request.allowance := by
  rw [areaBound, result.numeric.bound_readback, result.pairs_count,
    BoundSpecification, NumericBound, request.weight_eq]
  rw [Fraction.Field.mul_assoc,
    Fraction.Field.mul_comm request.allowance (8 * max leftFixed.bound rightFixed.bound + 2),
    ← Fraction.Field.mul_assoc]

/-- The retained weighted allowance pays the original complete paired area target. -/
theorem budget (result : Realization view request leftReadings rightReadings source) : result.areaBound ≤ target := by
  have nonnegative : 0 ≤ request.weight := request.weight_eq ▸ weight_nonnegative leftFixed rightFixed sources
  rw [result.budget_identity]
  exact (Arithmetic.mul_le_mul_of_nonneg_left_direct (request.allowance_eq ▸
    Basic.min_le_right _ _) nonnegative).trans
    (Weighted.mul_allowance_le request.positive.le nonnegative)

/-- The actual cached paired area residual satisfies the paid original target. -/
theorem pay (result : Realization view request leftReadings rightReadings source) :
  Basic.normSq result.residual ≤ target :=
  result.numeric.pay result.budget

end Realization

/-- Reuse the supplied original source observation cache, acquire canonical chart entries once, and retain the exact
input owners and complete numerical comparison. -/
@[expose] def realizeSupplied (view : View) (request : PairedChartAreaRequest leftFixed rightFixed
  sources target)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage)
    (source : SourceObservation view leftReadings.values rightReadings.values sources) :
    Realization view request leftReadings rightReadings source := by
  have fixedLater := (Data.Nat.Order.le_max_left _ _).trans later
  let retainedLeftMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh mesh) leftFixed ((Data.Nat.Order.le_max_left _ _).trans fixedLater)
      leftReadings
  let retainedRightMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh mesh) rightFixed ((Data.Nat.Order.le_max_right _ _).trans fixedLater)
      rightReadings
  have chartLater := (Data.Nat.Order.le_max_right _ _).trans later
  have leftLater := (Data.Nat.Order.le_max_left _ _).trans chartLater
  have rightLater := (Data.Nat.Order.le_max_right _ _).trans chartLater
  let magnitude := max leftFixed.bound rightFixed.bound
  have nonnegative : 0 ≤ magnitude := leftFixed.nonnegative.trans (Basic.le_max_left _ _)
  have weightNonnegative : 0 ≤ request.weight := request.weight_eq ▸ weight_nonnegative leftFixed rightFixed sources
  have allowancePositive : 0 < request.allowance := request.allowance_eq ▸ Basic.lt_min (by decide)
    (Weighted.allowance_positive request.positive weightNonnegative)
  have small : request.allowance ≤ 1 := request.allowance_eq ▸ Basic.min_le_left _ _
  have leftSource (source : SourceEdge mesh.triangles.length) :
    Basic.normSq (source.increment leftReadings.values) ≤ 4 * magnitude :=
    (retainedLeftMagnitude.source_bounded source).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Basic.le_max_left _ _) (by decide))
  have rightSource (source : SourceEdge mesh.triangles.length) :
    Basic.normSq (source.increment rightReadings.values) ≤ 4 * magnitude :=
    (retainedRightMagnitude.source_bounded source).trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Basic.le_max_right _ _) (by decide))
  let chart := ChartEntries view leftReadings.values rightReadings.values sources
  let pairs := List.zip source.entries chart
  have canonical : pairs = PointSpecification view leftReadings.values rightReadings.values sources := by
    change List.zip source.entries (ChartEntries view leftReadings.values rightReadings.values sources) = _
    rw [source.entries_eq]
    exact PairedAreaComparison.zip_maps (SourceValue view leftReadings.values rightReadings.values)
      (ChartValue view leftReadings.values rightReadings.values) sources
  have first : pairs.map Prod.fst = source.entries := by
    rw [canonical, PointSpecification, Map.map_map]
    exact source.entries_eq.symm
  have second : pairs.map Prod.snd = chart := by
    rw [canonical, PointSpecification, Map.map_map]
    rfl
  have count : pairs.length = sources.length := by rw [canonical, PointSpecification, Map.length_map]
  have errors : PairErrors pairs request.allowance := by
    intro pair member
    rw [canonical] at member
    obtain ⟨occurrence, present, equal⟩ := Map.mem_map.mp member
    rw [← equal]
    constructor
    · cases view with
      | paired =>
          change Gaussian.normSq
            (occurrence.increment leftReadings.values -
              CanonicalEdgeValues.edgeValuation mesh leftReadings.values (occurrence.project mesh.triangulation.faces))
                ≤ request.allowance
          simpa only [Basic.normSq_eq_canonical] using
            (request.left.accurate leftReadings leftLater occurrence present).le
      | conjugate =>
          change Gaussian.normSq
            (Data.Gaussian.Basic.conj (occurrence.increment leftReadings.values) -
              Data.Gaussian.Basic.conj (CanonicalEdgeValues.edgeValuation mesh leftReadings.values
                (occurrence.project mesh.triangulation.faces))) ≤ request.allowance
          rw [← EdgeMagnitude.conj_sub,
            ← Basic.normSq_eq_canonical,
            Basic.normSq_conj]
          simpa only [Basic.normSq_eq_canonical] using
            (request.left.accurate leftReadings leftLater occurrence present).le
    · cases view
      all_goals
        change Gaussian.normSq
          (occurrence.increment rightReadings.values -
            CanonicalEdgeValues.edgeValuation mesh rightReadings.values (occurrence.project mesh.triangulation.faces)) ≤
              request.allowance
        simpa only [Basic.normSq_eq_canonical] using
          (request.right.accurate rightReadings rightLater occurrence present).le
  have originalMagnitude : 4 * magnitude ≤ 8 * magnitude + 2 := by
    calc
      4 * magnitude ≤ 8 * magnitude := Arithmetic.mul_le_mul_of_nonneg_right_direct
        (by decide : (4 : Rational) ≤ 8) nonnegative
      _ = 8 * magnitude + 0 := by ring1
      _ ≤ 8 * magnitude + 2 := Arithmetic.add_le_add_direct
        (Basic.le_refl _) (by decide : (0 : Rational) ≤ 2)
  have originalBounds : FirstBounds pairs (8 * magnitude + 2) := by
    intro pair member
    rw [canonical] at member
    obtain ⟨occurrence, _, equal⟩ := Map.mem_map.mp member
    rw [← equal]
    cases view with
    | paired =>
        change Gaussian.normSq (occurrence.increment leftReadings.values) ≤ 8 * magnitude + 2 ∧
          Gaussian.normSq (occurrence.increment rightReadings.values) ≤ 8 * magnitude + 2
        constructor
        · simpa only [Basic.normSq_eq_canonical] using
            (leftSource occurrence).trans (originalMagnitude)
        · simpa only [Basic.normSq_eq_canonical] using
            (rightSource occurrence).trans (originalMagnitude)
    | conjugate =>
        change Gaussian.normSq
          (Data.Gaussian.Basic.conj (occurrence.increment leftReadings.values)) ≤ 8 * magnitude + 2 ∧
          Gaussian.normSq (occurrence.increment rightReadings.values) ≤ 8 * magnitude + 2
        constructor
        · rw [← Basic.normSq_eq_canonical,
            Basic.normSq_conj]
          exact (leftSource occurrence).trans (originalMagnitude)
        · simpa only [Basic.normSq_eq_canonical] using
            (rightSource occurrence).trans (originalMagnitude)
  have changedBounds : SecondBounds pairs (8 * magnitude + 2) := by
    intro pair member
    rw [canonical] at member
    obtain ⟨occurrence, present, equal⟩ := Map.mem_map.mp member
    rw [← equal]
    have leftAccurate : Basic.normSq
        (occurrence.increment leftReadings.values -
          CanonicalEdgeValues.edgeValuation mesh leftReadings.values (occurrence.project mesh.triangulation.faces)) ≤
            request.allowance := by
      simpa only [Basic.normSq_eq_canonical] using
        (request.left.accurate leftReadings leftLater occurrence present).le
    have rightAccurate : Basic.normSq
        (occurrence.increment rightReadings.values -
          CanonicalEdgeValues.edgeValuation mesh rightReadings.values (occurrence.project mesh.triangulation.faces)) ≤
            request.allowance := by
      simpa only [Basic.normSq_eq_canonical] using
        (request.right.accurate rightReadings rightLater occurrence present).le
    have firstOffset : Basic.normSq
        (CanonicalEdgeValues.edgeValuation mesh leftReadings.values (occurrence.project mesh.triangulation.faces) -
          occurrence.increment leftReadings.values) ≤ 1 := by
      rewrite [show CanonicalEdgeValues.edgeValuation mesh leftReadings.values (occurrence.project
        mesh.triangulation.faces) - occurrence.increment leftReadings.values =
        -(occurrence.increment leftReadings.values - CanonicalEdgeValues.edgeValuation mesh leftReadings.values
          (occurrence.project mesh.triangulation.faces)) by ring1, Basic.normSq_neg]
      exact leftAccurate.trans small
    have firstEstimate := Bounds.value_normSq_le_of_offset firstOffset
    have firstBound := (firstEstimate.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_right_direct (leftSource occurrence) 1)
        (by decide : (0 : Rational) ≤ 2))).trans_eq
      (show (2 : Rational) * (4 * magnitude + 1) = 8 * magnitude + 2 by ring1)
    have secondOffset : Basic.normSq
        (CanonicalEdgeValues.edgeValuation mesh rightReadings.values (occurrence.project mesh.triangulation.faces) -
          occurrence.increment rightReadings.values) ≤ 1 := by
      rewrite [show CanonicalEdgeValues.edgeValuation mesh rightReadings.values (occurrence.project
        mesh.triangulation.faces) - occurrence.increment rightReadings.values =
        -(occurrence.increment rightReadings.values - CanonicalEdgeValues.edgeValuation mesh rightReadings.values
          (occurrence.project mesh.triangulation.faces)) by ring1, Basic.normSq_neg]
      exact rightAccurate.trans small
    have secondEstimate := Bounds.value_normSq_le_of_offset secondOffset
    have secondBound := (secondEstimate.trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_right_direct (rightSource occurrence) 1)
        (by decide : (0 : Rational) ≤ 2))).trans_eq
      (show (2 : Rational) * (4 * magnitude + 1) = 8 * magnitude + 2 by ring1)
    cases view with
    | paired =>
        change Gaussian.normSq
          (CanonicalEdgeValues.edgeValuation mesh leftReadings.values (occurrence.project mesh.triangulation.faces)) ≤ 8
            * magnitude + 2 ∧
          Gaussian.normSq
            (CanonicalEdgeValues.edgeValuation mesh rightReadings.values (occurrence.project mesh.triangulation.faces))
              ≤ 8 * magnitude + 2
        constructor
        · simpa only [Basic.normSq_eq_canonical] using firstBound
        · simpa only [Basic.normSq_eq_canonical] using secondBound
    | conjugate =>
        change Gaussian.normSq
          (Data.Gaussian.Basic.conj
            (CanonicalEdgeValues.edgeValuation mesh leftReadings.values (occurrence.project mesh.triangulation.faces)))
              ≤ 8 * magnitude + 2 ∧
          Gaussian.normSq
            (CanonicalEdgeValues.edgeValuation mesh rightReadings.values (occurrence.project mesh.triangulation.faces))
              ≤ 8 * magnitude + 2
        constructor
        · rw [← Basic.normSq_eq_canonical,
            Basic.normSq_conj]
          exact firstBound
        · simpa only [Basic.normSq_eq_canonical] using secondBound
  let chartSummary := PairedIncrementArea.Summary.build chart
  let firstSummary := PairedAreaComparison.reindexSummary first.symm source.summary
  let secondSummary := PairedAreaComparison.reindexSummary second.symm chartSummary
  let numeric := Cached.realizeSupplied pairs request.allowance (8 * magnitude + 2)
    firstSummary secondSummary allowancePositive.le
    (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) nonnegative) (by decide)) errors originalBounds
      changedBounds
  exact { context := { viewParent := view, requestParent := request, sampleStage := stage }
          contextLaws := { viewParent_eq := rfl, requestParent_eq := rfl, sampleStage_eq := rfl, validity := later }
          leftSide := { fixedParent := leftFixed, bankParent := leftBank,
                        magnitude := retainedLeftMagnitude, parent := leftReadings,
                        laws := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
          rightSide := { fixedParent := rightFixed, bankParent := rightBank,
                         magnitude := retainedRightMagnitude, parent := rightReadings,
                         laws := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
          retained := { sourceParent := source, sourceEdges := sources }
          chartCache := { entries := chart, summary := chartSummary }
          numeric := numeric
          chartLaws := { sourceParent_eq := rfl, sourceEdges_eq := rfl, chart_eq := rfl,
                         pairs_count := count,
                         sourceArea_eq := (PairedAreaComparison.reindexSummary_area first.symm source.summary).symm,
                         chartArea_eq := (PairedAreaComparison.reindexSummary_area second.symm chartSummary).symm } }

/-- Acquire the original paired source observation once and realize its chart comparison at the paid shared stage. -/
@[expose] def realize (view : View) (request : PairedChartAreaRequest leftFixed rightFixed sources
  target)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) :
    Realization view request leftReadings rightReadings
      (Observation.realize (SourceEntries view leftReadings.values rightReadings.values sources)) :=
  realizeSupplied view request leftReadings rightReadings later
    (Observation.realize (SourceEntries view leftReadings.values rightReadings.values sources))

/-- The full paired source and canonical chart polygon areas satisfy the original requested bound, including internal
excursions. -/
theorem accurate (request : PairedChartAreaRequest leftFixed rightFixed sources target)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) :
    Basic.normSq (PairedIncrementArea.area (sources.map (fun source =>
      (⟨source.increment leftReadings.values, source.increment rightReadings.values⟩ : PrimitivePoint))) -
      PairedIncrementArea.area (sources.map (fun source =>
        (⟨edgeValuation mesh leftReadings.values (source.project mesh.triangulation.faces),
          CanonicalEdgeValues.edgeValuation mesh rightReadings.values (source.project mesh.triangulation.faces)⟩ :
            PrimitivePoint)))) ≤ target := by
  let comparison := request.realize .paired leftReadings rightReadings later
  have paid := comparison.pay
  rw [comparison.residual_readback] at paid
  exact paid

end PairedChartAreaRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.ChartAreaRequests

end
