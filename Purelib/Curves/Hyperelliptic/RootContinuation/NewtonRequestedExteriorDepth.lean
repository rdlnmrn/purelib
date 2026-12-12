module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Algebra.Field.ExplicitField
import Purelib.Data.Vector.Dependent
import Purelib.Approximation.Rational.Budget.Aggregate
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Data.Gaussian.Norm.Sum.Basic
import Purelib.Data.Gaussian.Norm.Sum.Bounds
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Curves.Hyperelliptic.Paths.RectangularDyadicPairedTrace
import Purelib.Topology.Surface.Boundary.PrimitiveAreaBounds

public import Purelib.Approximation.Budget.RequestedLengthBudget
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryAxisLocation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryFragmentArea
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.FamilyBounds
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.JunctionOwnerBounds
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnerRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.RetainedJunctions
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes
import Purelib.Integration.Path.NoisyPathArea
public import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedExteriorSides
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonBoundaryDepthRefinement
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryQueryBounds
import Purelib.Geometry.Path.Gaussian.PairedIncrementArea
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.RetainedSideBlocks
import Purelib.Topology.Polygon.Stokes
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.FineAreaRequests
import Purelib.Geometry.Rectangle.SourceIntervals
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.FineAreaRequests
import Purelib.Polynomial.Dense.Basic
import Purelib.Geometry.Rational.Box.Sample
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PeriodPrograms
import Purelib.Geometry.Rectangle.Partition.PreparedAxisPartitions
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularLocalBoundaryRequest
import Purelib.Curves.Hyperelliptic.Periods.PreparedGridPeriodPrograms
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SideRemainders
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceComparison
import Purelib.Curves.Hyperelliptic.Meshes.LiftedPuncturedGrid
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.BandOccurrenceRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.NormalizedNumerics
import Purelib.Curves.Hyperelliptic.Integration.PreparedEdgeRecasting
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceCuts
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.PairedParentRequest
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedCutPairing
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.Periods
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedGridRootClosure
import Purelib.Geometry.Rectangle.Partition.RectangularObservationMesh
import Purelib.Curves.Hyperelliptic.Paths.PreparedPathParentCaches
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Matched.FacePerimeters
import Purelib.Curves.Hyperelliptic.Meshes.Newton.Annulus.AreaRequests
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGridFaces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TwoSheetBilinearRequest
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularExteriorRequest
import Purelib.Curves.Hyperelliptic.Integration.PreparedSubdivisionModelCore
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SideCenteredRemainder
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RequestedHoleCentering
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SurfaceOccurrences
import Purelib.Curves.Hyperelliptic.RootContinuation.PreparedNewtonBandSamples
import Purelib.Curves.Hyperelliptic.Periods.PeriodMatrix
import Purelib.Curves.Hyperelliptic.Meshes.Newton.AllHoles.PrimitiveComparison
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceChordData
import Purelib.Roots.Newton.NewtonPathBudget
import Purelib.Curves.Hyperelliptic.Integration.RectangularCenteredPerimeter
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.RegularClosedBoundary
import Purelib.Curves.Hyperelliptic.Paths.RectangularPerimeterTraces
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.SourceGeometry
import Purelib.Curves.Hyperelliptic.Meshes.FramedPuncturedGrid
import Purelib.Approximation.InverseRootPolynomial
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid
import Purelib.Curves.Hyperelliptic.Branches.NewtonRequestedCutBudget
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.SegmentSideSources
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRetainedExteriorSources
import Purelib.Integration.Periods.CenteredBilinearPath
import Purelib.Polynomial.Geometry.Grid.ClearGrid
import Purelib.Curves.Hyperelliptic.Meshes.ShrinkingPuncturedGrid
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedBoundary
import Mathlib.Order.Basic
import Mathlib.Data.Nat.Basic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius

open Purelib.Data.Rat.Fraction.Order

public section

/-! A sufficient physical depth for the same retained exterior source bank. -/
namespace Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedExteriorDepth

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior

open Purelib
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonPuncturedGrid.BranchCellBank (NewtonPreparation)
open Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedBoundary (BoundaryPreparation)
open RootContinuation.NewtonRequestedExteriorSides (ComponentSourceArea ComponentPhysicalArea
  ComponentCountError ComponentTotalError RetainedExteriorSideEstimate RetainedExteriorPieceEstimate
  RetainedExteriorComponentEstimate)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.RegularDomainMeshes.RegularMeshes (Numerics)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.RetainedJunctions.RetainedPerimeterPiece (junctionCount)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (maximum maximum_nonnegative
  le_maximum)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.BoundaryAxisLocation (occurrenceAt)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedSourceReferences (PairedSourcePlan)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.FamilyBounds (PreOwnerQueries)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedOwnerRequest (OwnerRequest)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks (FragmentAreaBudget)
open Purelib.Integration.Path.NoisyPathArea (LengthErrorBudget)
open Purelib.Curves.Hyperelliptic.Normalization
open Purelib.Curves.Hyperelliptic.Periods
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Curves.Hyperelliptic.Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchCellBank curve
    branches higher}
  {preparation : NewtonPreparation original} {first second : Fin genus}
  {target radius : Rational} {floor : Nat}

open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- A retained depth after which the original component source area meets the requested squared-norm bound.

Every later refinement reuses the same original closed comparison; the certificate quantifies over the actual refined
preparation and retained source reading. -/
@[expose] def ComponentDepthPlan
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (componentIndex : Fin prepared.exterior.prepared.components.length)
    {requested : Rational} {minimum : Nat}
    (comparison :
      (prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt).prepared.ClosedBoundaryComparison
      (PeriodMatrix.standardDifferential second) (requested / 4) minimum) :=
  { depth : Nat // ∀ later, depth ≤ later →
    normSq (ComponentSourceArea (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth
      prepared
      later) componentIndex comparison) < requested }

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- The original squared dyadic mesh rate equals the corresponding quarter-radius sequence. -/
theorem physical_rate (count : Nat) (magnitude : Rational) (depth : Nat) :
    (count : Rational)^2 * (16 * magnitude^2 * ((1 / 2 : Rational)^depth)^2) =
      quarterRadius ((count : Rational)^2 * (16 * magnitude^2)) depth := by
  rw [← pow_mul, Nat.mul_comm depth 2, pow_mul, show (1 / 2 : Rational)^2 = 1 / 4 by decide,
    quarterRadius_eq_mul_pow]
  ring1

open Purelib.Algebra in
open Purelib.Data.Rat in
/-- The quarter-target source budget and one-sixteenth mesh error fit strictly within the original positive request. -/
theorem pay {requested error : Rational} (positive : 0 < requested) (small : error ≤ requested / 16) :
    2 * (requested / 4 + error + (requested / 4) / 128) < requested := by
  have bounded := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_direct
      (Arithmetic.add_le_add_direct (le_refl (requested / 4)) small)
      (le_refl ((requested / 4) / 128))) (by decide : (0 : Rational) ≤ 2)
  have coefficient : (2 : Rational) * (1 / 4 + 1 / 16 + (1 / 4) / 128) < 1 := by decide +kernel
  have paid := Arithmetic.mul_lt_mul_of_pos_right_direct coefficient positive
  have scalar : 2 * (requested / 4 + requested / 16 + (requested / 4) / 128) =
      (2 * (1 / 4 + 1 / 16 + (1 / 4) / 128)) * requested := by
    simp only [Field.ExplicitField.div_eq_mul_inv, -eq_self, -iff_self]
    ring1
  exact bounded.trans_lt (scalar.trans_lt (paid.trans_eq (one_mul _)))

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Find a finite depth that pays the original component source bound at every later refinement.

The quarter-radius search starts from the retained physical depth and preserves the original source magnitude, parent
count and closed comparison. -/
@[expose] def componentDepthPlan
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (componentIndex : Fin prepared.exterior.prepared.components.length)
    {requested : Rational} {minimum : Nat}
    (comparison :
      (prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt).prepared.ClosedBoundaryComparison
      (PeriodMatrix.standardDifferential second) (requested / 4) minimum)
    (positive : 0 < requested) : ComponentDepthPlan prepared componentIndex comparison := by
  let scale := (comparison.original.plans.length : Rational)^2 * (16 * comparison.sourceMagnitude^2)
  have nonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.sq_nonneg_direct _)
    (Arithmetic.mul_nonneg_direct (by decide) (Arithmetic.sq_nonneg_direct _))
  let depth := Geometric.Search.firstQuarterBelow scale prepared.paid.cut.exterior.prepared.energy.depth (requested /
    16)
  have accurate := Geometric.Search.firstQuarterBelow_accurate scale nonnegative
    prepared.paid.cut.exterior.prepared.energy.depth (requested / 16)
    (Field.div_pos_direct positive (by decide +kernel : (0 : Rational) < 16))
  refine ⟨depth, fun later order => ?_⟩
  let refined := NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared later
  have decreasing := quarterRadius_antitone nonnegative (order.trans
    (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth_ge prepared later))
  have physical := (physical_rate comparison.original.plans.length comparison.sourceMagnitude
    refined.paid.cut.exterior.prepared.energy.depth).trans_le (decreasing.trans accurate.le)
  have bound := (NewtonRequestedExteriorSides.retained_exterior_component_source_bound refined componentIndex
    comparison).2
  exact bound.trans_lt (pay positive physical)

open Purelib.Data.Rat in
/-- The exact original component's closed comparison at one quarter of the local target and retained source floor. -/
@[expose] def SourceReferenceAt
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (localTarget : Rational) (minimum : Nat) (componentIndex : Fin
      prepared.exterior.prepared.components.length) :=
  (prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt).prepared.ClosedBoundaryComparison
    (PeriodMatrix.standardDifferential second) (localTarget / 4) minimum

open Purelib.Data in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Read the original component source areas after refining the retained preparation to the requested depth. -/
@[expose] def SourceAreasAtDepth
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum)) (depth : Nat) : List
      Basic.Canonical :=
  let refined := NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth
  List.ofFn (fun i => ComponentSourceArea refined i (references.get i))

open Purelib.Curves.Hyperelliptic in
/-- The original component's paired source geometry for the second retained differential. -/
@[expose] def SourceGeometryAt
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (componentIndex : Fin prepared.exterior.prepared.components.length) :=
  BoundaryQueryBounds.SurfacePreparation.SourceGeometry
    (prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt).prepared
    (PeriodMatrix.standardDifferential second)

open Purelib.Data in
open Purelib.Data.Rat in
/-- Each retained source reference uses the exact right-hand chart and slope of its cached geometry. -/
@[expose] def SourceReferenceGeometry
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (geometry : Vector.DependentVector (SourceGeometryAt prepared))
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum)) : Prop :=
  ∀ i, (references.get i).original.right = (geometry.get i).right ∧
    (references.get i).original.slope = (geometry.get i).slope

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
/-- Dependent source-owner queries indexed by the original component's boundary occurrences. -/
@[expose] def ComponentQueriesAt
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (localTarget : Rational) (componentIndex : Fin prepared.exterior.prepared.components.length) :=
  let component := prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt
  Vector.DependentVector (fun outer : Fin component.prepared.occurrences.length =>
    PreOwnerQueries
      (occurrenceAt component.prepared.occurrences outer)
      (PeriodMatrix.standardDifferential second) localTarget)

open Purelib.Data in
open Purelib.Data.Rat in
/-- Original occurrence queries with separate retained source and face-stage maxima.

The dependent rows preserve component and occurrence indices, while the source floor and face index bound their
respective original query requirements. -/
structure SourceQueryRequests
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (localTarget : Rational) (minimum : Nat) where
  /-- The dependent cached request rows at the original component and occurrence indices. -/ rows :
    Vector.DependentVector (ComponentQueriesAt prepared localTarget)
  /-- The retained source-reference floor covering the requested minimum and every source query. -/ sourceMinimum : Nat
  /-- The requested original minimum lies below the retained source-reference floor. -/ minimum_le : minimum ≤
    sourceMinimum
  /-- Every exact original occurrence query's source floor lies below the retained common floor. -/ source_le : ∀
    component outer, ((rows.get component).get outer).sourceMinimum ≤ sourceMinimum
  /-- The retained common face-reading stage for the original queries. -/ faceIndex : Nat
  /-- Every original occurrence query's face stage lies below the retained common stage. -/ face_le : ∀ component outer,
    ((rows.get component).get outer).faceIndex ≤ faceIndex

constructive_injectivity SourceQueryRequests

section
open Purelib.Curves.Hyperelliptic
open Purelib.Data
open Purelib.Data.Rat
/-- Acquire the original occurrence queries and retain their exact source-floor and face-index maxima. -/
@[expose] def sourceQueryRequests
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (localTarget : Rational) (minimum : Nat) : SourceQueryRequests prepared localTarget minimum :=
  let rows : Vector.DependentVector (ComponentQueriesAt prepared localTarget) := Vector.DependentVector.ofFn (fun i =>
    let component := prepared.exterior.prepared.components[i.val]'i.isLt
    Vector.DependentVector.ofFn (fun outer => PreOwnerQueries.build
      (occurrenceAt component.prepared.occurrences outer)
      (PeriodMatrix.standardDifferential second) localTarget))
  let sourceMinimum := max minimum (rows.maximum (fun _ row => row.maximum (fun _ query => query.sourceMinimum)))
  let faceIndex := rows.maximum (fun _ row => row.maximum (fun _ query => query.faceIndex))
  ⟨rows, sourceMinimum, Data.Nat.Order.le_max_left _ _, (fun component outer =>
    (((rows.get component).get_le_maximum (fun _ query => query.sourceMinimum) outer).trans
      (rows.get_le_maximum (fun _ row => row.maximum (fun _ query => query.sourceMinimum)) component)).trans
        (Data.Nat.Order.le_max_right _ _)),
    faceIndex, fun component outer =>
      ((rows.get component).get_le_maximum (fun _ query => query.faceIndex) outer).trans
        (rows.get_le_maximum (fun _ row => row.maximum (fun _ query => query.faceIndex)) component)⟩

/-- Original reference traces satisfy separate trace, density, total-error and area-error bounds at later face stages.

Every bound retains the exact occurrence, parent piece and reference owner; area payment also requires the supplied
unit-length and tolerance conditions. -/
@[expose] def SourceTraceBounds
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum)) {density fragmentTarget :
      Rational}
    (budget : FragmentAreaBudget density fragmentTarget) (faceIndex :
      Nat) : Prop :=
  ∀ componentIndex : Fin prepared.exterior.prepared.components.length,
    let component := prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt
    let comparison := references.get componentIndex
    ∀ outer : Fin component.prepared.occurrences.length,
      let occurrence := occurrenceAt component.prepared.occurrences
        outer
      ∀ (i : Fin comparison.original.plans.length)
        (piece :
          SurfaceOccurrences.LiftedPuncturedGrid.ExteriorProgram.SurfacePreparation.ClosedBoundaryComparison.Piece
          comparison occurrence i)
        (index : Nat), faceIndex ≤ index →
        comparison.traceError occurrence i piece index ≤ budget.tolerance ∧
        comparison.traceDensity occurrence i piece index ≤ density ∧
        (∀ length tolerance, comparison.ownedTotalError occurrence i piece index length tolerance ≤
          2 * (tolerance + budget.tolerance)) ∧
        ∀ length tolerance, (0 ≤ length ∧ length ≤ 1) → 0 ≤ tolerance → tolerance ≤ budget.tolerance →
          comparison.ownedAreaError occurrence i piece index length localTarget tolerance ≤ fragmentTarget

/-- Dependent paired-owner requests indexed by the original component's boundary occurrences. -/
@[expose] def ComponentOwnersAt
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (tolerance : Rational) (componentIndex : Fin prepared.exterior.prepared.components.length) :=
  let component := prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt
  Vector.DependentVector (fun outer : Fin component.prepared.occurrences.length =>
    OwnerRequest
      (occurrenceAt component.prepared.occurrences outer)
      (PeriodMatrix.standardDifferential second) tolerance)

end

open Purelib.Data in
open Purelib.Data.Rat in
/-- Original paired-owner request rows with a common retained reading stage. -/
structure SourceOwnerRequests
    (prepared : BoundaryPreparation preparation first second target radius floor) (tolerance : Rational) where
  /-- The dependent cached request rows at the original component and occurrence indices. -/ rows :
    Vector.DependentVector (ComponentOwnersAt prepared tolerance)
  /-- The retained common stage covering the exact cached requests. -/ index : Nat
  /-- Every original paired-owner request is available at the retained common stage. -/ later : ∀ component outer,
    ((rows.get component).get outer).index ≤ index

constructive_injectivity SourceOwnerRequests

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
/-- Acquire the exact original paired-owner requests and retain their maximum reading stage. -/
@[expose] def sourceOwnerRequests
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (tolerance : Rational) (positive : 0 < tolerance) : SourceOwnerRequests prepared tolerance :=
  let rows : Vector.DependentVector (ComponentOwnersAt prepared tolerance) := Vector.DependentVector.ofFn (fun i =>
    let component := prepared.exterior.prepared.components[i.val]'i.isLt
    Vector.DependentVector.ofFn (fun outer => OwnerRequest.build
      (occurrenceAt component.prepared.occurrences outer)
      (PeriodMatrix.standardDifferential second) tolerance positive))
  ⟨rows, rows.maximum (fun _ row => row.maximum (fun _ owner => owner.index)), fun component outer =>
    ((rows.get component).get_le_maximum (fun _ owner => owner.index) outer).trans
      (rows.get_le_maximum (fun _ row => row.maximum (fun _ owner => owner.index)) component)⟩

open Purelib.Data.Rat in
open Purelib.Integration.Path in
open Purelib.Curves.Hyperelliptic.Paths in
/-- The length-error budget at the retained preparation's original physical dyadic count. -/
@[expose] def SourceReadingBudget
    (refined : BoundaryPreparation preparation first second target radius floor) (allowance : Rational) :=
  LengthErrorBudget
    (RectangularDyadicPairedTrace.dyadicCount refined.paid.cut.exterior.prepared.energy.depth) allowance

open Purelib.Data.Rat in
open Purelib.Integration.Path in
/-- Transport a length-error budget across an exact count equality while retaining padding and tolerance. -/
@[expose] def reindexReadingBudget {count otherCount : Nat} {allowance : Rational}
    (budget : LengthErrorBudget count allowance) (equal : count = otherCount) :
    LengthErrorBudget otherCount allowance :=
  { padding := budget.padding
    padding_positive := budget.padding_positive
    paid := equal ▸ budget.paid
    tolerance := budget.tolerance
    tolerance_positive := budget.tolerance_positive
    tolerance_eq := budget.tolerance_eq }

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Every original side satisfies its retained area and total estimate at all later reading stages. -/
@[expose] def SourceSideBounds
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum))
    (depth : Nat) (tolerance : Rational) (readingIndex : Nat) : Prop :=
  ∀ componentIndex : Fin prepared.exterior.prepared.components.length,
    let component := prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt
    ∀ (outer : Fin component.prepared.occurrences.length) {index : Nat} (cache :
      Numerics prepared.domains index),
      readingIndex ≤ index → RetainedExteriorSideEstimate (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth
        prepared depth) componentIndex
        (references.get componentIndex) outer cache localTarget tolerance

open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Every original physical piece meets the separate retained area and total targets at later stages. -/
@[expose] def SourcePieceBounds
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum))
    (depth : Nat) (tolerance areaTarget totalTarget : Rational) (readingIndex : Nat) : Prop :=
  ∀ (componentIndex : Fin prepared.exterior.prepared.components.length) (index : Nat), readingIndex ≤ index →
    RetainedExteriorPieceEstimate (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth)
      componentIndex (references.get componentIndex)
      index localTarget tolerance areaTarget totalTarget

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Every original component satisfies its retained physical-versus-source area estimate at later stages. -/
@[expose] def SourceComponentBounds
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum))
    (depth : Nat) (tolerance : Rational) (readingIndex : Nat) : Prop :=
  ∀ (componentIndex : Fin prepared.exterior.prepared.components.length) {index : Nat}
    (cache : Numerics prepared.domains index), readingIndex ≤
      index →
      RetainedExteriorComponentEstimate (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth)
        componentIndex
        (references.get componentIndex) cache localTarget tolerance

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks in
open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The complete physical-area sum meets the count-weighted bound from the retained component-error maximum.

The same refined preparation and cache determine every physical component, while the original count-error list and local
target pay the finite-sum estimate. -/
@[expose] def SourcePhysicalBounds
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (localTarget sourceMagnitude : Rational)
    (depth : Nat) (areaTarget totalTarget : Rational) (readingIndex : Nat) : Prop :=
  ∀ {index : Nat} (cache : Numerics prepared.domains index),
    readingIndex ≤ index →
    let refined := NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth
    let errors := List.ofFn (fun componentIndex => ComponentCountError prepared componentIndex
      sourceMagnitude areaTarget totalTarget)
    normSq (Norm.Sum.Basic.gaussianSum
      (List.ofFn (fun componentIndex => ComponentPhysicalArea refined componentIndex cache))) ≤
      (prepared.exterior.prepared.components.length : Rational)^2 *
        (2 * (maximum id errors + localTarget))

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Readings in
open Purelib.Topology.Surface.Boundary in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Every original retained physical junction meets one quarter of the owner tolerance at later reading stages. -/
@[expose] def SourceJunctionBounds
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (depth : Nat) (tolerance : Rational) (readingIndex : Nat) : Prop :=
  ∀ componentIndex : Fin prepared.exterior.prepared.components.length,
    let component := prepared.exterior.prepared.components[componentIndex.val]'componentIndex.isLt
    ∀ outer : Fin component.prepared.occurrences.length,
      let occurrence := occurrenceAt component.prepared.occurrences
        outer
      let refined := NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth
      let position := occurrence.sideOccurrence.position
      let sheet := occurrence.sideOccurrence.sheet
      let side := occurrence.sideOccurrence.side
      let mesh := (refined.paid.cut.exterior.prepared.energy.entries.get sheet).meshes.entries.get position
      ∀ (junction : Fin (junctionCount mesh
        side)) {index : Nat}
        (cache : Numerics prepared.domains index), readingIndex ≤
          index →
        let samples := ((refined.traces.samples cache first second).samples.get position).get sheet
        PrimitiveAreaBounds.PrimitivePoint.Bounded
          (RetainedJunctions.RetainedPerimeterPiece.junction samples side junction)
          (tolerance / 4)

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- A nonnegative weighted allowance is bounded by its original target. -/
private theorem allowance_le_target {target weight : Rational} (nonnegative : 0 ≤ target) (weightNonnegative :
  0 ≤ weight) :
    Budget.Weighted.allowance target weight ≤ target := by
  apply (Field.div_le_iff_pos (Arithmetic.add_pos_of_nonneg_of_pos_direct
    weightNonnegative (by decide : (0 : Rational) < 1))).mpr
  exact (le_add_of_nonneg_right (Arithmetic.mul_nonneg_direct nonnegative weightNonnegative)).trans_eq
    (by ring1)

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Rat in
/-- The retained fragment budget's tolerance is bounded by its nonnegative target. -/
theorem fragment_tolerance_le {density target : Rational}
    (budget : FragmentAreaBudget density target) (nonnegative : 0 ≤
      target) :
    budget.tolerance ≤ target := by
  have weight : 0 ≤ 320 * (4 * density + 3) + 80 * density := add_nonneg
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 320)
      (add_nonneg (Arithmetic.mul_nonneg_direct (by decide) budget.density_nonnegative) (by decide)))
    (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 80)
      budget.density_nonnegative)
  exact budget.tolerance_eq.trans_le (allowance_le_target nonnegative weight)

open Purelib.Data.Rat in
/-- One quarter of a positive rational request is strictly below that request. -/
theorem quarter_lt {requested : Rational} (positive : 0 < requested) : requested / 4 < requested := by
  apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 4)).mpr
  exact (show requested = 1 * requested by ring1).trans_lt
    ((Arithmetic.mul_lt_mul_of_pos_right_direct (by decide : (1 : Rational) < 4)
      positive).trans_eq (by ring1))

open Purelib.Approximation.Rational in
open Purelib.Data.Rat in
/-- The original per-term quarter-target allowance pays four times the squared finite count. -/
theorem count_payment {requested localTarget : Rational} (positive : 0 < requested) (count : Nat)
    (localLe : localTarget ≤ Budget.Aggregate.perTerm (requested / 4) count) :
    4 * (count : Rational)^2 * localTarget < requested := by
  have countNonnegative := Fraction.Cast.Order.natCast_le_direct (Nat.zero_le count)
  have smaller := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct localLe countNonnegative) countNonnegative
  have paid := smaller.trans_lt (Budget.Aggregate.count_mul_perTerm_lt
    (Field.div_pos_direct positive (by decide : (0 : Rational) < 4)) count)
  have scaled := Arithmetic.mul_lt_mul_of_pos_left_direct (by decide : (0 : Rational) < 4) paid
  have cancel : 4 * (requested / 4) = requested := by
    rw [mul_comm]
    exact Fraction.Field.div_mul_cancel_of_ne _ _ (by decide)
  exact (show 4 * (count : Rational)^2 * localTarget = 4 * ((count : Rational) * ((count :
    Rational) * localTarget)) by ring1).trans_lt
    (scaled.trans_eq cancel)

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks in
open Purelib.Data.Rat in
/-- A nonnegative common bound controls the finite maximum, including the empty list. -/
theorem maximum_le {Item : Type} (value : Item → Rational) (items : List Item)
    {bound : Rational} (nonnegative : 0 ≤ bound) (bounded : ∀ item ∈ items, value item ≤ bound) :
    maximum value items ≤ bound := by
  induction items with
  | nil => exact nonnegative
  | cons first rest ih =>
      exact Basic.max_le (bounded first List.mem_cons_self) (ih (fun item member => bounded item
        (List.mem_cons_of_mem _ member)))

open Purelib.Curves.Hyperelliptic in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- The retained refined physical-area sum meets the original requested bound at every later reading stage. -/
@[expose] def RequestedPhysicalBound (prepared : BoundaryPreparation preparation first second target radius floor)
    (requested : Rational) (depth readingIndex : Nat) : Prop :=
  ∀ {index : Nat} (cache : Numerics prepared.domains index),
    readingIndex ≤ index →
    normSq (Norm.Sum.Basic.gaussianSum
      (List.ofFn (fun componentIndex => ComponentPhysicalArea (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth
        prepared depth) componentIndex cache))) < requested

open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Each original component's retained total-comparison error is paid by the local target at later stages. -/
@[expose] def SourceTotalErrorsPaid
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {localTarget : Rational} {minimum : Nat}
    (references : Vector.DependentVector (SourceReferenceAt prepared localTarget minimum))
    (depth : Nat) (tolerance : Rational) (readingIndex : Nat) : Prop :=
  ∀ (componentIndex : Fin prepared.exterior.prepared.components.length) {index : Nat}
    (cache : Numerics prepared.domains index), readingIndex ≤
      index →
      ComponentTotalError (NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth) componentIndex
        (references.get componentIndex)
        cache localTarget tolerance ≤ localTarget

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks in
open Purelib.Approximation.Rational in
section

open Purelib.Curves.Hyperelliptic
open Purelib.Data
open Purelib.Data.Gaussian
open Purelib.Data.Rat
open Purelib.Curves.Hyperelliptic.RootContinuation

/-- Retained scalar target, density, unit-error and fragment-target caches for an exterior source request. -/
structure ExteriorSourceTargets where
  /-- The cached per-component target for the original aggregate request. -/
  localTarget : Rational
  /-- The cached common source density. -/
  density : Rational
  /-- The cached count-error list at unit area target and total target four. -/
  unitErrors : List Rational
  /-- The retained maximum unit count-error coefficient. -/
  coefficient : Rational
  /-- The retained weighted target for original physical fragments. -/
  fragmentTarget : Rational

/-- Retained component geometry, fragment budget, source queries and dependent source references. -/
structure ExteriorSourceQueries
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (targets : ExteriorSourceTargets) (minimum : Nat) where
  /-- The exact cached source geometry for each original component. -/
  geometry : Vector.DependentVector (SourceGeometryAt prepared)
  /-- The exact density-dependent fragment-area budget. -/
  fragmentBudget : FragmentAreaBudget targets.density targets.fragmentTarget
  /-- The retained original source and face queries at the fragment tolerance. -/
  queries : SourceQueryRequests prepared fragmentBudget.tolerance minimum
  /-- The dependent original source references at the retained query floor. -/
  references : Vector.DependentVector (SourceReferenceAt prepared targets.localTarget queries.sourceMinimum)

/-- Retained physical depth refinement, reading budget, paired-owner requests, stage floor and source areas. -/
structure ExteriorSourceRefinement
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (targets : ExteriorSourceTargets) where
  /-- The retained common physical refinement depth. -/
  depth : Nat
  /-- The cached original boundary preparation refined to the retained depth. -/
  refined : BoundaryPreparation preparation first second target radius floor
  /-- The retained length-error budget at the refined physical dyadic count. -/
  readingBudget : SourceReadingBudget refined targets.localTarget
  /-- The dependent original paired-owner requests at the retained reading tolerance. -/
  owners : SourceOwnerRequests prepared readingBudget.tolerance
  /-- The retained common stage covering the exact cached requests. -/
  index : Nat
  /-- The cached ordered original component source areas. -/
  areas : List Basic.Canonical

/-- Target, density, unit-error and fragment-allowance equations for an exterior source request. -/
structure ExteriorSourceTargetLaws
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (requested : Rational) {minimum : Nat} (targets : ExteriorSourceTargets)
    (queryData : ExteriorSourceQueries prepared targets minimum) : Prop where
  /-- The local target is the minimum of one and the exact quarter-target per-term allowance. -/
  localTarget_eq :
    targets.localTarget =
      min 1 (Approximation.Rational.Budget.Aggregate.perTerm (requested / 4)
        prepared.exterior.prepared.components.length)
  /-- The density equals the finite maximum of the original component-geometry densities. -/
  density_eq : targets.density = maximum id (List.ofFn (fun i => (queryData.geometry.get i).density))
  /-- The unit-error cache equals the original component count-error readback. -/
  unitErrors_eq : targets.unitErrors = List.ofFn (fun i => ComponentCountError prepared i targets.density 1 4)
  /-- The coefficient equals the finite maximum of the exact unit-error cache. -/
  coefficient_eq : targets.coefficient = maximum id targets.unitErrors
  /-- The fragment target is the minimum of one and the exact coefficient-weighted local allowance. -/
  fragmentTarget_eq :
    targets.fragmentTarget =
      min 1 (Approximation.Rational.Budget.Weighted.allowance targets.localTarget targets.coefficient)
  /-- The retained coefficient times the fragment target is paid by the original local target. -/
  fragment_paid : targets.coefficient * targets.fragmentTarget ≤ targets.localTarget

/-- Reference geometry, trace, refinement, tolerance and stage-ordering laws for an exterior source request. -/
structure ExteriorSourceStageLaws
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {minimum : Nat} (targets : ExteriorSourceTargets)
    (queryData : ExteriorSourceQueries prepared targets minimum)
    (refinement : ExteriorSourceRefinement prepared targets) : Prop where
  /-- Each exact reference retains its original cached right chart and slope. -/
  reference_geometry : SourceReferenceGeometry prepared queryData.geometry queryData.references
  /-- Each original reference's source magnitude is bounded by the retained density. -/
  source_magnitude_le : ∀ i, (queryData.references.get i).sourceMagnitude ≤ targets.density
  /-- The exact reference traces meet the retained fragment trace and density estimates. -/
  trace_bound : SourceTraceBounds prepared queryData.references queryData.fragmentBudget queryData.queries.faceIndex
  /-- The refined cache equals the exact depth refinement of the original preparation. -/
  refined_eq : refinement.refined = NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared refinement.depth
  /-- The retained owner tolerance lies below the original fragment tolerance. -/
  owner_tolerance_le : refinement.readingBudget.tolerance ≤ queryData.fragmentBudget.tolerance
  /-- The exact refined preparation is available by the retained common reading stage. -/
  refined_le : refinement.refined.index ≤ refinement.index
  /-- The original face queries are available by the retained common reading stage. -/
  queries_le : queryData.queries.faceIndex ≤ refinement.index
  /-- The exact paired-owner requests are available by the retained common reading stage. -/
  owners_le : refinement.owners.index ≤ refinement.index

/-- Junction, side, piece, component and total-error comparison laws for an exterior source request. -/
structure ExteriorSourceComparisonLaws
    (prepared : BoundaryPreparation preparation first second target radius floor)
    {minimum : Nat} (targets : ExteriorSourceTargets)
    (queryData : ExteriorSourceQueries prepared targets minimum)
    (refinement : ExteriorSourceRefinement prepared targets) : Prop where
  /-- The original retained junctions satisfy their separate quarter-tolerance bounds. -/
  junction_bound : SourceJunctionBounds prepared refinement.depth refinement.readingBudget.tolerance refinement.index
  /-- The original retained sides satisfy separate area and total estimates. -/
  side_bound : SourceSideBounds prepared queryData.references refinement.depth
    refinement.readingBudget.tolerance refinement.index
  /-- The original retained pieces satisfy their paid area and total targets. -/
  piece_bound : SourcePieceBounds prepared queryData.references refinement.depth refinement.readingBudget.tolerance
    targets.fragmentTarget (4 * queryData.fragmentBudget.tolerance) refinement.index
  /-- The exact retained components satisfy physical-versus-source area estimates. -/
  component_bound : SourceComponentBounds prepared queryData.references refinement.depth
    refinement.readingBudget.tolerance refinement.index
  /-- Every original component's retained total error is paid by the local target. -/
  total_errors_paid : SourceTotalErrorsPaid prepared queryData.references refinement.depth
    refinement.readingBudget.tolerance refinement.index

/-- Physical-area, readback and strict source-area sum bounds for an exterior source request. -/
structure ExteriorSourceAreaLaws
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (requested : Rational) {minimum : Nat} (targets : ExteriorSourceTargets)
    (queryData : ExteriorSourceQueries prepared targets minimum)
    (refinement : ExteriorSourceRefinement prepared targets) : Prop where
  /-- The complete original physical-area sum satisfies its count-weighted estimate. -/
  physical_bound : SourcePhysicalBounds prepared targets.localTarget targets.density refinement.depth
    targets.fragmentTarget (4 * queryData.fragmentBudget.tolerance) refinement.index
  /-- The retained physical-area sum meets the original requested strict bound. -/
  physical_accurate : RequestedPhysicalBound prepared requested refinement.depth refinement.index
  /-- The area cache equals the exact source-reference readback at the retained depth. -/
  areas_eq : refinement.areas = SourceAreasAtDepth prepared queryData.references refinement.depth
  /-- The squared norm of the exact cached source-area sum meets the original request. -/
  bounded : normSq (Norm.Sum.Basic.gaussianSum refinement.areas) < requested

/-- Cached original source geometry, requests, references and depth refinement with separate paid comparison bounds.

The package retains exact cache equations and common stage bounds, preserving the same original owners across fragment,
junction, side, component, physical and total-error certificates. -/
structure ExteriorSourceRequest
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (requested : Rational) (minimum : Nat) where
  /-- Retained scalar target, density, unit-error and fragment-target caches. -/
  targets : ExteriorSourceTargets
  /-- Retained component geometry, fragment budget, source queries and dependent source references. -/
  queryData : ExteriorSourceQueries prepared targets minimum
  /-- Retained physical depth refinement, reading budget, paired-owner requests, stage floor and source areas. -/
  refinement : ExteriorSourceRefinement prepared targets
  /-- Target, density, unit-error and fragment-allowance equations. -/
  targetLaws : ExteriorSourceTargetLaws prepared requested targets queryData
  /-- Reference geometry, trace, refinement, tolerance and stage-ordering laws. -/
  stageLaws : ExteriorSourceStageLaws prepared targets queryData refinement
  /-- Junction, side, piece, component and total-error comparison laws. -/
  comparisonLaws : ExteriorSourceComparisonLaws prepared targets queryData refinement
  /-- Physical-area, readback and strict source-area sum bounds. -/
  areaLaws : ExteriorSourceAreaLaws prepared requested targets queryData refinement

constructive_injectivity ExteriorSourceRequest

namespace ExteriorSourceRequest

variable {prepared : BoundaryPreparation preparation first second target radius floor}
  {requested : Rational} {minimum : Nat}

/-- The cached per-component target for the original aggregate request. -/
abbrev localTarget (result : ExteriorSourceRequest prepared requested minimum) : Rational :=
  result.targets.localTarget

/-- The exact cached source geometry for each original component. -/
abbrev geometry (result : ExteriorSourceRequest prepared requested minimum) :
    Vector.DependentVector (SourceGeometryAt prepared) :=
  result.queryData.geometry

/-- The cached common source density. -/
abbrev density (result : ExteriorSourceRequest prepared requested minimum) : Rational :=
  result.targets.density

/-- The cached count-error list at unit area target and total target four. -/
abbrev unitErrors (result : ExteriorSourceRequest prepared requested minimum) : List Rational :=
  result.targets.unitErrors

/-- The retained maximum unit count-error coefficient. -/
abbrev coefficient (result : ExteriorSourceRequest prepared requested minimum) : Rational :=
  result.targets.coefficient

/-- The retained weighted target for original physical fragments. -/
abbrev fragmentTarget (result : ExteriorSourceRequest prepared requested minimum) : Rational :=
  result.targets.fragmentTarget

/-- The exact density-dependent fragment-area budget. -/
abbrev fragmentBudget (result : ExteriorSourceRequest prepared requested minimum) :
    FragmentAreaBudget result.density result.fragmentTarget :=
  result.queryData.fragmentBudget

/-- The retained original source and face queries at the fragment tolerance. -/
abbrev queries (result : ExteriorSourceRequest prepared requested minimum) :
    SourceQueryRequests prepared result.fragmentBudget.tolerance minimum :=
  result.queryData.queries

/-- The dependent original source references at the retained query floor. -/
abbrev references (result : ExteriorSourceRequest prepared requested minimum) :
    Vector.DependentVector (SourceReferenceAt prepared result.localTarget result.queries.sourceMinimum) :=
  result.queryData.references

/-- The retained common physical refinement depth. -/
abbrev depth (result : ExteriorSourceRequest prepared requested minimum) : Nat :=
  result.refinement.depth

/-- The cached original boundary preparation refined to the retained depth. -/
abbrev refined (result : ExteriorSourceRequest prepared requested minimum) :
    BoundaryPreparation preparation first second target radius floor :=
  result.refinement.refined

/-- The retained length-error budget at the refined physical dyadic count. -/
abbrev readingBudget (result : ExteriorSourceRequest prepared requested minimum) :
    SourceReadingBudget result.refined result.localTarget :=
  result.refinement.readingBudget

/-- The dependent original paired-owner requests at the retained reading tolerance. -/
abbrev owners (result : ExteriorSourceRequest prepared requested minimum) :
    SourceOwnerRequests prepared result.readingBudget.tolerance :=
  result.refinement.owners

/-- The retained common stage covering the exact cached requests. -/
abbrev index (result : ExteriorSourceRequest prepared requested minimum) : Nat :=
  result.refinement.index

/-- The cached ordered original component source areas. -/
abbrev areas (result : ExteriorSourceRequest prepared requested minimum) : List Basic.Canonical :=
  result.refinement.areas

/-- The local target is the minimum of one and the exact quarter-target per-term allowance. -/
theorem localTarget_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.localTarget =
      min 1 (Approximation.Rational.Budget.Aggregate.perTerm (requested / 4)
        prepared.exterior.prepared.components.length) :=
  result.targetLaws.localTarget_eq

/-- The density equals the finite maximum of the original component-geometry densities. -/
theorem density_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.density = maximum id (List.ofFn (fun i => (result.geometry.get i).density)) :=
  result.targetLaws.density_eq

/-- The unit-error cache equals the original component count-error readback. -/
theorem unitErrors_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.unitErrors = List.ofFn (fun i => ComponentCountError prepared i result.density 1 4) :=
  result.targetLaws.unitErrors_eq

/-- The coefficient equals the finite maximum of the exact unit-error cache. -/
theorem coefficient_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.coefficient = maximum id result.unitErrors :=
  result.targetLaws.coefficient_eq

/-- The fragment target is the minimum of one and the exact coefficient-weighted local allowance. -/
theorem fragmentTarget_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.fragmentTarget =
      min 1 (Approximation.Rational.Budget.Weighted.allowance result.localTarget result.coefficient) :=
  result.targetLaws.fragmentTarget_eq

/-- The retained coefficient times the fragment target is paid by the original local target. -/
theorem fragment_paid (result : ExteriorSourceRequest prepared requested minimum) :
    result.coefficient * result.fragmentTarget ≤ result.localTarget :=
  result.targetLaws.fragment_paid

/-- Each exact reference retains its original cached right chart and slope. -/
theorem reference_geometry (result : ExteriorSourceRequest prepared requested minimum) :
    SourceReferenceGeometry prepared result.geometry result.references :=
  result.stageLaws.reference_geometry

/-- Each original reference's source magnitude is bounded by the retained density. -/
theorem source_magnitude_le (result : ExteriorSourceRequest prepared requested minimum) :
    ∀ i, (result.references.get i).sourceMagnitude ≤ result.density :=
  result.stageLaws.source_magnitude_le

/-- The exact reference traces meet the retained fragment trace and density estimates. -/
theorem trace_bound (result : ExteriorSourceRequest prepared requested minimum) :
    SourceTraceBounds prepared result.references result.fragmentBudget result.queries.faceIndex :=
  result.stageLaws.trace_bound

/-- The refined cache equals the exact depth refinement of the original preparation. -/
theorem refined_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.refined = NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared result.depth :=
  result.stageLaws.refined_eq

/-- The retained owner tolerance lies below the original fragment tolerance. -/
theorem owner_tolerance_le (result : ExteriorSourceRequest prepared requested minimum) :
    result.readingBudget.tolerance ≤ result.fragmentBudget.tolerance :=
  result.stageLaws.owner_tolerance_le

/-- The exact refined preparation is available by the retained common reading stage. -/
theorem refined_le (result : ExteriorSourceRequest prepared requested minimum) :
    result.refined.index ≤ result.index :=
  result.stageLaws.refined_le

/-- The original face queries are available by the retained common reading stage. -/
theorem queries_le (result : ExteriorSourceRequest prepared requested minimum) :
    result.queries.faceIndex ≤ result.index :=
  result.stageLaws.queries_le

/-- The exact paired-owner requests are available by the retained common reading stage. -/
theorem owners_le (result : ExteriorSourceRequest prepared requested minimum) :
    result.owners.index ≤ result.index :=
  result.stageLaws.owners_le

/-- The original retained junctions satisfy their separate quarter-tolerance bounds. -/
theorem junction_bound (result : ExteriorSourceRequest prepared requested minimum) :
    SourceJunctionBounds prepared result.depth result.readingBudget.tolerance result.index :=
  result.comparisonLaws.junction_bound

/-- The original retained sides satisfy separate area and total estimates. -/
theorem side_bound (result : ExteriorSourceRequest prepared requested minimum) :
    SourceSideBounds prepared result.references result.depth result.readingBudget.tolerance result.index :=
  result.comparisonLaws.side_bound

/-- The original retained pieces satisfy their paid area and total targets. -/
theorem piece_bound (result : ExteriorSourceRequest prepared requested minimum) :
    SourcePieceBounds prepared result.references result.depth result.readingBudget.tolerance
      result.fragmentTarget (4 * result.fragmentBudget.tolerance) result.index :=
  result.comparisonLaws.piece_bound

/-- The exact retained components satisfy physical-versus-source area estimates. -/
theorem component_bound (result : ExteriorSourceRequest prepared requested minimum) :
    SourceComponentBounds prepared result.references result.depth result.readingBudget.tolerance result.index :=
  result.comparisonLaws.component_bound

/-- The complete original physical-area sum satisfies its count-weighted estimate. -/
theorem physical_bound (result : ExteriorSourceRequest prepared requested minimum) :
    SourcePhysicalBounds prepared result.localTarget result.density result.depth
      result.fragmentTarget (4 * result.fragmentBudget.tolerance) result.index :=
  result.areaLaws.physical_bound

/-- The retained physical-area sum meets the original requested strict bound. -/
theorem physical_accurate (result : ExteriorSourceRequest prepared requested minimum) :
    RequestedPhysicalBound prepared requested result.depth result.index :=
  result.areaLaws.physical_accurate

/-- Every original component's retained total error is paid by the local target. -/
theorem total_errors_paid (result : ExteriorSourceRequest prepared requested minimum) :
    SourceTotalErrorsPaid prepared result.references result.depth result.readingBudget.tolerance result.index :=
  result.comparisonLaws.total_errors_paid

/-- The area cache equals the exact source-reference readback at the retained depth. -/
theorem areas_eq (result : ExteriorSourceRequest prepared requested minimum) :
    result.areas = SourceAreasAtDepth prepared result.references result.depth :=
  result.areaLaws.areas_eq

/-- The squared norm of the exact cached source-area sum meets the original request. -/
theorem bounded (result : ExteriorSourceRequest prepared requested minimum) :
    normSq (Norm.Sum.Basic.gaussianSum result.areas) < requested :=
  result.areaLaws.bounded

end ExteriorSourceRequest

end

open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.PairedFragmentBlocks in
open Purelib in
open Purelib.Approximation.Rational in
open Purelib.Curves.Hyperelliptic in
open Purelib.Data in
open Purelib.Data.Gaussian in
open Purelib.Data.Rat in
open Purelib.Curves.Hyperelliptic.Paths in
open Purelib.Curves.Hyperelliptic.RootContinuation in
/-- Acquire the original exterior source caches, refine their physical depth and retain all paid readback certificates.

The exact component geometry determines the density and weighted fragment allowance; retained source and owner requests
share one later reading index, and the same references supply both source and physical area bounds. -/
@[expose] def prepareExteriorSources
    (prepared : BoundaryPreparation preparation first second target radius floor)
    (requested : Rational) (positive : 0 < requested) (minimum : Nat) :
    ExteriorSourceRequest prepared requested minimum := by
  have quarterPositive := Field.div_pos_direct positive (by decide : (0 : Rational) < 4)
  let localTarget := min 1 (Budget.Aggregate.perTerm (requested / 4) prepared.exterior.prepared.components.length)
  have localPositive : 0 < localTarget := Basic.lt_min (by decide)
    (Budget.Aggregate.perTerm_positive quarterPositive prepared.exterior.prepared.components.length)
  let geometry : Vector.DependentVector (SourceGeometryAt prepared) := Vector.DependentVector.ofFn (fun i =>
    BoundaryQueryBounds.SurfacePreparation.SourceGeometry.build
      (prepared.exterior.prepared.components[i.val]'i.isLt).prepared (PeriodMatrix.standardDifferential second))
  let density := maximum id (List.ofFn (fun i => (geometry.get i).density))
  have densityNonnegative : 0 ≤ density := maximum_nonnegative _ _
  let unitErrors := List.ofFn (fun i => ComponentCountError prepared i density 1 4)
  let coefficient := maximum id unitErrors
  have coefficientNonnegative : 0 ≤ coefficient :=
    maximum_nonnegative _ _
  let fragmentTarget := min 1 (Budget.Weighted.allowance localTarget coefficient)
  have fragmentPositive : 0 < fragmentTarget := Basic.lt_min (by decide)
    (Budget.Weighted.allowance_positive localPositive coefficientNonnegative)
  have fragmentPaid : coefficient * fragmentTarget ≤ localTarget :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (Basic.min_le_right _ _)
      coefficientNonnegative).trans
      (Budget.Weighted.mul_allowance_le localPositive.le coefficientNonnegative)
  let fragmentBudget := FragmentAreaBudget.build density
    fragmentTarget
    densityNonnegative fragmentPositive
  have toleranceSmall := fragment_tolerance_le fragmentBudget
    fragmentPositive.le
  let queries := sourceQueryRequests prepared
    fragmentBudget.tolerance minimum
  let references : Vector.DependentVector (SourceReferenceAt prepared localTarget queries.sourceMinimum) :=
    Vector.DependentVector.ofFn (fun i =>
      let component := prepared.exterior.prepared.components[i.val]'i.isLt
      component.prepared.closedBoundaryComparison (PeriodMatrix.standardDifferential second) (geometry.get i).right
        (localTarget / 4) (Field.div_pos_direct localPositive (by decide : (0 : Rational) < 4))
          queries.sourceMinimum)
  have referenceGeometry : SourceReferenceGeometry prepared geometry references := by
    intro i
    have referenceEq : references.get i =
        (prepared.exterior.prepared.components[i.val]'i.isLt).prepared.closedBoundaryComparison
          (PeriodMatrix.standardDifferential second) (geometry.get i).right (localTarget / 4)
          (Field.div_pos_direct localPositive (by decide)) queries.sourceMinimum :=
      Vector.DependentVector.ofFn_get _ i
    constructor
    · exact (congrArg (fun comparison => comparison.original.right) referenceEq).trans
        ((prepared.exterior.prepared.components[i.val]'i.isLt).prepared.closedBoundaryComparison_right
          (PeriodMatrix.standardDifferential second) (geometry.get i).right (localTarget / 4)
          (Field.div_pos_direct localPositive (by decide)) queries.sourceMinimum)
    · exact (congrArg (fun comparison => comparison.original.slope) referenceEq).trans
        (((prepared.exterior.prepared.components[i.val]'i.isLt).prepared.closedBoundaryComparison_slope
        (PeriodMatrix.standardDifferential second) (geometry.get i).right (localTarget / 4)
        (Field.div_pos_direct localPositive (by decide)) queries.sourceMinimum).trans
        (geometry.get i).slope_eq.symm)
  have sourceMagnitudeBound (i : Fin prepared.exterior.prepared.components.length) : (references.get i).sourceMagnitude
    ≤ density := by
    have densityLe : (geometry.get i).density ≤ density :=
      le_maximum id (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩)
    exact ((NewtonRequestedExteriorSides.component_source_magnitude_le_slope prepared i (references.get i)).trans_eq
      (referenceGeometry i).2).trans
      ((geometry.get i).slope_le_density.trans densityLe)
  have traceBound : SourceTraceBounds prepared references fragmentBudget queries.faceIndex := by
    intro componentIndex component comparison outer occurrence i piece index later
    have trace := BoundaryQueryBounds.ClosedBoundaryComparison.requested_trace_error
      comparison occurrence i piece ((queries.rows.get componentIndex).get outer) fragmentBudget.tolerance_positive
      (queries.source_le componentIndex outer) ((queries.face_le componentIndex outer).trans later)
    have densityLe : (geometry.get componentIndex).density ≤ density :=
      le_maximum id (Data.List.OfFn.Basic.mem_ofFn.mpr
        ⟨componentIndex, rfl⟩)
    have densityBound := ((geometry.get componentIndex).density_bound comparison (referenceGeometry componentIndex).2
      occurrence (List.getElem_mem outer.isLt) i piece index).trans densityLe
    refine ⟨trace, densityBound, ?_, ?_⟩
    · intro length tolerance
      exact Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct (le_refl tolerance) ((Basic.min_le_right _ _).trans
          trace))
        (by decide : (0 : Rational) ≤ 2)
    · intro length tolerance lengthBound ownerNonnegative ownerBound
      exact BoundaryQueryBounds.ClosedBoundaryComparison.ownedAreaError_paid comparison
        occurrence i piece index fragmentBudget densityBound trace
        ownerNonnegative ownerBound lengthBound ⟨localPositive.le, Basic.min_le_left _ _⟩
  let plans := Vector.DependentVector.ofFn (fun i =>
    componentDepthPlan prepared i (references.get i)
    localPositive)
  let depth := plans.maximum (fun _ plan => plan.val)
  let refined := NewtonBoundaryDepthRefinement.BoundaryPreparation.atDepth prepared depth
  let reading := Approximation.Budget.RequestedLengthBudget.requested
    (RectangularDyadicPairedTrace.dyadicCount refined.paid.cut.exterior.prepared.energy.depth)
    localTarget fragmentBudget.tolerance localPositive fragmentBudget.tolerance_positive
  let readingBudget : SourceReadingBudget refined localTarget := reading.budget
  let owners := sourceOwnerRequests prepared
    readingBudget.tolerance readingBudget.tolerance_positive
  let index := max refined.index (max queries.faceIndex owners.index)
  have refinedLe : refined.index ≤ index := Data.Nat.Order.le_max_left _ _
  have queriesLe : queries.faceIndex ≤ index := (Data.Nat.Order.le_max_left _ _).trans (Data.Nat.Order.le_max_right _ _)
  have ownersLe : owners.index ≤ index := (Data.Nat.Order.le_max_right _ _).trans (Data.Nat.Order.le_max_right _ _)
  have pieceBound : SourcePieceBounds prepared references depth readingBudget.tolerance fragmentTarget (4 *
    fragmentBudget.tolerance) index := by
    intro componentIndex stage later
    apply NewtonRequestedExteriorSides.retained_exterior_piece_bound refined componentIndex (references.get
      componentIndex) stage localTarget readingBudget.tolerance
      fragmentTarget (4 * fragmentBudget.tolerance)
    intro outer occurrence i piece length lengthBound
    have scalar := traceBound componentIndex outer i piece stage (queriesLe.trans later)
    refine ⟨scalar.2.2.2 length readingBudget.tolerance lengthBound readingBudget.tolerance_positive.le
      reading.tolerance_le, ?_⟩
    have total := (scalar.2.2.1 length readingBudget.tolerance).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct reading.tolerance_le (le_refl fragmentBudget.tolerance)) (by
          decide))
    exact total.trans_eq (by ring1)
  have junctionBound : SourceJunctionBounds prepared depth readingBudget.tolerance index := by
    intro componentIndex component outer occurrence surface position sheet side mesh junction stage cache later samples
    exact JunctionOwnerBounds.SurfaceOccurrence.retained_junction_bound occurrence
      ((surface.traces.get position).get sheet)
      (cache.normalize.get first) (cache.normalize.get second) samples side junction
      ((owners.rows.get componentIndex).get outer) (((owners.later componentIndex outer).trans ownersLe).trans later)
  have sideBound : SourceSideBounds prepared references depth readingBudget.tolerance index := by
    intro componentIndex component outer stage cache later
    let occurrence := occurrenceAt component.prepared.occurrences
      outer
    have meshDepth := refined.paid.cut.exterior.prepared.energy.mesh_depth
      occurrence.sideOccurrence.sheet occurrence.sideOccurrence.position
    let budget := reindexReadingBudget readingBudget
      (congrArg RectangularDyadicPairedTrace.dyadicCount meshDepth.symm)
    exact NewtonRequestedExteriorSides.retained_exterior_side_bound refined componentIndex (references.get
      componentIndex) outer cache budget
      ((owners.rows.get componentIndex).get outer) (((owners.later componentIndex outer).trans ownersLe).trans later)
  let areas := List.ofFn (fun i => ComponentSourceArea refined i (references.get i))
  have componentBound : SourceComponentBounds prepared references depth readingBudget.tolerance index := by
    intro componentIndex stage cache later
    exact NewtonRequestedExteriorSides.retained_exterior_component_bound refined componentIndex (references.get
      componentIndex) cache
      (fun outer => sideBound componentIndex outer cache later)
  have each (i : Fin prepared.exterior.prepared.components.length) :
      normSq (ComponentSourceArea refined i (references.get i)) ≤ localTarget := by
    have later := plans.get_le_maximum (fun _ plan => plan.val) i
    have paid := (plans.get i).property depth later
    exact paid.le
  have physicalBound : SourcePhysicalBounds prepared localTarget density depth fragmentTarget (4 *
    fragmentBudget.tolerance) index := by
    intro stage cache later surface errors
    let maximum := maximum id errors
    have physicalEach (i : Fin prepared.exterior.prepared.components.length) :
        normSq (ComponentPhysicalArea refined i cache) ≤ 2 * (maximum + localTarget) := by
      have bound := NewtonRequestedExteriorSides.retained_exterior_component_physical_bound refined i (references.get i)
        cache
        (componentBound i cache later) (each i)
      have totalNonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
        fragmentBudget.tolerance_positive.le
      have toleranceLe : readingBudget.tolerance ≤ 4 * fragmentBudget.tolerance :=
        reading.tolerance_le.trans ((le_add_of_nonneg_right
          (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3)
            fragmentBudget.tolerance_positive.le)).trans_eq (by ring1))
      have paidError := NewtonRequestedExteriorSides.component_comparison_error_paid refined i (references.get i) cache
        fragmentPositive.le
        totalNonnegative toleranceLe (sourceMagnitudeBound i) (pieceBound i stage later)
      have countLe : ComponentCountError prepared i density fragmentTarget (4 * fragmentBudget.tolerance) ≤ maximum :=
        le_maximum id (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩)
      have errorLe := paidError.trans ((NewtonRequestedExteriorSides.component_count_error_atDepth prepared i density
        depth
        fragmentTarget (4 * fragmentBudget.tolerance)).trans_le countLe)
      exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct errorLe (le_refl localTarget)) (by decide))
    have aggregate := Norm.Sum.Bounds.normSq_sum_le
      (List.ofFn (fun i => ComponentPhysicalArea refined i cache)) (2 * (maximum + localTarget)) (by
        intro value member; obtain ⟨i, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member; exact physicalEach i)
    rw [Data.List.OfFn.Basic.length_ofFn] at aggregate
    change _ ≤ (prepared.exterior.prepared.components.length : Rational) *
      ((prepared.exterior.prepared.components.length : Rational) * (2 * (maximum + localTarget))) at aggregate
    exact aggregate.trans_eq (by ring1)
  have countErrorPaid (i : Fin prepared.exterior.prepared.components.length) :
      ComponentCountError prepared i density fragmentTarget (4 * fragmentBudget.tolerance) ≤ localTarget := by
    have scaled := NewtonRequestedExteriorSides.component_count_error_scale prepared i density fragmentTarget (4 *
      fragmentBudget.tolerance)
      densityNonnegative fragmentPositive.le (Basic.min_le_left _ _)
      (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
        fragmentBudget.tolerance_positive.le)
      (Arithmetic.mul_le_mul_of_nonneg_left_direct toleranceSmall (by
          decide : (0 : Rational) ≤ 4))
    have unitLe : ComponentCountError prepared i density 1 4 ≤ coefficient :=
      le_maximum id (Data.List.OfFn.Basic.mem_ofFn.mpr ⟨i, rfl⟩)
    exact scaled.trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct unitLe fragmentPositive.le).trans
      ((mul_comm fragmentTarget coefficient).trans_le fragmentPaid))
  have totalErrorsPaid : SourceTotalErrorsPaid prepared references depth readingBudget.tolerance index := by
    intro i stage cache later
    have totalNonnegative := Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 4)
      fragmentBudget.tolerance_positive.le
    have toleranceLe : readingBudget.tolerance ≤ 4 * fragmentBudget.tolerance :=
      reading.tolerance_le.trans ((le_add_of_nonneg_right
        (Arithmetic.mul_nonneg_direct (by decide : (0 : Rational) ≤ 3)
          fragmentBudget.tolerance_positive.le)).trans_eq (by ring1))
    have bound := NewtonRequestedExteriorSides.component_total_error_paid refined i (references.get i) cache
      fragmentPositive.le
      totalNonnegative densityNonnegative toleranceLe
      (Arithmetic.mul_le_mul_of_nonneg_left_direct toleranceSmall (by
          decide : (0 : Rational) ≤ 4))
      (sourceMagnitudeBound i) (pieceBound i stage later)
    exact bound.trans ((NewtonRequestedExteriorSides.component_count_error_atDepth prepared i density depth
      fragmentTarget
      (4 * fragmentBudget.tolerance)).trans_le (countErrorPaid i))
  have physicalAccurate : RequestedPhysicalBound prepared requested depth index := by
    intro stage cache later
    let errors := List.ofFn (fun i => ComponentCountError prepared i density fragmentTarget (4 *
      fragmentBudget.tolerance))
    have errorsPaid : maximum id errors ≤ localTarget :=
      maximum_le _ _ localPositive.le (by
        intro value member; obtain ⟨i, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member; exact countErrorPaid i)
    have bounded := (physicalBound cache later).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Arithmetic.add_le_add_direct errorsPaid (le_refl localTarget)) (by
              decide : (0 : Rational) ≤ 2))
        (Arithmetic.sq_nonneg_direct _))
    have paid := count_payment positive
      prepared.exterior.prepared.components.length (Basic.min_le_right _ _ : localTarget ≤ _)
    exact bounded.trans_lt ((show (prepared.exterior.prepared.components.length : Rational)^2 * (2 *
      (localTarget + localTarget)) =
      4 * (prepared.exterior.prepared.components.length : Rational)^2 * localTarget by ring1).trans_lt paid)
  have aggregate := Norm.Sum.Bounds.normSq_sum_le areas
    (Budget.Aggregate.perTerm (requested / 4) prepared.exterior.prepared.components.length) (by
    intro value member
    obtain ⟨i, rfl⟩ := Data.List.OfFn.Basic.mem_ofFn.mp member
    exact (each i).trans (Basic.min_le_right _ _))
  rw [Data.List.OfFn.Basic.length_ofFn] at aggregate
  exact
    { targets :=
        { localTarget := localTarget
          density := density
          unitErrors := unitErrors
          coefficient := coefficient
          fragmentTarget := fragmentTarget }
      queryData :=
        { geometry := geometry
          fragmentBudget := fragmentBudget
          queries := queries
          references := references }
      refinement :=
        { depth := depth
          refined := refined
          readingBudget := readingBudget
          owners := owners
          index := index
          areas := areas }
      targetLaws :=
        { localTarget_eq := rfl
          density_eq := rfl
          unitErrors_eq := rfl
          coefficient_eq := rfl
          fragmentTarget_eq := rfl
          fragment_paid := fragmentPaid }
      stageLaws :=
        { reference_geometry := referenceGeometry
          source_magnitude_le := sourceMagnitudeBound
          trace_bound := traceBound
          refined_eq := rfl
          owner_tolerance_le := reading.tolerance_le
          refined_le := refinedLe
          queries_le := queriesLe
          owners_le := ownersLe }
      comparisonLaws :=
        { junction_bound := junctionBound
          side_bound := sideBound
          piece_bound := pieceBound
          component_bound := componentBound
          total_errors_paid := totalErrorsPaid }
      areaLaws :=
        { physical_bound := physicalBound
          physical_accurate := physicalAccurate
          areas_eq := rfl
          bounded := (aggregate.trans_lt (Budget.Aggregate.count_mul_perTerm_lt quarterPositive _)).trans
            (quarter_lt positive) } }

end Purelib.Curves.Hyperelliptic.RootContinuation.NewtonRequestedExteriorDepth
