module

import Purelib.Data.List.Map
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.Primitives
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.RegularBounds
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexTree
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalExteriorCollar
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.ReciprocalInnerInverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalModels
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy
import Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility
import Purelib.Riemann.Integration.PreparedSubdivisionModelCore
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Riemann.Readings.PreparedObservationCoercivity
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSources
public import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PathValues
import Purelib.Integration.Path.Dyadic.DyadicPrimitivePaths
import Init.Prelude
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Basic
import Mathlib.Order.Defs.PartialOrder
import Purelib.Approximation.Gaussian.Division.Prepared.Basic
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcOwners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartReadings
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.HyperellipticReciprocal
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Polynomial.Dense.Evaluation
import Purelib.Riemann.Integration.PreparedConstantModels
import Purelib.Riemann.Normalization.InverseModelRootChannels
import Purelib.Riemann.Normalization.InverseModelRootSamples
import Purelib.Riemann.RootContinuation.CertifiedSquareRoot
import Purelib.Riemann.RootContinuation.SquareRootChannelOwnership
import Purelib.Riemann.Topology.SquareRootContinuationChain
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Nat.Order
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Sampling
import Purelib.Approximation.Request.PairedFloors
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.CoordinateSamples
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Cap.RootCoordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Coordinates
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.EndpointComparison
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Inverse
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Owners
import Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCommonCover
import Purelib.Polynomial.Dense.Gaussian.Reciprocal.Bounds
import Purelib.Riemann.Normalization.InverseModelRootRequests

section

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSources

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule.BasisTreeSources

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PathValues.BasisTreeSources

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations

open Purelib.Geometry.Rectangle.Partition

open Purelib.Integration.Path.Dyadic

open Purelib.LinearAlgebra.Gaussian.Energy

open Purelib.Riemann.Normalization

open Purelib.Riemann.Readings

public section

/-! Use fixed common-interval owners throughout the acquired chart tree;
its source side is the literal dyadic pullback path. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTree

open Purelib.Data

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests (BasisSourceRequest)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cell Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels (RootModel)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests (Reading)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule (EndpointSources BasisTreeSources)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule.BasisTreeSources (Plans)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule.BasisTreeSources.Plans (Evaluation)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxPartitions (midpoint_between)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexTree (Tree)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexPaths (TreeReadings)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.PathValues.BasisTreeSources.Plans (pathValues)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEndpointReadings.Point (ReadingView)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonPrimitiveSamples.BasisSourceLocations
  (PrimitiveBank)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ArcSamples (Data Sample)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : ParameterEdge} {cell :
    Cell data edge}
  {regular : RegularBounds.Data cap} {model :
    RootModel cell}
  {parameter target sourceTarget : Coordinate} {floor sourceFloor :
    Nat}
  {covers : BasisSourceCovers parent}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

variable {cover : Cover data}

namespace BasisTreeSources

/-- Every midpoint keeps the interval's retained source cells. -/
@[expose] def onInterval (interval : BasisCommonInterval cover covers) (sourceTarget :
  Coordinate)
    (positive : 0 < sourceTarget) (sourceFloor : Nat) :
    {depth : Nat} → {first last : Coordinate} → (tree : Tree regular model target floor
      depth first last) →
    interval.edge.left.parameter ≤ first → last ≤ interval.edge.right.parameter → first ≤ last →
    BasisTreeSources covers sourceTarget sourceFloor tree
  | _, _, _, .leaf _ _, _, _, _ => ⟨⟩
  | _, _, _, .node middle left right, lower, upper, ordered =>
      let between := midpoint_between ordered
      ⟨EndpointSources.onInterval middle interval ⟨lower.trans between.1, between.2.trans upper⟩ sourceTarget positive
        sourceFloor,
        BasisTreeSources.onInterval interval
          sourceTarget positive sourceFloor left lower (between.2.trans upper) between.1,
        BasisTreeSources.onInterval interval
          sourceTarget positive sourceFloor right (lower.trans between.1) upper between.2⟩

namespace Plans

variable {index readingStage minimum : Nat} {box : Geometry.Rational.Box}
  {capSample : Cap.Primitives.Sample cap differential index box}
  {polynomials : RegularBasisPolynomials cap
    index box}
  {comparison : Data regular cell}
  {sample : Sample comparison capSample}

/-- Full path readback, including all interior excursions, for the existing chart-path acquisition with interval-owned
source requests. -/
theorem onInterval_path (interval : BasisCommonInterval cover covers)
    (positive : 0 < sourceTarget) (bank : BasisSourceLocations.SampleBank covers index)
    (originals : PrimitiveBank covers index) (coefficients :
      GaussianVector genus) :
    {depth : Nat} → {first last : Coordinate} → (tree : Tree regular model target floor
      depth first last) →
    (lower : interval.edge.left.parameter ≤ first) → (upper : last ≤ interval.edge.right.parameter) → (ordered : first ≤
      last) →
    (plans : Plans polynomials minimum tree
      (onInterval interval
      sourceTarget positive sourceFloor tree lower upper ordered)) →
    (readings : TreeReadings sample readingStage tree) →
    (evaluated : Evaluation bank tree
      (onInterval interval
      sourceTarget positive sourceFloor tree lower upper ordered) plans readings) →
    (before : Reading regular model sample first target floor readingStage) →
    (after : Reading regular model sample last target floor readingStage) →
    (firstSource lastSource : Gaussian) →
    (firstEq : firstSource = (BasisCommonInterval.primitiveSample interval regular polynomials originals
      bank).pullbackValue coefficients first) →
    (lastEq : lastSource = (BasisCommonInterval.primitiveSample interval regular polynomials originals
      bank).pullbackValue coefficients last) →
    (firstClose : Gaussian.Norm.Basic.normSq (firstSource - polynomials.value coefficients
      before.root.coordinate) ≤
      10 * sourceTarget * PreparedObservationCoercivity.coefficientNormSq coefficients) →
    (lastClose : Gaussian.Norm.Basic.normSq (lastSource - polynomials.value coefficients
      after.root.coordinate) ≤
      10 * sourceTarget * PreparedObservationCoercivity.coefficientNormSq coefficients) →
    (pathValues bank coefficients tree _ plans readings evaluated before after ordered firstSource lastSource
      firstClose lastClose).pairs.map Prod.fst =
      DyadicPrimitivePaths.dyadicIncrements ((BasisCommonInterval.primitiveSample interval regular polynomials originals
        bank).pullbackValue coefficients)
        depth first last
  | _, _, _, .leaf _ _, _, _, _, _, _, _, _, _, _, _, firstEq, lastEq, _, _ => by
      change [_ - _] = [_ - _]
      rw [firstEq, lastEq]
  | _, _, _, .node middle left right, lower, upper, ordered, plans, readings, evaluated, before, after,
      firstSource, lastSource, firstEq, lastEq, firstClose, lastClose => by
      have middleEq := EndpointSources.onInterval_value evaluated.1 originals coefficients
      have middleClose := evaluated.1.evaluated.accurate coefficients
      have between := midpoint_between ordered
      change List.map (Prod.fst : Gaussian × Gaussian →
        Gaussian) (_ ++ _) = _
      rw [List.Map.map_append, DyadicPrimitivePaths.dyadicIncrements]
      exact congrArg₂ List.append

          (onInterval_path
          interval positive bank originals coefficients left lower (between.2.trans upper) between.1
          plans.2.1 readings.2.1 evaluated.2.1 before readings.1.reading firstSource _ firstEq middleEq firstClose
            middleClose)

          (onInterval_path
          interval positive bank originals coefficients right (lower.trans between.1) upper between.2
          plans.2.2 readings.2.2 evaluated.2.2 readings.1.reading after _ lastSource middleEq lastEq middleClose
            lastClose)

end Plans
end BasisTreeSources
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTree

end

section

open Purelib

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartSources

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonChartTree

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexTree

open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels

open Purelib.Riemann.Normalization

public section

/-! Prepare both endpoint and midpoint source owners before acquiring any
polynomial or root readings on one common interval. -/
namespace Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Riemann.Normalization.InverseRootPolynomial (Gaussian Coordinate)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceLocations (BasisSourceCovers BasisSourceLocations)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.SourceRequests (BasisSourceRequest)
open Purelib.Riemann.Branches.UniformPrimitiveSheetCompatibility (PreparedPatch)
open Purelib.Riemann.Branches.ClearSheetContinuation.Subdivision (ParameterEdge)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalCover (Cell Cover)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.UniformReciprocalRootChannels (RootModel)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexRequests (Prepared)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.VertexTree (Tree)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.EndpointSchedule (EndpointSources BasisTreeSources)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.ChartEndpointReadings.Point (ReadingView)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Exterior.CapBasisEnergy (RegularBasisPolynomials)
open Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.CommonCover (BasisCommonInterval)

variable {genus count : Nat} {curve : HyperellipticCurve genus} {differential :
  Differential genus}
  {collar : ReciprocalExteriorCollar.Data curve} {cap :
    ReciprocalInnerInverse.Data curve collar}
  {parent : Riemann.Integration.PreparedSubdivisionModelCore.CenteredEdge curve differential}
  {patch : PreparedPatch parent} {data :
    UniformReciprocalModels.Data patch count}
  {edge : ParameterEdge} {cell :
    Cell data edge}
  {regular : RegularBounds.Data cap} {model :
    RootModel cell}
  {parameter target sourceTarget : Coordinate} {floor sourceFloor :
    Nat}
  {covers : BasisSourceCovers parent}

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr)

variable {cover : Cover data}

namespace BasisIntervalChartRequest

variable (interval : BasisCommonInterval cover
  covers) (regular : RegularBounds.Data cap)

/-- The original reciprocal root model of the retained common interval's anchor cell. -/
@[expose] def Model := RootModel.build interval.anchor.cell

/-- The original chart request at the retained common interval's first parameter. -/
@[expose] def First (target : Coordinate) (floor : Nat) := Prepared regular
  (Model interval)
  interval.edge.left.parameter target floor
/-- The original chart request at the retained common interval's last parameter. -/
@[expose] def Last (target : Coordinate) (floor : Nat) := Prepared regular
  (Model interval)
  interval.edge.right.parameter target floor
/-- The original dyadic chart request tree between the retained interval endpoints. -/
@[expose] def Vertices (depth : Nat) (target : Coordinate) (floor : Nat) :=
  Tree regular
    (Model interval)
    target floor depth interval.edge.left.parameter interval.edge.right.parameter

end BasisIntervalChartRequest

set_option genInjectivity false in
/-- Positivity and caching specification equalities for an interval chart request. -/
structure BasisIntervalChartRequestLaws (interval : BasisCommonInterval cover covers)
    (regular : RegularBounds.Data cap) (depth : Nat) (target sourceTarget : Coordinate)
    (floor sourceFloor : Nat)
    (first : BasisIntervalChartRequest.First interval regular target floor)
    (last : BasisIntervalChartRequest.Last interval regular target floor)
    (tree : BasisIntervalChartRequest.Vertices interval regular depth target floor)
    (firstSources : EndpointSources first covers sourceTarget sourceFloor)
    (lastSources : EndpointSources last covers sourceTarget sourceFloor)
    (treeSources : BasisTreeSources covers sourceTarget sourceFloor tree)
    (stage : Nat) : Prop where
  /-- The retained original basis-source tolerance is strictly positive. -/
  source_positive : 0 < sourceTarget
  /-- The first source request is exactly the original interval-based endpoint selection. -/
  firstSources_eq :
    firstSources = EndpointSources.onInterval first interval ⟨le_rfl, interval.ordered⟩
      sourceTarget source_positive sourceFloor
  /-- The last source request is exactly the original interval-based endpoint selection. -/
  lastSources_eq :
    lastSources = EndpointSources.onInterval last interval ⟨interval.ordered, le_rfl⟩
      sourceTarget source_positive sourceFloor
  /-- The source tree is exactly the original interval-based selection on that same chart tree. -/
  treeSources_eq :
    treeSources = BasisTreeSources.onInterval interval sourceTarget source_positive sourceFloor
      tree le_rfl le_rfl interval.ordered
  /-- The common stage is exactly the maximum of all retained endpoint, vertex and source request stages. -/
  index_eq :
    stage = max (max first.request.index (max last.request.index tree.index))
      (max firstSources.request.index
        (max lastSources.request.index (BasisTreeSources.index tree treeSources)))

set_option genInjectivity false in
/-- The complete original chart and basis-source schedule for one retained common interval.

Both endpoint requests, the dyadic tree and every corresponding source owner are fixed before numerical acquisition. -/
structure BasisIntervalChartRequest (interval : BasisCommonInterval cover covers)
    (regular : RegularBounds.Data cap) (depth : Nat) (target sourceTarget : Coordinate) (floor
      sourceFloor : Nat) where
  /-- The actual original chart request at the first retained interval endpoint. -/
  first : BasisIntervalChartRequest.First interval regular target floor
  /-- The actual original chart request at the last retained interval endpoint. -/
  last : BasisIntervalChartRequest.Last interval regular target floor
  /-- The complete original dyadic chart request tree on this retained interval. -/
  tree : BasisIntervalChartRequest.Vertices interval regular depth target floor
  /-- The actual original basis-source requests at the retained first chart endpoint. -/
  firstSources : EndpointSources first covers sourceTarget sourceFloor
  /-- The actual original basis-source requests at the retained last chart endpoint. -/
  lastSources : EndpointSources last covers sourceTarget sourceFloor
  /-- The complete original basis-source request tree on the retained chart vertices. -/
  treeSources : BasisTreeSources covers sourceTarget sourceFloor tree
  /-- The cached common stage paying all original chart and basis-source requests. -/
  index : Nat
  /-- Positivity and caching specification equalities for the interval chart request. -/
  laws : BasisIntervalChartRequestLaws interval regular depth target sourceTarget floor sourceFloor
    first last tree firstSources lastSources treeSources index

constructive_injectivity BasisIntervalChartRequest

namespace BasisIntervalChartRequest

/-- Prepare the original endpoint and dyadic chart owners with their matching basis-source requests, caching one common
paid stage. -/
@[expose] def build (interval : BasisCommonInterval cover covers) (regular : RegularBounds.Data cap)
    (depth : Nat) (target sourceTarget : Coordinate) (positive : 0 < target) (sourcePositive : 0 <
      sourceTarget)
    (floor sourceFloor : Nat) :
      BasisIntervalChartRequest interval regular
      depth target sourceTarget floor sourceFloor := by
  let model := Model
    interval
  have firstInside := And.intro interval.anchor.lower (interval.ordered.trans interval.anchor.upper)
  have lastInside := And.intro (interval.anchor.lower.trans interval.ordered) interval.anchor.upper
  let first := Prepared.build regular model interval.edge.left.parameter firstInside target positive floor
  let last := Prepared.build regular model interval.edge.right.parameter lastInside target positive floor
  let tree := Tree.build regular model target positive floor depth _ _ firstInside lastInside interval.ordered
  let firstSources := EndpointSources.onInterval first interval ⟨le_rfl, interval.ordered⟩ sourceTarget sourcePositive
    sourceFloor
  let lastSources := EndpointSources.onInterval last interval ⟨interval.ordered, le_rfl⟩ sourceTarget sourcePositive
    sourceFloor
  let treeSources := BasisTreeSources.onInterval interval sourceTarget sourcePositive sourceFloor tree le_rfl le_rfl
    interval.ordered
  let index := max (max first.request.index (max last.request.index tree.index))
    (max firstSources.request.index (max lastSources.request.index (BasisTreeSources.index tree treeSources)))
  exact
    { first
      last
      tree
      firstSources
      lastSources
      treeSources
      index
      laws := by
        exact
          { source_positive := sourcePositive
            firstSources_eq := rfl
            lastSources_eq := rfl
            treeSources_eq := rfl
            index_eq := rfl } }

variable {interval : BasisCommonInterval cover
  covers} {depth : Nat}

/-- The retained original basis-source tolerance is strictly positive. -/
theorem source_positive (request : BasisIntervalChartRequest interval regular depth target
    sourceTarget floor sourceFloor) :
    0 < sourceTarget :=
  request.laws.source_positive

/-- The first source request is exactly the original interval-based endpoint selection. -/
theorem firstSources_eq (request : BasisIntervalChartRequest interval regular depth target
    sourceTarget floor sourceFloor) :
    request.firstSources = EndpointSources.onInterval request.first interval ⟨le_rfl, interval.ordered⟩
      sourceTarget request.source_positive sourceFloor :=
  request.laws.firstSources_eq

/-- The last source request is exactly the original interval-based endpoint selection. -/
theorem lastSources_eq (request : BasisIntervalChartRequest interval regular depth target
    sourceTarget floor sourceFloor) :
    request.lastSources = EndpointSources.onInterval request.last interval ⟨interval.ordered, le_rfl⟩
      sourceTarget request.source_positive sourceFloor :=
  request.laws.lastSources_eq

/-- The source tree is exactly the original interval-based selection on that same chart tree. -/
theorem treeSources_eq (request : BasisIntervalChartRequest interval regular depth target
    sourceTarget floor sourceFloor) :
    request.treeSources = BasisTreeSources.onInterval interval sourceTarget request.source_positive
      sourceFloor request.tree le_rfl le_rfl interval.ordered :=
  request.laws.treeSources_eq

/-- The common stage is exactly the maximum of all retained endpoint, vertex and source request stages. -/
theorem index_eq (request : BasisIntervalChartRequest interval regular depth target
    sourceTarget floor sourceFloor) :
    request.index =
      max (max request.first.request.index (max request.last.request.index request.tree.index))
        (max request.firstSources.request.index
          (max request.lastSources.request.index
            (BasisTreeSources.index request.tree request.treeSources))) :=
  request.laws.index_eq

/-- The cached common stage pays the original retained first request stage. -/
theorem first_le (request :
  BasisIntervalChartRequest interval regular
  depth target sourceTarget floor sourceFloor) :
    request.first.request.index ≤ request.index :=
  ((Data.Nat.Order.le_max_left ..).trans (Data.Nat.Order.le_max_left ..)).trans_eq request.index_eq.symm

/-- The cached common stage pays the original retained last request stage. -/
theorem last_le (request :
  BasisIntervalChartRequest interval regular
  depth target sourceTarget floor sourceFloor) :
    request.last.request.index ≤ request.index :=
  ((Data.Nat.Order.le_max_left ..).trans ((Data.Nat.Order.le_max_right ..).trans
    (Data.Nat.Order.le_max_left ..))).trans_eq request.index_eq.symm

/-- The cached common stage pays the original retained tree request stage. -/
theorem tree_le (request :
  BasisIntervalChartRequest interval regular
  depth target sourceTarget floor sourceFloor) :
    request.tree.index ≤ request.index :=
  ((Data.Nat.Order.le_max_right ..).trans ((Data.Nat.Order.le_max_right ..).trans
    (Data.Nat.Order.le_max_left ..))).trans_eq request.index_eq.symm

/-- The cached common stage pays the original retained firstSources request stage. -/
theorem firstSources_le (request :
  BasisIntervalChartRequest interval regular
  depth target sourceTarget floor sourceFloor) :
    request.firstSources.request.index ≤ request.index :=
  ((Data.Nat.Order.le_max_left ..).trans (Data.Nat.Order.le_max_right ..)).trans_eq
    request.index_eq.symm

/-- The cached common stage pays the original retained lastSources request stage. -/
theorem lastSources_le (request :
  BasisIntervalChartRequest interval regular
  depth target sourceTarget floor sourceFloor) :
    request.lastSources.request.index ≤ request.index :=
  ((Data.Nat.Order.le_max_left ..).trans ((Data.Nat.Order.le_max_right ..).trans
    (Data.Nat.Order.le_max_right ..))).trans_eq request.index_eq.symm

/-- The cached common stage pays the original retained treeSources request stage. -/
theorem treeSources_le (request :
  BasisIntervalChartRequest interval regular
  depth target sourceTarget floor sourceFloor) :
    BasisTreeSources.index request.tree request.treeSources ≤ request.index :=
  ((Data.Nat.Order.le_max_right ..).trans ((Data.Nat.Order.le_max_right ..).trans
    (Data.Nat.Order.le_max_right ..))).trans_eq request.index_eq.symm

end BasisIntervalChartRequest
end Purelib.Curves.Hyperelliptic.Charts.Reciprocal.Disk.Basis.IntervalChartRequest

end
