module
import Purelib.Data.List.Membership
import Purelib.Data.Fin
import Purelib.Data.Nat.Order
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.Data.Rat.Fraction
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Curves.Hyperelliptic.Basic
import Purelib.Curves.Hyperelliptic.Differentials.Basic
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Map
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Riemann.Readings.PrimitiveAreaBounds

import Purelib.Curves.Hyperelliptic.Branches.BranchIsolation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.EdgeOccurrences
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkCancellation
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkOccurrences
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings
import Purelib.Integration.Path.PairedIncrementArea
import Purelib.Polynomial.Geometry.Grid.Walks
import Purelib.RootIsolation.SquareRoot.Grid.LiftedVertices
import Purelib.RootIsolation.SquareRoot.Grid.RootEdgeBank
import Purelib.RootIsolation.SquareRoot.Grid.RootFrames
import Purelib.Topology.Surface.Sewing.PrimitiveSewing
import Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts
public import Purelib.Integration.Path.PairedAreaComparison
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.PairedSources

import Init.Prelude
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Order.Defs.PartialOrder
import Purelib.Curves.Hyperelliptic.Branches.BranchCellBank
import Purelib.Curves.Hyperelliptic.Branches.Cuts
import Purelib.Curves.Hyperelliptic.Branches.FramedBranchCellBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.OwnedPuncturedMesh
import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.Families
public import Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.SourceChartComparison
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Vector.Basic
import Purelib.Polynomial.Dense.Basic
import Purelib.Riemann.Meshes.FramedPuncturedGrid
import Purelib.Riemann.Meshes.GridLiftedMesh
import Purelib.Riemann.Meshes.LiftedPuncturedGrid
import Purelib.Riemann.Meshes.PuncturedGridFaces
import Purelib.Riemann.Normalization.InverseRootPolynomial
import Purelib.Topology.Polygon.Stokes
import Purelib.Tactic.Ring

open Purelib.Data.Gaussian.Norm

open Purelib.Data.Rat.Fraction.Order

public section

/-! Requested opposite-sheet comparison for the full two-differential source
area. Each component uses its own whole-edge request on the same paired walk. -/
namespace Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearAreaRequests

open Purelib
open Purelib.Approximation.Rational.Budget
open Purelib.Curves.Hyperelliptic
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.LoopMonodromy
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkCancellation
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkCancellation.PairedWalk
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Readings.EdgeMagnitude
open Purelib.Data.List
open Purelib.Data.Rat
open Purelib.Integration.Path
open Purelib.Integration.Path.PairedAreaComparison
open Purelib.Polynomial.Geometry.Grid
open Purelib.Riemann.Readings.PrimitiveAreaBounds
open Purelib.Topology.Surface.Sewing

open Purelib.Riemann.Meshes.PuncturedEdgeFaces (RegularEdgeCell)

open Purelib.Curves.Hyperelliptic.Basic (HyperellipticCurve)
open Purelib.Curves.Hyperelliptic.Differentials.Basic (Differential)
open Purelib.Data.Gaussian.Basic renaming Canonical -> Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Topology.Polygon.Stokes
open Purelib.LinearAlgebra.Gaussian.QuadraticForm (GaussianMatrix)
open Purelib.Riemann.Meshes (FramedPuncturedGrid)
open Purelib.Riemann.Meshes.GridLiftedMesh (LiftedMesh)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.DomainBanks (FaceDomainBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.PrimitiveData (FacePrimitiveBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.TrianglePrimitiveReadings (TriangleReadings)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Face.MagnitudeBank (FaceMagnitudeBank)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkOccurrences (PairedWalk)
open Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.WalkCancellation.PairedWalk (Requests)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open Purelib.Topology.Polygon.Stokes (edgeArea)
open Purelib.Topology.Surface.Sewing.SewnPrimitiveContacts (SourceEdge)
open Purelib.Curves.Hyperelliptic.Branches (BranchCellBank)
open _root_.Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Gaussian.Norm.Basic (normSq_neg)
open Purelib.Data.Rat.Fraction.Compatibility

variable {genus : Nat} {curve : HyperellipticCurve genus} {branches :
  Branches.BranchIsolation.Data curve}
  {higher : 1 < curve.polynomial.natDegree} {base : FramedPuncturedGrid curve branches higher}
  {frames : RootIsolation.SquareRoot.Grid.RootFrames base.bank.grid} {vertices :
    RootIsolation.SquareRoot.Grid.LiftedVertices.VertexBank base.bank.grid}
  {edges : RootIsolation.SquareRoot.Grid.RootEdgeBank frames} {mesh : LiftedMesh vertices edges
    base.faces}
  {domains : FaceDomainBank frames
    base.faces.regulars}

namespace BilinearAreaRequest

/-- The exact original source-chart owner determined by the retained lifted mesh. -/
@[reducible, expose] def SelectedOwner := SourceChartComparison.ownerFromMesh mesh

/-- The sum of actual source increments on two distinct original sheets equals the retained two-sheet sum.

The two bounded sheet indices must be different, so the retained zero and one
source increments occur exactly once, in either displayed order. -/
private theorem source_sum {start finish : Data.Gaussian.Basic.Canonical} {edge : Walks.Edge base.bank.grid start
  finish}
    (head : EdgeOccurrences mesh edge) (values : Fin mesh.triangles.length → PrimitiveValues 3)
    (left right : Fin 2) (different : left ≠ right) :
    (head.source left).increment values + (head.source right).increment values =
      head.zeroSource.increment values + head.oneSource.increment values := by
  revert right
  refine Data.Fin.cases_induction ?_ ?_ left
  · intro right
    refine Data.Fin.cases_induction ?_ ?_ right
    · intro different; exact (different rfl).elim
    · intro remaining
      refine Data.Fin.cases_induction ?_ ?_ remaining
      · intro _; rfl
      · intro impossible; exact Fin.elim0 impossible
  · intro remaining
    refine Data.Fin.cases_induction ?_ ?_ remaining
    · intro right
      refine Data.Fin.cases_induction ?_ ?_ right
      · intro _
        change head.oneSource.increment values + head.zeroSource.increment values =
          head.zeroSource.increment values + head.oneSource.increment values
        exact Gaussian.add_comm _ _
      · intro remaining
        refine Data.Fin.cases_induction ?_ ?_ remaining
        · intro different; exact (different rfl).elim
        · intro impossible; exact Fin.elim0 impossible
    · intro impossible; exact Fin.elim0 impossible

/-- Every actual retained paired source occurrence satisfies the original paid opposite-sheet increment bound.

The different sheets share the original request spine and sufficiently late
sample stage. Each head bound and recursive tail keep their own source parents. -/
theorem pair_errors {differential : Differential genus} {error : Rational} {stage : Nat}
    {bank : FacePrimitiveBank differential stage domains} (readings :
      TriangleReadings bank mesh) :
    ∀ {start finish : Data.Gaussian.Basic.Canonical} {walk : Walks.Walk base.bank.grid start finish}
      (paired : WalkOccurrences.PairedWalk mesh walk) (requests : Requests domains differential error paired)
      (left right : Fin 2), left ≠ right → requests.index ≤ stage →
      ∀ pair ∈ PairedSources.pairs (owner := SelectedOwner (mesh := mesh)) paired left right,
        Basic.normSq (pair.1.increment readings.values + pair.2.increment readings.values) ≤
          error
  | _, _, _, .nil _, .nil _, _, _, _, _, _, member => (List.not_mem_nil member).elim
  | _, _, _, .cons (edge := edge) head tail, .cons request remaining, left, right, different, later, pair, member => by
      rcases Membership.mem_cons.mp member with rfl | member
      · change Basic.normSq ((head.source left).increment readings.values +
          (head.source right).increment readings.values) ≤ error
        rw [source_sum head readings.values left right different]
        exact (head.accurate readings readings request
          ((Data.Nat.Order.le_max_left _ _).trans later) ((Data.Nat.Order.le_max_left _ _).trans later)).le
      · have injective := ((edges.edge edge).bijection
          (BranchCellBank.referenceAt base.bank.toBranchCellBank _ edge.vertices.1).toLoop (BranchCellBank.referenceAt
            base.bank.toBranchCellBank _ edge.vertices.2).toLoop).forward_injective
        exact pair_errors readings tail remaining _ _ (fun equal => different (injective equal))
          ((Data.Nat.Order.le_max_right _ _).trans later) pair member

end BilinearAreaRequest

set_option genInjectivity false in
/-- The complete original two-differential opposite-sheet area request.

Each differential keeps its own magnitude reference and whole-edge request bank on the same retained paired walk. -/
structure BilinearAreaRequest {leftDifferential rightDifferential : Differential genus}
    (leftFixed : FaceMagnitudeBank domains leftDifferential) (rightFixed : FaceMagnitudeBank domains rightDifferential)
    {start finish : Data.Gaussian.Basic.Canonical} {walk : Walks.Walk base.bank.grid start finish} (paired :
      WalkOccurrences.PairedWalk mesh walk)
    (error : Rational) where
  /-- The original requested full area-comparison tolerance is strictly positive. -/ positive : 0 < error
  /-- The cached original fourth-power walk-count and joint magnitude weight. -/ weight : Rational
  /-- The weight retains the exact original edge count and maximum of the two magnitude references. -/ weight_eq :
    weight = 64 * (walk.edgeCount : Rational)^4 * max leftFixed.bound rightFixed.bound
  /-- The cached positive tolerance shared by the original whole-edge request banks. -/ perEdge : Rational
  /-- The edge tolerance is exactly the original weighted allowance of the target and retained weight. -/ perEdge_eq :
    perEdge = Weighted.allowance error weight
  /-- The original whole-edge request bank for the first retained differential. -/ left : Requests domains
    leftDifferential perEdge paired
  /-- The original whole-edge request bank for the second retained differential. -/ right : Requests domains
    rightDifferential perEdge paired

constructive_injectivity BilinearAreaRequest

namespace BilinearAreaRequest

variable {leftDifferential rightDifferential : Differential genus}
  {leftFixed : FaceMagnitudeBank domains leftDifferential} {rightFixed : FaceMagnitudeBank domains rightDifferential}
  {start finish : Data.Gaussian.Basic.Canonical} {walk : Walks.Walk
    base.bank.grid start finish} {paired :
    PairedWalk mesh walk} {error :
    Rational}

/-- The original complete walk-count and joint-magnitude comparison weight is nonnegative.

The natural edge count has nonnegative fourth power. Its fixed positive factor
and the retained nonnegative magnitude maximum preserve that bound. -/
theorem weight_nonnegative (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential) (walk : Walks.Walk base.bank.grid start finish) :
    0 ≤ 64 * (walk.edgeCount : Rational)^4 * max leftFixed.bound rightFixed.bound :=
  Arithmetic.mul_nonneg_direct (Arithmetic.mul_nonneg_direct (by decide +kernel)
    (Arithmetic.pow_nonneg_direct (Fraction.Cast.Order.natCast_le_direct (Nat.zero_le _)) 4))
    (leftFixed.nonnegative.trans (Basic.le_max_left _ _))

/-- Cache the original joint weight and positive edge allowance, then prepare both distinct differential requests on the
same retained paired walk. -/
@[expose] def build (leftFixed : FaceMagnitudeBank domains leftDifferential) (rightFixed : FaceMagnitudeBank domains
  rightDifferential)
    (paired : WalkOccurrences.PairedWalk mesh walk) (error : Rational) (positive : 0 < error) :
    BilinearAreaRequest leftFixed rightFixed paired error :=
  let weight := 64 * (walk.edgeCount : Rational)^4 * max leftFixed.bound rightFixed.bound
  let perEdge := Weighted.allowance error weight
  have perEdgePositive := Weighted.allowance_positive positive (weight_nonnegative leftFixed rightFixed walk)
  ⟨positive, weight, rfl, perEdge, rfl,
    Requests.build domains leftDifferential perEdge perEdgePositive paired,
    Requests.build domains rightDifferential perEdge perEdgePositive paired⟩

/-- The common stage paying both original magnitude references and both retained whole-edge request banks. -/
@[expose] def index (request : BilinearAreaRequest leftFixed rightFixed paired error) : Nat :=
  max (max leftFixed.index rightFixed.index) (max request.left.index request.right.index)

/-- The actual paired source-occurrence selection on the original mesh owner and two retained sheets. -/
@[reducible, expose] def SelectedSources (paired : WalkOccurrences.PairedWalk mesh walk) (left right : Fin 2) :=
  PairedSources.Selection
    (owner := SelectedOwner (mesh := mesh)) paired left right

/-- The original primitive bank for one retained differential at the supplied numerical stage. -/
@[reducible, expose] def BankAt (differential : Differential genus) (stage : Nat) :=
  FacePrimitiveBank differential stage domains

/-- The original magnitude certificate on the exact retained triangle primitive values. -/
@[reducible, expose] def RetainedMagnitude (values : Fin mesh.triangles.length → PrimitiveValues 3) :=
  EdgeMagnitude
    (owner := SourceChartComparison.ownerFromMesh mesh) values

/-- The actual original triangle reading parent on its retained primitive bank. -/
@[reducible, expose] def ParentReadings {differential : Differential genus} {stage : Nat}
    (bank : FacePrimitiveBank differential stage domains) := TriangleReadings
      bank mesh

/-- The original source increment pair in the selected direct or conjugate bilinear view. -/
@[reducible, expose] def SourceValue (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (source : SourceEdge mesh.triangles.length) :=
  PairedAreaComparison.point view
    (source.increment leftValues) (source.increment rightValues)

/-- The actual selected source pairs with the second retained point negated for opposite-sheet comparison. -/
@[reducible, expose] def PointPairs (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (entries : List (SourceEdge mesh.triangles.length × SourceEdge
      mesh.triangles.length)) :=
  entries.map (fun pair =>
    (SourceValue view leftValues rightValues pair.1,
      PairedAreaComparison.negative (SourceValue view leftValues rightValues pair.2)))

/-- The retained complete observation and summary of an original ordered source polygon. -/
@[reducible, expose] def SourceObservation (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) :=
  Observation (sources.map (SourceValue view leftValues rightValues))

/-- Four times the maximum of the two original retained magnitude bounds. -/
@[reducible, expose] def NumericBound (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential) : Rational :=
  (4 : Rational) * max leftFixed.bound rightFixed.bound

/-- The actual cached paired-area comparison on the original source selection, view, allowance and magnitude bound. -/
@[reducible, expose] def PairComparison (view : View)
    (request : BilinearAreaRequest leftFixed rightFixed paired error)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    {leftSheet rightSheet : Fin 2} (selection : SelectedSources paired leftSheet rightSheet) :=
  Cached
    (PointPairs view leftValues rightValues selection.entries) request.perEdge (NumericBound leftFixed rightFixed)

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
  /-- The retained magnitude parent is exactly the supplied original reference. -/
  fixedParent_eq : fixedParent = fixed
  /-- The retained primitive parent is exactly the supplied original bank. -/
  bankParent_eq : bankParent = bank
  /-- The actual magnitude certificate preserves the original fixed bound. -/
  magnitude_bound : magnitude.bound = fixed.bound
  /-- The actual magnitude certificate preserves the original reference stage. -/
  magnitude_index : magnitude.index = fixed.index
  /-- The retained reading parent is exactly the supplied original bank reading. -/
  parent_eq : parent = readings

set_option genInjectivity false in
/-- Retained magnitude reference, primitive bank, magnitude certificate and triangle readings for one differential. -/
structure DifferentialSide {differential : Differential genus}
    (fixed : FaceMagnitudeBank domains differential)
    {stage : Nat} {bank : FacePrimitiveBank differential stage domains}
    (readings : ParentReadings (mesh := mesh) bank) where
  /-- The actual original differential magnitude reference. -/
  fixedParent : FaceMagnitudeBank domains differential
  /-- The actual original differential primitive bank at the retained stage. -/
  bankParent : BankAt differential stage
  /-- The retained original magnitude certificate on the actual reading values. -/
  magnitude : RetainedMagnitude (mesh := mesh) readings.values
  /-- The actual original triangle reading parent. -/
  parent : ParentReadings (mesh := mesh) bank
  /-- Provenance and magnitude readback equations for this differential side. -/
  laws : DifferentialSideLaws fixed readings fixedParent bankParent magnitude parent

set_option genInjectivity false in
/-- Retained comparison view, bilinear request and numerical sample stage. -/
structure RealizationContext (leftFixed : FaceMagnitudeBank domains leftDifferential)
    (rightFixed : FaceMagnitudeBank domains rightDifferential)
    (paired : WalkOccurrences.PairedWalk mesh walk) (error : Rational) where
  /-- The retained original direct or conjugate comparison view. -/
  viewParent : View
  /-- The actual original bilinear request consumed by this realization. -/
  requestParent : BilinearAreaRequest leftFixed rightFixed paired error
  /-- The retained actual numerical sample stage. -/
  sampleStage : Nat

set_option genInjectivity false in
/-- Context identity and stage-validity laws for a bilinear area realization. -/
structure RealizationContextLaws (view : View)
    (request : BilinearAreaRequest leftFixed rightFixed paired error) (stage : Nat)
    (context : RealizationContext leftFixed rightFixed paired error) : Prop where
  /-- The retained view is exactly the supplied original view. -/
  viewParent_eq : context.viewParent = view
  /-- The retained request is exactly the supplied original request. -/
  requestParent_eq : context.requestParent = request
  /-- The retained sample stage equals the original supplied stage. -/
  sampleStage_eq : context.sampleStage = stage
  /-- The original request is paid at that exact retained sample stage. -/
  validity : request.index ≤ context.sampleStage

set_option genInjectivity false in
/-- Retained source polygon observation on one sheet together with its numeric summary area equality. -/
structure SheetObservation (view : View)
    (leftValues rightValues : Fin mesh.triangles.length → PrimitiveValues 3)
    (sources : List (SourceEdge mesh.triangles.length)) (expectedArea : Gaussian) where
  /-- The complete original source observation on the retained sheet. -/
  observation : SourceObservation view leftValues rightValues sources
  /-- The original source summary area is exactly the corresponding retained numeric comparison area. -/
  area_eq : observation.summary.areaValue = expectedArea

set_option genInjectivity false in
/-- The actual original opposite-sheet area comparison with both differential parents retained.

The exact view, request, stage, primitive banks, magnitude references, source observations and numeric summaries remain
linked by readback equalities. -/
structure Realization (view : View)
    (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : ParentReadings leftBank) (rightReadings : ParentReadings rightBank)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet) where
  /-- The actual retained original paired source-occurrence selection. -/
  selection : SelectedSources paired leftSheet rightSheet
  /-- The retained comparison view, bilinear request and numerical sample stage. -/
  context : RealizationContext leftFixed rightFixed paired error
  /-- Context identity and stage-validity laws. -/
  contextLaws : RealizationContextLaws view request stage context
  /-- Retained magnitude reference, primitive bank, magnitude certificate and readings for the left differential. -/
  leftSide : DifferentialSide leftFixed leftReadings
  /-- Retained magnitude reference, primitive bank, magnitude certificate and readings for the right differential. -/
  rightSide : DifferentialSide rightFixed rightReadings
  /-- The cached actual paired-area comparison on the retained original source selection. -/
  numeric : PairComparison view request leftReadings.values rightReadings.values selection
  /-- The complete original source observation on the retained left sheet and its numeric area identity. -/
  firstSheet : SheetObservation view leftReadings.values rightReadings.values (paired.sources leftSheet)
    numeric.firstSummary.areaValue
  /-- The complete original source observation on the retained right sheet and its numeric area identity. -/
  secondSheet : SheetObservation view leftReadings.values rightReadings.values (paired.sources rightSheet)
    numeric.secondSummary.areaValue

constructive_injectivity Realization

namespace Realization

variable {view : View}
  {request : BilinearAreaRequest leftFixed rightFixed paired error}
  {stage : Nat} {leftBank : FacePrimitiveBank
    leftDifferential stage domains}
  {rightBank : FacePrimitiveBank rightDifferential
    stage domains}
  {leftReadings : ParentReadings leftBank} {rightReadings : ParentReadings rightBank}
  {later : request.index ≤ stage} {leftSheet rightSheet : Fin 2} {different : leftSheet ≠ rightSheet}

/-- The retained original direct or conjugate comparison view. -/
abbrev viewParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : View :=
  result.context.viewParent

/-- The retained view is exactly the supplied original view. -/
theorem viewParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.viewParent = view :=
  result.contextLaws.viewParent_eq

/-- The actual original bilinear request consumed by this realization. -/
abbrev requestParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : BilinearAreaRequest leftFixed rightFixed paired error :=
  result.context.requestParent

/-- The retained request is exactly the supplied original request. -/
theorem requestParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.requestParent = request :=
  result.contextLaws.requestParent_eq

/-- The retained actual numerical sample stage. -/
abbrev sampleStage (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : Nat :=
  result.context.sampleStage

/-- The retained sample stage equals the original supplied stage. -/
theorem sampleStage_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.sampleStage = stage :=
  result.contextLaws.sampleStage_eq

/-- The original request is paid at that exact retained sample stage. -/
theorem validity (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : request.index ≤ result.sampleStage :=
  result.contextLaws.validity

/-- The actual original left differential magnitude reference. -/
abbrev leftFixedParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : FaceMagnitudeBank domains leftDifferential :=
  result.leftSide.fixedParent

/-- The retained left magnitude parent is exactly the supplied original reference. -/
theorem leftFixedParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.leftFixedParent = leftFixed :=
  result.leftSide.laws.fixedParent_eq

/-- The actual original right differential magnitude reference. -/
abbrev rightFixedParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : FaceMagnitudeBank domains rightDifferential :=
  result.rightSide.fixedParent

/-- The retained right magnitude parent is exactly the supplied original reference. -/
theorem rightFixedParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.rightFixedParent = rightFixed :=
  result.rightSide.laws.fixedParent_eq

/-- The actual original left differential primitive bank at the retained stage. -/
abbrev leftBankParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : BankAt (domains := domains) leftDifferential stage :=
  result.leftSide.bankParent

/-- The retained left primitive parent is exactly the supplied original bank. -/
theorem leftBankParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.leftBankParent = leftBank :=
  result.leftSide.laws.bankParent_eq

/-- The actual original right differential primitive bank at the retained stage. -/
abbrev rightBankParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : BankAt (domains := domains) rightDifferential stage :=
  result.rightSide.bankParent

/-- The retained right primitive parent is exactly the supplied original bank. -/
theorem rightBankParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.rightBankParent = rightBank :=
  result.rightSide.laws.bankParent_eq

/-- The retained original magnitude certificate on the actual left reading values. -/
abbrev leftMagnitude (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : RetainedMagnitude (mesh := mesh) leftReadings.values :=
  result.leftSide.magnitude

/-- The actual left magnitude certificate preserves the original fixed bound. -/
theorem leftMagnitude_bound (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.leftMagnitude.bound = leftFixed.bound :=
  result.leftSide.laws.magnitude_bound

/-- The actual left magnitude certificate preserves the original reference stage. -/
theorem leftMagnitude_index (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.leftMagnitude.index = leftFixed.index :=
  result.leftSide.laws.magnitude_index

/-- The retained original magnitude certificate on the actual right reading values. -/
abbrev rightMagnitude (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : RetainedMagnitude (mesh := mesh) rightReadings.values :=
  result.rightSide.magnitude

/-- The actual right magnitude certificate preserves the original fixed bound. -/
theorem rightMagnitude_bound (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.rightMagnitude.bound = rightFixed.bound :=
  result.rightSide.laws.magnitude_bound

/-- The actual right magnitude certificate preserves the original reference stage. -/
theorem rightMagnitude_index (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.rightMagnitude.index = rightFixed.index :=
  result.rightSide.laws.magnitude_index

/-- The actual original left triangle reading parent. -/
abbrev leftParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : ParentReadings (mesh := mesh) leftBank :=
  result.leftSide.parent

/-- The retained left reading parent is exactly the supplied original bank reading. -/
theorem leftParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.leftParent = leftReadings :=
  result.leftSide.laws.parent_eq

/-- The actual original right triangle reading parent. -/
abbrev rightParent (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : ParentReadings (mesh := mesh) rightBank :=
  result.rightSide.parent

/-- The retained right reading parent is exactly the supplied original bank reading. -/
theorem rightParent_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.rightParent = rightReadings :=
  result.rightSide.laws.parent_eq

/-- The complete original source observation on the retained left sheet. -/
abbrev leftSources (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : SourceObservation view leftReadings.values rightReadings.values (paired.sources leftSheet) :=
  result.firstSheet.observation

/-- The original left source summary area is exactly the corresponding retained numeric comparison area. -/
theorem leftArea_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.leftSources.summary.areaValue = result.numeric.firstSummary.areaValue :=
  result.firstSheet.area_eq

/-- The complete original source observation on the retained right sheet. -/
abbrev rightSources (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : SourceObservation view leftReadings.values rightReadings.values (paired.sources rightSheet) :=
  result.secondSheet.observation

/-- The original right source summary area is exactly the corresponding retained numeric comparison area. -/
theorem rightArea_eq (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
    different) : result.rightSources.summary.areaValue = result.numeric.secondSummary.areaValue :=
  result.secondSheet.area_eq

/-- The actual cached original opposite-sheet area discrepancy. -/
@[expose] def residual (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
  different) : Gaussian :=
  result.numeric.residual

/-- The cached complete original quantitative area-comparison bound. -/
@[expose] def areaBound (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
  different) : Rational :=
  result.numeric.areaBound

/-- The retained residual is the difference of the two actual original source polygons in their selected view. -/
theorem residual_readback (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
  different) :
    result.residual =
      PairedIncrementArea.area ((paired.sources leftSheet).map (SourceValue view leftReadings.values
        rightReadings.values)) -
      PairedIncrementArea.area ((paired.sources rightSheet).map (SourceValue view leftReadings.values
        rightReadings.values)) := by
  rw [residual, result.numeric.residual_eq, ← result.leftArea_eq, ← result.rightArea_eq,
    result.leftSources.area_readback, result.rightSources.area_readback]

/-- The actual cached area bound is exactly the original complete weight times its retained per-edge allowance. -/
theorem budget_identity (result : Realization view request leftReadings rightReadings later leftSheet rightSheet
  different) :
    result.areaBound = request.weight * request.perEdge := by
  rw [areaBound, result.numeric.bound_readback]
  rw (config := {transparency := .default}) [Map.length_map]
  have count : result.selection.entries.length = walk.edgeCount :=
    result.selection.entries_count.trans result.selection.count_eq
  exact (congrArg (fun count : Nat =>
    BoundSpecification count request.perEdge
      (NumericBound leftFixed rightFixed)) count).trans (by
    change 16 * (walk.edgeCount : Rational)^4 * request.perEdge *
      (4 * max leftFixed.bound rightFixed.bound) = request.weight * request.perEdge
    rw [request.weight_eq]
    ring1)

/-- The original requested tolerance pays the complete retained numeric area bound. -/
theorem budget (result : Realization view request leftReadings rightReadings later leftSheet rightSheet different) :
    result.areaBound ≤ error := by
  rw [result.budget_identity, request.perEdge_eq]
  exact Weighted.mul_allowance_le request.positive.le
    (request.weight_eq ▸ weight_nonnegative leftFixed rightFixed walk)

/-- The original requested tolerance bounds the squared norm of the actual cached area residual. -/
theorem pay (result : Realization view request leftReadings rightReadings later leftSheet rightSheet different) :
    Basic.normSq result.residual ≤ error := result.numeric.pay result.budget

end Realization

/-- Reading the first values from the original mapped source pairs preserves their actual first-source order. -/
private theorem mapped_first
    (value : SourceEdge mesh.triangles.length → PrimitivePoint)
    (pairs : List (SourceEdge mesh.triangles.length × SourceEdge
      mesh.triangles.length)) :
    (pairs.map (fun pair => (value pair.1, PairedAreaComparison.negative (value pair.2)))).map Prod.fst =
      (pairs.map Prod.fst).map value := by
  induction pairs with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons (value head.1)) ih

/-- Reading the second values from the original mapped source pairs preserves their actual negated second-source order.
-/
private theorem mapped_second
    (value : SourceEdge mesh.triangles.length → PrimitivePoint)
    (pairs : List (SourceEdge mesh.triangles.length × SourceEdge
      mesh.triangles.length)) :
    (pairs.map (fun pair => (value pair.1, PairedAreaComparison.negative (value pair.2)))).map Prod.snd =
      (pairs.map Prod.snd).map (fun source => PairedAreaComparison.negative (value source)) := by
  induction pairs with
  | nil => rfl
  | cons head tail ih => exact congrArg (List.cons (PairedAreaComparison.negative (value head.2))) ih

/-- Acquire the original direct bilinear comparison using the supplied retained source selection.

Both original magnitude references and primitive banks are preserved, and both complete source summaries reuse the
actual numeric comparison caches. -/
@[expose] def realizePairedWithSources (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet)
    (selection : SelectedSources paired leftSheet rightSheet) :
    Realization .paired request leftReadings rightReadings later leftSheet rightSheet different := by
  let value := SourceValue .paired leftReadings.values rightReadings.values
  have fixedLater := (Data.Nat.Order.le_max_left _ _).trans later
  let retainedLeftMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh mesh) leftFixed ((Data.Nat.Order.le_max_left _ _).trans fixedLater)
      leftReadings
  let retainedRightMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh mesh) rightFixed ((Data.Nat.Order.le_max_right _ _).trans fixedLater)
      rightReadings
  have requestsLater := (Data.Nat.Order.le_max_right _ _).trans later
  have weightNonnegative : 0 ≤ request.weight := request.weight_eq ▸ weight_nonnegative leftFixed rightFixed walk
  have perEdgePositive : 0 < request.perEdge := by
    rw [request.perEdge_eq]
    exact Weighted.allowance_positive request.positive weightNonnegative
  let bound := 4 * max leftFixed.bound rightFixed.bound
  have boundNonnegative : 0 ≤ bound := Arithmetic.mul_nonneg_direct (by decide)
    (leftFixed.nonnegative.trans (Basic.le_max_left _ _))
  have bounded (source : SourceEdge mesh.triangles.length) : PrimitivePoint.Bounded (value source)
    bound :=
    ⟨by
      have h := (retainedLeftMagnitude.source_bounded source).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Basic.le_max_left leftFixed.bound rightFixed.bound) (by decide))
      change Basic.LessEqual _ _ at h
      change Basic.LessEqual _ _
      simp only [Basic.normSq_eq_canonical] at h
      convert h using 1; rfl,
     by
      have h := (retainedRightMagnitude.source_bounded source).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Basic.le_max_right leftFixed.bound rightFixed.bound) (by decide))
      change Basic.LessEqual _ _ at h
      change Basic.LessEqual _ _
      simp only [Basic.normSq_eq_canonical] at h
      convert h using 1; rfl⟩
  let pairs := selection.entries
  let points := pairs.map (fun pair => (value pair.1, PairedAreaComparison.negative (value pair.2)))
  have errors : ∀ point ∈ points, PrimitivePoint.Bounded (point.1.sub point.2) request.perEdge := by
    intro point member
    obtain ⟨pair, present, rfl⟩ := Map.mem_map.mp member
    change pair ∈ selection.entries at present
    rw [selection.entries_eq] at present
    have first := pair_errors leftReadings paired request.left leftSheet rightSheet different
      ((Data.Nat.Order.le_max_left _ _).trans requestsLater) pair present
    have second := pair_errors rightReadings paired request.right leftSheet rightSheet different
      ((Data.Nat.Order.le_max_right _ _).trans requestsLater) pair present
    constructor
    · change Gaussian.normSq (pair.1.increment leftReadings.values - -pair.2.increment
        leftReadings.values) ≤ _
      have scalar : pair.1.increment leftReadings.values - -pair.2.increment leftReadings.values = pair.1.increment
        leftReadings.values + pair.2.increment leftReadings.values := by ring1
      rewrite [scalar]
      change Basic.LessEqual _ _
      change Basic.LessEqual _ _ at first
      simpa only [Basic.normSq_eq_canonical] using first
    · change Gaussian.normSq (pair.1.increment rightReadings.values - -pair.2.increment
        rightReadings.values) ≤ _
      have scalar : pair.1.increment rightReadings.values - -pair.2.increment rightReadings.values = pair.1.increment
        rightReadings.values + pair.2.increment rightReadings.values := by ring1
      rewrite [scalar]
      change Basic.LessEqual _ _
      change Basic.LessEqual _ _ at second
      simpa only [Basic.normSq_eq_canonical] using second
  have firstBound : ∀ point ∈ points, PrimitivePoint.Bounded point.1 bound := by
    intro point member
    obtain ⟨pair, _, rfl⟩ := Map.mem_map.mp member
    exact bounded pair.1
  have secondBound : ∀ point ∈ points, PrimitivePoint.Bounded point.2 bound := by
    intro point member
    obtain ⟨pair, _, rfl⟩ := Map.mem_map.mp member
    exact ⟨by simpa only [PairedAreaComparison.negative,
        Gaussian.normSq_neg] using (bounded pair.2).1,
      by simpa only [PairedAreaComparison.negative,
        Gaussian.normSq_neg] using (bounded pair.2).2⟩
  let numeric := Cached.realize points request.perEdge bound perEdgePositive.le boundNonnegative
    errors firstBound secondBound
  have firstEq : points.map Prod.fst = (paired.sources leftSheet).map value := by
    exact ((by exact mapped_first value pairs) :
      points.map Prod.fst = (pairs.map Prod.fst).map value).trans
      (congrArg (List.map value) (selection.first_entries.symm.trans selection.first_eq))
  have secondEq : points.map Prod.snd = (paired.sources rightSheet).map (fun source => PairedAreaComparison.negative
    (value source)) := by
    exact ((by exact mapped_second value pairs) :
      points.map Prod.snd = (pairs.map Prod.snd).map
        (fun source => PairedAreaComparison.negative (value source))).trans
      (congrArg (List.map (fun source => PairedAreaComparison.negative (value source)))
        (selection.second_entries.symm.trans selection.second_eq))
  let leftSources : SourceObservation .paired leftReadings.values rightReadings.values (paired.sources leftSheet) :=
    { entries := numeric.first
      entries_eq := numeric.first_eq.trans
        ((congrArg (List.map Prod.fst) numeric.pairs_eq).trans firstEq)
      summary := numeric.firstSummary }
  have rightCanonical : numeric.second.map PairedAreaComparison.negative = (paired.sources rightSheet).map value := by
    have retainedSecond := numeric.second_eq.trans
      ((congrArg (List.map Prod.snd) numeric.pairs_eq).trans secondEq)
    exact (congrArg (List.map PairedAreaComparison.negative) retainedSecond).trans
      (PairedAreaComparison.negative_map value (paired.sources rightSheet))
  let rightSources : SourceObservation .paired leftReadings.values rightReadings.values (paired.sources rightSheet) :=
    { entries := numeric.second.map PairedAreaComparison.negative
      entries_eq := rightCanonical
      summary := PairedAreaComparison.negateSummary numeric.secondSummary }
  exact { selection := selection
          context := { viewParent := .paired, requestParent := request, sampleStage := stage }
          contextLaws := { viewParent_eq := rfl, requestParent_eq := rfl, sampleStage_eq := rfl, validity := later }
          leftSide := { fixedParent := leftFixed, bankParent := leftBank,
                        magnitude := retainedLeftMagnitude, parent := leftReadings,
                        laws := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
          rightSide := { fixedParent := rightFixed, bankParent := rightBank,
                         magnitude := retainedRightMagnitude, parent := rightReadings,
                         laws := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
          numeric := numeric
          firstSheet := { observation := leftSources, area_eq := rfl }
          secondSheet := { observation := rightSources, area_eq := rfl } }

/-- Acquire the original conjugate bilinear comparison using the supplied retained source selection.

The original first component is conjugated, both differential parents remain distinct, and both source summaries reuse
the actual numeric caches. -/
@[expose] def realizeConjugateWithSources (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet)
    (selection : SelectedSources paired leftSheet rightSheet) :
    Realization .conjugate request leftReadings rightReadings later leftSheet rightSheet different := by
  let value := SourceValue .conjugate leftReadings.values rightReadings.values
  have fixedLater := (Data.Nat.Order.le_max_left _ _).trans later
  let retainedLeftMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh mesh) leftFixed ((Data.Nat.Order.le_max_left _ _).trans fixedLater)
      leftReadings
  let retainedRightMagnitude := EdgeMagnitude.ofBank
    (owner := SourceChartComparison.ownerFromMesh mesh) rightFixed ((Data.Nat.Order.le_max_right _ _).trans fixedLater)
      rightReadings
  have requestsLater := (Data.Nat.Order.le_max_right _ _).trans later
  have weightNonnegative : 0 ≤ request.weight := request.weight_eq ▸ weight_nonnegative leftFixed rightFixed walk
  have perEdgePositive : 0 < request.perEdge := by
    rw [request.perEdge_eq]
    exact Weighted.allowance_positive request.positive weightNonnegative
  let bound := 4 * max leftFixed.bound rightFixed.bound
  have boundNonnegative : 0 ≤ bound := Arithmetic.mul_nonneg_direct (by decide)
    (leftFixed.nonnegative.trans (Basic.le_max_left _ _))
  have bounded (source : SourceEdge mesh.triangles.length) : PrimitivePoint.Bounded (value source)
    bound :=
    ⟨by
      have h := (Basic.normSq_conj _).trans_le
        ((retainedLeftMagnitude.source_bounded source).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct
            (Basic.le_max_left leftFixed.bound rightFixed.bound) (by decide)))
      change Basic.LessEqual _ _ at h
      change Basic.LessEqual _ _
      simp only [Basic.normSq_eq_canonical] at h
      convert h using 1; rfl,
     by
      have h := (retainedRightMagnitude.source_bounded source).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct
          (Basic.le_max_right leftFixed.bound rightFixed.bound) (by decide))
      change Basic.LessEqual _ _ at h
      change Basic.LessEqual _ _
      simp only [Basic.normSq_eq_canonical] at h
      convert h using 1; rfl⟩
  let pairs := selection.entries
  let points := pairs.map (fun pair => (value pair.1, PairedAreaComparison.negative (value pair.2)))
  have errors : ∀ point ∈ points, PrimitivePoint.Bounded (point.1.sub point.2) request.perEdge := by
    intro point member
    obtain ⟨pair, present, rfl⟩ := Map.mem_map.mp member
    change pair ∈ selection.entries at present
    rw [selection.entries_eq] at present
    have first := pair_errors leftReadings paired request.left leftSheet rightSheet different
      ((Data.Nat.Order.le_max_left _ _).trans requestsLater) pair present
    have second := pair_errors rightReadings paired request.right leftSheet rightSheet different
      ((Data.Nat.Order.le_max_right _ _).trans requestsLater) pair present
    constructor
    · change Gaussian.normSq (Data.Gaussian.Basic.conj (pair.1.increment
        leftReadings.values) -
        -Data.Gaussian.Basic.conj (pair.2.increment leftReadings.values)) ≤ _
      have scalar : Data.Gaussian.Basic.conj (pair.1.increment leftReadings.values) -
          -Data.Gaussian.Basic.conj (pair.2.increment leftReadings.values) =
          Data.Gaussian.Basic.conj (pair.1.increment leftReadings.values) +
            Data.Gaussian.Basic.conj (pair.2.increment leftReadings.values) := by ring1
      rewrite [scalar, ← Data.Gaussian.Basic.conj_add]
      have h := (Basic.normSq_conj _).trans_le first
      change Basic.LessEqual _ _ at h
      change Basic.LessEqual _ _
      simpa only [Basic.normSq_eq_canonical] using h
    · change Gaussian.normSq (pair.1.increment rightReadings.values - -pair.2.increment
        rightReadings.values) ≤ _
      have scalar : pair.1.increment rightReadings.values - -pair.2.increment rightReadings.values = pair.1.increment
        rightReadings.values + pair.2.increment rightReadings.values := by ring1
      rewrite [scalar]
      change Basic.LessEqual _ _
      change Basic.LessEqual _ _ at second
      simpa only [Basic.normSq_eq_canonical] using second
  have firstBound : ∀ point ∈ points, PrimitivePoint.Bounded point.1 bound := by
    intro point member
    obtain ⟨pair, _, rfl⟩ := Map.mem_map.mp member
    exact bounded pair.1
  have secondBound : ∀ point ∈ points, PrimitivePoint.Bounded point.2 bound := by
    intro point member
    obtain ⟨pair, _, rfl⟩ := Map.mem_map.mp member
    exact ⟨by simpa only [PairedAreaComparison.negative,
        Gaussian.normSq_neg] using (bounded pair.2).1,
      by simpa only [PairedAreaComparison.negative,
        Gaussian.normSq_neg] using (bounded pair.2).2⟩
  let numeric := Cached.realize points request.perEdge bound perEdgePositive.le boundNonnegative
    errors firstBound secondBound
  have firstEq : points.map Prod.fst = (paired.sources leftSheet).map value := by
    exact ((by exact mapped_first value pairs) :
      points.map Prod.fst = (pairs.map Prod.fst).map value).trans
      (congrArg (List.map value) (selection.first_entries.symm.trans selection.first_eq))
  have secondEq : points.map Prod.snd = (paired.sources rightSheet).map (fun source => PairedAreaComparison.negative
    (value source)) := by
    exact ((by exact mapped_second value pairs) :
      points.map Prod.snd = (pairs.map Prod.snd).map
        (fun source => PairedAreaComparison.negative (value source))).trans
      (congrArg (List.map (fun source => PairedAreaComparison.negative (value source)))
        (selection.second_entries.symm.trans selection.second_eq))
  let leftSources : SourceObservation .conjugate leftReadings.values rightReadings.values (paired.sources leftSheet) :=
    { entries := numeric.first
      entries_eq := numeric.first_eq.trans
        ((congrArg (List.map Prod.fst) numeric.pairs_eq).trans firstEq)
      summary := numeric.firstSummary }
  have rightCanonical : numeric.second.map PairedAreaComparison.negative = (paired.sources rightSheet).map value := by
    have retainedSecond := numeric.second_eq.trans
      ((congrArg (List.map Prod.snd) numeric.pairs_eq).trans secondEq)
    exact (congrArg (List.map PairedAreaComparison.negative) retainedSecond).trans
      (PairedAreaComparison.negative_map value (paired.sources rightSheet))
  let rightSources : SourceObservation .conjugate leftReadings.values rightReadings.values (paired.sources rightSheet)
    :=
    { entries := numeric.second.map PairedAreaComparison.negative
      entries_eq := rightCanonical
      summary := PairedAreaComparison.negateSummary numeric.secondSummary }
  exact { selection := selection
          context := { viewParent := .conjugate, requestParent := request, sampleStage := stage }
          contextLaws := { viewParent_eq := rfl, requestParent_eq := rfl, sampleStage_eq := rfl, validity := later }
          leftSide := { fixedParent := leftFixed, bankParent := leftBank,
                        magnitude := retainedLeftMagnitude, parent := leftReadings,
                        laws := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
          rightSide := { fixedParent := rightFixed, bankParent := rightBank,
                         magnitude := retainedRightMagnitude, parent := rightReadings,
                         laws := ⟨rfl, rfl, rfl, rfl, rfl⟩ }
          numeric := numeric
          firstSheet := { observation := leftSources, area_eq := rfl }
          secondSheet := { observation := rightSources, area_eq := rfl } }

/-- Select the actual original paired source occurrences once and acquire their direct bilinear comparison at the paid
common stage. -/
@[expose] def realize (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet) :
    Realization .paired request leftReadings rightReadings later leftSheet rightSheet different :=
  realizePairedWithSources request leftReadings rightReadings later leftSheet rightSheet different
    (PairedSources.realize (owner := SelectedOwner (mesh := mesh)) paired leftSheet rightSheet)

/-- Select the actual original paired source occurrences once and acquire their conjugate bilinear comparison at the
paid common stage. -/
@[expose] def realizeConjugate (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet) :
    Realization .conjugate request leftReadings rightReadings later leftSheet rightSheet different :=
  realizeConjugateWithSources request leftReadings rightReadings later leftSheet rightSheet different
    (PairedSources.realize (owner := SelectedOwner (mesh := mesh)) paired leftSheet rightSheet)

/-- The two actual source polygons agree to the requested tolerance. This is an area comparison, not a claim that either
polygon has small area. -/
theorem accurate (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet) :
    let value := fun source : SourceEdge mesh.triangles.length =>
      (⟨source.increment leftReadings.values, source.increment rightReadings.values⟩ : PrimitivePoint)
    Basic.normSq (PairedIncrementArea.area ((paired.sources leftSheet).map value) -
      PairedIncrementArea.area ((paired.sources rightSheet).map value)) ≤ error := by
  intro value
  let result := realize request leftReadings rightReadings later leftSheet rightSheet different
  have paid := result.pay
  rw [result.residual_readback] at paid
  exact paid

/-- Opposite-sheet conjugate polygons use the same retained whole-edge requests. Both components change sign, preserving
their paired area. -/
theorem conjugate_accurate (request : BilinearAreaRequest leftFixed rightFixed paired error)
    {stage : Nat} {leftBank : FacePrimitiveBank leftDifferential stage domains}
    {rightBank : FacePrimitiveBank rightDifferential stage domains}
    (leftReadings : TriangleReadings leftBank mesh) (rightReadings :
      TriangleReadings rightBank mesh)
    (later : request.index ≤ stage) (leftSheet rightSheet : Fin 2) (different : leftSheet ≠ rightSheet) :
    let value := fun source : SourceEdge mesh.triangles.length =>
      (⟨Data.Gaussian.Basic.conj (source.increment leftReadings.values), source.increment rightReadings.values⟩
        : PrimitivePoint)
    Basic.normSq (PairedIncrementArea.area ((paired.sources leftSheet).map value) -
      PairedIncrementArea.area ((paired.sources rightSheet).map value)) ≤ error := by
  intro value
  let result := realizeConjugate request leftReadings rightReadings later leftSheet rightSheet different
  have paid := result.pay
  rw [result.residual_readback] at paid
  exact paid

end BilinearAreaRequest
end Purelib.Curves.Hyperelliptic.Meshes.PuncturedGrid.Paired.BilinearAreaRequests

end
