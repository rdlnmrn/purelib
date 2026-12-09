module

public import Purelib.Curves.Superelliptic.Branches.Holes.ParameterChord
public import Purelib.Curves.Superelliptic.Branches.Holes.ParameterSeams
import Purelib.Curves.Superelliptic.Branches.Holes.ParameterPoint
import Purelib.Curves.Superelliptic.Branches.Holes.Sampling
import Purelib.Curves.Superelliptic.Branches.Holes.Overlap
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Topology.Chain.PathBoundary
import Purelib.Data.Vector.Dependent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Power.Gaussian
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Tactic.Ring

/-!
# Rational parameter paths of the original closed hole packets

The original nominal parents, retained caches and ordered occurrences stay
unchanged. Construction, quantitative laws and exact readbacks remain in
the same mathematical namespaces.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence (Comparison NamedEquivalent)
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Riemann.Branches.ClearSheetContinuation
open Framed (ChartDomains)

variable {capSquare : Purelib.Geometry.Rational.Box}

variable {sheets : Nat}
  {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}
  {domains : ChartDomains original} {faces : PuncturedFaces domains.val.bank}
  {frames : Power.Grid.FrameBank domains.val.bank.grid ⟨sheets, neighborhoods.sheetsPositive⟩}
  {edges : Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : PuncturedFaces.CellMeshes.Refinement cells}
  {exteriors : PuncturedFaces.CellMeshes.Refinement.Exteriors refined}
  {neighbors : faces.HoleNeighborBank} {hole : Fin faces.holes.length}
  {sewing : exteriors.Sewing} {vertices : PuncturedFaces.CellMeshes.Refinement.VertexBank refined}
  {identified : sewing.Vertices vertices} {boundary : exteriors.HoleBoundary neighbors hole}
  {continuations : boundary.Continuations identified} {lifted : continuations.Lift} {base : Fin sheets}

namespace PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

variable {cycle : lifted.Cycle base} {start : Nat} {requested : Fraction.Rational}

set_option genInjectivity false in
/-- A complete dyadic parameter chord family with the original shared sampling and exact cached endpoint paths.

Each chord retains both original endpoint caches. Adjacent chords share
those complete objects, while the interval readback covers exactly the
computed dyadic subdivision from zero to one. The independently retained
seam accuracy may refine the positional request before node production.
-/
structure ParameterPath (overlaps : BranchOverlaps cycle start capSquare) (requested : Fraction.Rational) :
    Type 2 where
  /-- The retained shared sampling table and its already computed depth and stage. -/
  sampling : ParameterSampling overlaps requested
  /-- The retained complete packet point at parameter zero. -/
  firstData : {point : ParameterPoint overlaps sampling.stage // point.endpoint.parameter = 0}
  /-- The retained complete packet point at parameter one. -/
  lastData : {point : ParameterPoint overlaps sampling.stage // point.endpoint.parameter = 1}
  /-- The retained chord list with its endpoint-path and dyadic-subdivision certificates. -/
  chordsData : {chords : List (ParameterChord overlaps sampling.stage) //
    PathEndpoints Prod.fst Prod.snd chords firstData.val lastData.val ∧
      chords.map ParameterChord.interval =
        Subdivision.dyadicEdges sampling.depth firstData.val.endpoint lastData.val.endpoint}
  /-- The retained positive cyclic seam accuracy bounded by the sampling accuracy. -/
  seamAccuracyData : {value : Fraction.Rational // 0 < value ∧ value ≤ sampling.accuracy}
  /-- The retained cyclic endpoint-comparison bank paid by the common sample stage. -/
  seamsData : {seams : ParameterSeams overlaps
    (firstData.val.readingsAt firstData.property (by constructor <;> decide))
    (lastData.val.readingsAt lastData.property (by constructor <;> decide)) seamAccuracyData.val //
      seams.stage ≤ sampling.stage}

namespace ParameterPath

variable {overlaps : BranchOverlaps cycle start capSquare}

/-- Read the retained complete packet point at the original zero parameter. -/
@[expose] def first (path : ParameterPath overlaps requested) : ParameterPoint overlaps path.sampling.stage :=
  path.firstData.val

/-- Read the retained complete packet point at the original unit parameter. -/
@[expose] def last (path : ParameterPath overlaps requested) : ParameterPoint overlaps path.sampling.stage :=
  path.lastData.val

/-- Read the complete original chord list without repeating point preparation or subdivision. -/
@[expose] def chords (path : ParameterPath overlaps requested) : List (ParameterChord overlaps path.sampling.stage) :=
  path.chordsData.val

/-- The first retained point has the original zero time. -/
theorem first_time (path : ParameterPath overlaps requested) : path.first.endpoint.parameter = 0 :=
  path.firstData.property

/-- The last retained point has the original unit time. -/
theorem last_time (path : ParameterPath overlaps requested) : path.last.endpoint.parameter = 1 :=
  path.lastData.property

/-- The original start and finish of every retained hole-edge row have distinct affine readings.

The actual reversed dyadic boundary edge belongs to the same proper hole
rectangle. Its original nonloop law supplies apartness, and the retained
zero and unit times identify precisely those two coordinate endpoints.
-/
theorem affine_endpoints_ne (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    path.first.affine index ≠ path.last.affine index := by
  have different := PreparedBoxBoundary.boundaryEdges_nonloop cells.depth
    (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
    (boundary.key_hole_member (cycle.source index).position)
  have first : path.first.affine index = (boundary.occurrence (cycle.source index).position).key.1 := by
    rewrite [path.first.affine_eq, path.first_time, Occurrence.point_eq, Affine.line_zero]
    rfl
  have last : path.last.affine index = (boundary.occurrence (cycle.source index).position).key.2 := by
    rewrite [path.last.affine_eq, path.last_time, Occurrence.point_eq, Affine.line_one]
    rfl
  intro same
  exact different ((last.symm.trans same.symm).trans first)

/-- Compute the original edge endpoints' separating sample request without a supplied apartness certificate.

The original nonloop boundary provides affine distinction internally.
The existing finite search receipt retains the actual paid target and
stage. Resampling the two original endpoint caches at that stage keeps
all their affine values and whole inverse banks.
-/
def endpointSeparation (overlaps : BranchOverlaps cycle start capSquare) (path : ParameterPath overlaps requested)
    (index : Fin cycle.edges.length) :
    ParameterPoint.SeparationRequest path.sampling path.first path.last index index :=
  ParameterPoint.separationRequest overlaps path.sampling path.first path.last index index
    (path.affine_endpoints_ne index)

/-- The computed original endpoint request supplies a quantitative parameter-separation bound. -/
theorem endpointSeparation_distance (overlaps : BranchOverlaps cycle start capSquare)
    (path : ParameterPath overlaps requested)
    (index : Fin cycle.edges.length) :
    (neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq (path.first.affine index - path.last.affine index) / (32 * path.sampling.lipschitz) <
        Gaussian.Norm.Basic.normSq
          ((path.first.resample (endpointSeparation overlaps path index).2.stage).get index -
            (path.last.resample (endpointSeparation overlaps path index).2.stage).get index) :=
  path.first.separationRequest_distance path.sampling path.last index index (endpointSeparation overlaps path index)

/-- Resampling both original endpoints at their internally computed stage gives distinct parameter readings. -/
theorem endpointSeparation_ne (overlaps : BranchOverlaps cycle start capSquare)
    (path : ParameterPath overlaps requested)
    (index : Fin cycle.edges.length) :
    (path.first.resample (endpointSeparation overlaps path index).2.stage).get index ≠
      (path.last.resample (endpointSeparation overlaps path index).2.stage).get index := by
  have distancePositive := Gaussian.Norm.Basic.normSq_pos
    (fun zero => path.affine_endpoints_ne index (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero))
  have positive := Fraction.Order.Field.div_pos_direct
    (Arithmetic.mul_pos_direct (neighborhoods.separation higher).margin_pos distancePositive)
    (separationMultiplier_positive path.sampling.lipschitz_positive)
  intro same
  have bound := endpointSeparation_distance overlaps path index
  rewrite [same, Gaussian.Basic.sub_self, Gaussian.Norm.Basic.normSq_zero] at bound
  exact bound.not_ge positive.le

/-- Read the independently retained squared accuracy of the original cyclic endpoint comparisons. -/
@[expose] def seamAccuracy (path : ParameterPath overlaps requested) : Fraction.Rational := path.seamAccuracyData.val

/-- The retained seam request is strictly positive. -/
theorem seamAccuracy_positive (path : ParameterPath overlaps requested) : 0 < path.seamAccuracy :=
  path.seamAccuracyData.property.1

/-- The retained seam request also pays the original positional accuracy. -/
theorem seamAccuracy_le (path : ParameterPath overlaps requested) : path.seamAccuracy ≤ path.sampling.accuracy :=
  path.seamAccuracyData.property.2

/-- Read the same original endpoint-comparison bank retained before the common point samples were produced. -/
@[expose] def seams (path : ParameterPath overlaps requested) :
    ParameterSeams overlaps (path.first.readingsAt path.first_time (by constructor <;> decide))
      (path.last.readingsAt path.last_time (by constructor <;> decide)) path.seamAccuracy :=
  path.seamsData.val

/-- The actual common sample stage pays every original cyclic endpoint comparison. -/
theorem seams_stage (path : ParameterPath overlaps requested) : path.seams.stage ≤ path.sampling.stage :=
  path.seamsData.property

/-- Read the same complete original packet programs at the retained zero endpoint. -/
@[expose] def sources (path : ParameterPath overlaps requested) : overlaps.At 0 (by constructor <;> decide) :=
  path.first.readingsAt path.first_time (by constructor <;> decide)

/-- Read the same complete original packet programs at the retained unit endpoint. -/
@[expose] def targets (path : ParameterPath overlaps requested) : overlaps.At 1 (by constructor <;> decide) :=
  path.last.readingsAt path.last_time (by constructor <;> decide)

/-- Independent later readings at every original cyclic packet join pay the same retained squared accuracy. -/
theorem seam_samples_bound (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    {leftStage rightStage : Nat} (leftLater : path.sampling.stage ≤ leftStage)
    (rightLater : path.sampling.stage ≤ rightStage) :
    Gaussian.Norm.Basic.normSq ((path.targets.overlap index).input.sample leftStage -
      (path.sources.overlap (overlaps.next index)).input.sample rightStage) < path.seamAccuracy :=
  (path.seams.get index).close (((path.seams.left_ge index).trans path.seams_stage).trans leftLater)
    (((path.seams.right_ge index).trans path.seams_stage).trans rightLater)

/-- Independent later endpoint readings also pay the original positional accuracy. -/
theorem seam_samples (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    {leftStage rightStage : Nat} (leftLater : path.sampling.stage ≤ leftStage)
    (rightLater : path.sampling.stage ≤ rightStage) :
    Gaussian.Norm.Basic.normSq ((path.targets.overlap index).input.sample leftStage -
      (path.sources.overlap (overlaps.next index)).input.sample rightStage) < path.sampling.accuracy :=
  (path.seam_samples_bound index leftLater rightLater).trans_le path.seamAccuracy_le

/-- The same cached endpoint samples pay the independently retained seam request. -/
theorem seam_close_bound (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (path.last.get index - path.first.get (overlaps.next index)) <
      path.seamAccuracy :=
  (congrArg Gaussian.Norm.Basic.normSq (congrArg₂ (fun last first => last - first)
    (path.last.get_eq_at index path.last_time (by constructor <;> decide))
    (path.first.get_eq_at (overlaps.next index) path.first_time (by constructor <;> decide)))).trans_lt
      (path.seam_samples_bound index (Nat.le_refl _) (Nat.le_refl _))

/-- The actual outgoing anchor stays inside the incoming row's same original sheet source box.

The retained seam preparation pays its incoming program's strict-interior
request before either endpoint is sampled. Its stronger comparison keeps
the actual outgoing anchor in that original incoming frame box.
-/
theorem first_next_inside_last_sheetBox (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    (path.last.sheetBox index).Contains (path.first.get (overlaps.next index)) := by
  have inside := path.seams.source_contains index path.seams_stage path.seams_stage
  rewrite [← path.first.get_eq_at (overlaps.next index) path.first_time (by constructor <;> decide)] at inside
  rewrite [path.last.sheetBox_eq]
  exact inside

/-- A point close to the actual incoming endpoint stays in its same retained original sheet source box. -/
theorem contains_of_near_last (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    {point : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (point - path.last.get index) ≤ path.seams.clearance index) :
    (path.last.sheetBox index).Contains point := by
  have same := congrArg Gaussian.Norm.Basic.normSq (congrArg (fun value => point - value)
    (path.last.get_eq_at index path.last_time (by constructor <;> decide)))
  have inside := path.seams.contains_of_near index path.seams_stage (same.symm.trans_le near)
  rewrite [path.last.sheetBox_eq]
  exact inside

/-- The same cached endpoint samples also pay the original positional accuracy. -/
theorem seam_close (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (path.last.get index - path.first.get (overlaps.next index)) <
      path.sampling.accuracy :=
  (path.seam_close_bound index).trans_le path.seamAccuracy_le

/-- The retained incoming and outgoing affine bases are the same actual original cyclic packet vertex. -/
theorem seam_base (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    path.last.affine index = path.first.affine (overlaps.next index) := by
  rewrite [path.last.affine_eq_line, path.first.affine_eq_line, path.last_time, path.first_time,
    Affine.line_one, Affine.line_zero]
  exact congrArg vertices.coordinate (overlaps.adjacent index)

/-- Every cyclic connector uniformly approximates the same retained outgoing endpoint program at all later stages.

The cached incoming sample and every later original outgoing sample pay
the same finite seam comparison. Affine chord containment controls every
connector point, and the independently retained seam accuracy pays the
squared error without another root or point preparation.
-/
theorem seam_discrepancy (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) {stage : Nat}
    (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line (path.last.get index) (path.first.get (overlaps.next index) - path.last.get index) time -
        (path.sources.overlap (overlaps.next index)).input.sample stage) < 4 * path.seamAccuracy := by
  have actual := (congrArg Gaussian.Norm.Basic.normSq
    (congrArg (fun value => value - (path.sources.overlap (overlaps.next index)).input.sample stage)
      (path.last.get_eq_at index path.last_time (by constructor <;> decide)))).trans_lt
        (path.seam_samples_bound index (Nat.le_refl _) later)
  let point := Affine.line (path.last.get index)
    (path.first.get (overlaps.next index) - path.last.get index) time
  have nearSource := (Gaussian.Norm.Bounds.normSq_sub_symm point (path.last.get index)).trans_le
    (Affine.Segment.normSq_source_sub_line_le (path.last.get index)
      (path.first.get (overlaps.next index)) unit)
  have chordClose := nearSource.trans_lt (path.seam_close_bound index)
  have estimate := (Gaussian.Norm.Bounds.normSq_sub_le_via point (path.last.get index) _).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide)
      (Arithmetic.add_lt_add_direct chordClose actual))
  have payment : 2 * (path.seamAccuracy + path.seamAccuracy) = 4 * path.seamAccuracy := by ring1
  exact estimate.trans_eq payment

/-- Every cyclic connector pays four times the original positional accuracy against later outgoing readings. -/
theorem seam_error_bound (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) {stage : Nat}
    (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line (path.last.get index) (path.first.get (overlaps.next index) - path.last.get index) time -
        (path.sources.overlap (overlaps.next index)).input.sample stage) < 4 * path.sampling.accuracy :=
  (path.seam_discrepancy index unit later).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct path.seamAccuracy_le (show (0 : Fraction.Rational) ≤ 4 by decide))

/-- Every cyclic connector pays the original requested error against the same retained outgoing endpoint program. -/
theorem seam_error (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) {stage : Nat}
    (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line (path.last.get index) (path.first.get (overlaps.next index) - path.last.get index) time -
        (path.sources.overlap (overlaps.next index)).input.sample stage) < requested :=
  (path.seam_error_bound index unit later).trans_le path.sampling.accuracy_paid

/-- Adjacent chords identify their entire original endpoint program caches. -/
theorem endpoints (path : ParameterPath overlaps requested) :
    PathEndpoints Prod.fst Prod.snd path.chords path.first path.last := path.chordsData.property.1

/-- The cached chord intervals cover exactly the complete computed dyadic parameter subdivision. -/
theorem intervals (path : ParameterPath overlaps requested) : path.chords.map ParameterChord.interval =
    Subdivision.dyadicEdges path.sampling.depth path.first.endpoint path.last.endpoint := path.chordsData.property.2

/-- The retained chord family has exactly two to the power of its same stored spatial depth entries. -/
theorem length (path : ParameterPath overlaps requested) : path.chords.length = 2 ^ path.sampling.depth := by
  have count := congrArg List.length path.intervals
  rewrite [List.Map.length_map, Subdivision.dyadicEdges_length] at count
  exact count

/-- Every original packet edge reads a connected rational path through the same retained endpoint samples. -/
theorem coordinate_path (path : ParameterPath overlaps requested) (index : Fin cycle.edges.length) :
    PathEndpoints Prod.fst Prod.snd
      (path.chords.map fun chord => (chord.1.get index, chord.2.get index))
      (path.first.get index) (path.last.get index) := by
  have project : ∀ {chords : List (ParameterChord overlaps path.sampling.stage)}
      {first last : ParameterPoint overlaps path.sampling.stage},
      PathEndpoints Prod.fst Prod.snd chords first last →
        PathEndpoints Prod.fst Prod.snd (chords.map fun chord => (chord.1.get index, chord.2.get index))
          (first.get index) (last.get index) := by
    intro chords first last connected
    induction connected with
    | nil => exact .nil _
    | cons tail previous => exact .cons previous
  exact project path.endpoints

/-- Resample only the interior nodes while carrying the same retained new endpoints through the original chord spine. -/
private def resampleBetween {stage : Nat} (later : Nat) (last : ParameterPoint overlaps later) :
    (first : ParameterPoint overlaps later) → List (ParameterChord overlaps stage) →
      List (ParameterChord overlaps later)
  | _first, [] => []
  | first, chord :: remaining =>
      match remaining with
      | [] => [(first, last)]
      | _next :: _tail =>
          let middle := chord.2.resample later
          (first, middle) :: resampleBetween later last middle remaining

/-- The shared-node resampler agrees on complete retained points with mapping the original exact endpoint path. -/
private theorem resampleBetween_eq {stage : Nat} {chords : List (ParameterChord overlaps stage)}
    {first last : ParameterPoint overlaps stage} (connected : PathEndpoints Prod.fst Prod.snd chords first last)
    (later : Nat) :
    resampleBetween later (last.resample later) (first.resample later) chords =
      chords.map (fun chord => (chord.1.resample later, chord.2.resample later)) := by
  induction connected with
  | nil => rfl
  | @cons edge remaining finish tail previous =>
      cases remaining with
      | nil =>
          have same := tail.nil_eq
          change [(edge.1.resample later, finish.resample later)] =
            [(edge.1.resample later, edge.2.resample later)]
          exact congrArg (fun point => [(edge.1.resample later, point)])
            (congrArg (fun point : ParameterPoint overlaps stage => point.resample later) same).symm
      | cons next remaining =>
          change (edge.1.resample later, edge.2.resample later) ::
              resampleBetween later (finish.resample later) (edge.2.resample later) (next :: remaining) = _
          rewrite [previous]
          rfl

/-- Retag the same retained seam bank to the original endpoint programs at a supplied sample stage.

The source and target equalities are the endpoint resampler's original
complete-reading identities. Only these indices change; the actual seam
entries and independently retained accuracy remain the original values.
-/
private def resampleSeams (path : ParameterPath overlaps requested) (later : Nat) :
    ParameterSeams overlaps
      ((path.first.resample later).readingsAt
        ((congrArg Subdivision.Endpoint.parameter (path.first.resample_endpoint later)).trans path.first_time)
        (by constructor <;> decide))
      ((path.last.resample later).readingsAt
        ((congrArg Subdivision.Endpoint.parameter (path.last.resample_endpoint later)).trans path.last_time)
        (by constructor <;> decide)) path.seamAccuracy :=
  path.seams.transport
    (path.first.resample_readingsAt later path.first_time (by constructor <;> decide)).symm
    (path.last.resample_readingsAt later path.last_time (by constructor <;> decide)).symm rfl

/-- The named endpoint retag retains the complete original seam-comparison bank. -/
private theorem resampleSeams_heq (path : ParameterPath overlaps requested) (later : Nat) :
    HEq (resampleSeams path later) path.seams :=
  path.seams.transport_heq (otherAccuracy := path.seamAccuracy)
    (path.first.resample_readingsAt later path.first_time (by constructor <;> decide)).symm
    (path.last.resample_readingsAt later path.last_time (by constructor <;> decide)).symm rfl

/-- Raise the whole retained path's sample stage while reusing every original program bank and shared node.

The two complete endpoint observations are resampled once. The original
chord spine produces each interior observation once and passes that same
value to its two neighboring chords. The spatial subdivision, affine
readings, power data and complete original seam bank remain unchanged.
-/
def resample (path : ParameterPath overlaps requested) (floor : Nat) : ParameterPath overlaps requested := by
  let sampling := path.sampling.withStageFloor floor
  let first := path.first.resample sampling.stage
  let last := path.last.resample sampling.stage
  let chords := resampleBetween sampling.stage last first path.chords
  have chordEq := resampleBetween_eq path.endpoints sampling.stage
  have firstTime : first.endpoint.parameter = 0 :=
    (congrArg Subdivision.Endpoint.parameter (path.first.resample_endpoint sampling.stage)).trans path.first_time
  have lastTime : last.endpoint.parameter = 1 :=
    (congrArg Subdivision.Endpoint.parameter (path.last.resample_endpoint sampling.stage)).trans path.last_time
  have connected : PathEndpoints Prod.fst Prod.snd chords first last :=
    Eq.mpr (congrArg (fun word => PathEndpoints Prod.fst Prod.snd word first last) chordEq)
      (path.endpoints.mapVertices (fun point => point.resample sampling.stage))
  have intervalWord :
      (path.chords.map (fun chord => (chord.1.resample sampling.stage, chord.2.resample sampling.stage))).map
        ParameterChord.interval = path.chords.map ParameterChord.interval := by
    induction path.chords with
    | nil => rfl
    | cons chord remaining previous =>
        change chord.interval ::
          (remaining.map (fun edge => (edge.1.resample sampling.stage, edge.2.resample sampling.stage))).map
            ParameterChord.interval = chord.interval :: remaining.map ParameterChord.interval
        exact congrArg (List.cons chord.interval) previous
  have intervals : chords.map ParameterChord.interval =
      Subdivision.dyadicEdges sampling.depth first.endpoint last.endpoint :=
    ((congrArg (fun word => word.map ParameterChord.interval) chordEq).trans intervalWord).trans path.intervals
  have sourceSame : path.sources = first.readingsAt firstTime (by constructor <;> decide) :=
    (path.first.resample_readingsAt sampling.stage path.first_time (by constructor <;> decide)).symm
  have targetSame : path.targets = last.readingsAt lastTime (by constructor <;> decide) :=
    (path.last.resample_readingsAt sampling.stage path.last_time (by constructor <;> decide)).symm
  let seams := resampleSeams path sampling.stage
  have seamStage : seams.stage ≤ sampling.stage :=
    (path.seams.transport_stage sourceSame targetSame rfl).trans_le
      (path.seams_stage.trans (path.sampling.withStageFloor_stage_ge floor))
  exact ⟨sampling, ⟨first, firstTime⟩, ⟨last, lastTime⟩, ⟨chords, connected, intervals⟩,
    ⟨path.seamAccuracy, path.seamAccuracy_positive, path.seamAccuracy_le⟩, ⟨seams, seamStage⟩⟩

/-- Whole-path resampling keeps the original sampling data with only its common stage raised. -/
theorem resample_sampling (path : ParameterPath overlaps requested) (floor : Nat) :
    (path.resample floor).sampling = path.sampling.withStageFloor floor := by rfl

/-- Whole-path resampling pays the additional requested sample floor. -/
theorem resample_stage_ge (path : ParameterPath overlaps requested) (floor : Nat) :
    floor ≤ (path.resample floor).sampling.stage :=
  (path.sampling.withStageFloor_ge floor).trans_eq
    (congrArg ParameterSampling.stage (path.resample_sampling floor)).symm

/-- Whole-path resampling preserves the original computed dyadic depth. -/
theorem resample_depth (path : ParameterPath overlaps requested) (floor : Nat) :
    (path.resample floor).sampling.depth = path.sampling.depth :=
  (congrArg ParameterSampling.depth (path.resample_sampling floor)).trans
    (path.sampling.withStageFloor_depth floor)

/-- Whole-path resampling preserves the exact independently retained seam accuracy. -/
theorem resample_seamAccuracy (path : ParameterPath overlaps requested) (floor : Nat) :
    (path.resample floor).seamAccuracy = path.seamAccuracy := by rfl

/-- The same original path's retained fourth-order request and exact resampled realization.

This view contains the original bounded search receipt and an original
parameter path with its literal resampling identity. It introduces no new
point, inverse, chord or path representation.
-/
abbrev InterpolationRefinement (path : ParameterPath overlaps requested) : Type 2 :=
  (request : Search.Selection 1 path.sampling.stage ((quarterRadius 1 path.sampling.depth) ^ 2 / 2)) ×
    {refined : ParameterPath overlaps requested // refined = path.resample request.stage}

namespace InterpolationRefinement

variable {originalPath : ParameterPath overlaps requested}

/-- Read the same complete finite residual request retained by the interpolation refinement. -/
@[expose] def request (refinement : originalPath.InterpolationRefinement) :
    Search.Selection 1 originalPath.sampling.stage ((quarterRadius 1 originalPath.sampling.depth) ^ 2 / 2) :=
  refinement.1

/-- Read the actual original parameter path resampled by the same retained request. -/
@[expose] def path (refinement : originalPath.InterpolationRefinement) : ParameterPath overlaps requested :=
  refinement.2.val

/-- The retained realization is the original shared-node resampler applied to its actual returned request stage. -/
theorem path_eq (refinement : originalPath.InterpolationRefinement) :
    refinement.path = originalPath.resample refinement.request.stage := refinement.2.property

/-- The refinement keeps the same complete positional sampling bank with only its common stage raised. -/
theorem sampling_eq (refinement : originalPath.InterpolationRefinement) :
    refinement.path.sampling = originalPath.sampling.withStageFloor refinement.request.stage :=
  (congrArg ParameterPath.sampling refinement.path_eq).trans
    (originalPath.resample_sampling refinement.request.stage)

end InterpolationRefinement

/-- Retain the computed fourth-order request together with the same path resampled at its returned stage.

The request is computed once from the original depth and stage. Its
actual stage drives the shared-node resampler once, and the result keeps
its exact construction identity beside the same retained search receipt.
-/
def refineInterpolation (path : ParameterPath overlaps requested) : path.InterpolationRefinement :=
  let request := path.sampling.interpolationRequest
  let refined := path.resample request.stage
  ⟨request, refined, rfl⟩

/-- Whole-path resampling returns the same complete resampled original first observation. -/
theorem resample_first (path : ParameterPath overlaps requested) (floor : Nat) :
    HEq (path.resample floor).first (path.first.resample (path.sampling.withStageFloor floor).stage) := by rfl

/-- Whole-path resampling returns the same complete resampled original final observation. -/
theorem resample_last (path : ParameterPath overlaps requested) (floor : Nat) :
    HEq (path.resample floor).last (path.last.resample (path.sampling.withStageFloor floor).stage) := by rfl

/-- The shared-node resampler agrees on the entire original ordered word of complete resampled observations. -/
theorem resample_chords (path : ParameterPath overlaps requested) (floor : Nat) :
    HEq (path.resample floor).chords
      (path.chords.map fun chord => (chord.1.resample (path.sampling.withStageFloor floor).stage,
        chord.2.resample (path.sampling.withStageFloor floor).stage)) := by
  apply heq_of_eq
  exact resampleBetween_eq path.endpoints (path.sampling.withStageFloor floor).stage

/-- Whole-path resampling preserves the complete original source program bank. -/
theorem resample_sources (path : ParameterPath overlaps requested) (floor : Nat) :
    (path.resample floor).sources = path.sources :=
  path.first.resample_readingsAt (path.sampling.withStageFloor floor).stage path.first_time
    (by constructor <;> decide)

/-- Whole-path resampling preserves the complete original target program bank. -/
theorem resample_targets (path : ParameterPath overlaps requested) (floor : Nat) :
    (path.resample floor).targets = path.targets :=
  path.last.resample_readingsAt (path.sampling.withStageFloor floor).stage path.last_time
    (by constructor <;> decide)

/-- Whole-path resampling preserves the complete original seam-comparison bank. -/
theorem resample_seams (path : ParameterPath overlaps requested) (floor : Nat) :
    HEq (path.resample floor).seams path.seams := by
  let later := (path.sampling.withStageFloor floor).stage
  change HEq (resampleSeams path later) path.seams
  exact resampleSeams_heq path later

/-- Bisect with one original midpoint cache shared by the two retained subpaths.

Both endpoint objects are supplied as retained values. The depth recursion
prepares each new midpoint once, passes it unchanged to its two children
and concatenates their same chord lists.
-/
def subdivide (overlaps : BranchOverlaps cycle start capSquare) (stage : Nat) :
    (depth : Nat) → (first last : ParameterPoint overlaps stage) →
      {chords : List (ParameterChord overlaps stage) //
        PathEndpoints Prod.fst Prod.snd chords first last ∧
          chords.map ParameterChord.interval = Subdivision.dyadicEdges depth first.endpoint last.endpoint}
  | 0, first, last => ⟨[(first, last)], .cons (.nil last), rfl⟩
  | depth + 1, first, last =>
      let middle := (ParameterPoint.ofEndpoint overlaps stage
        ⟨midpoint first.endpoint.parameter last.endpoint.parameter,
          midpoint_inside first.endpoint.inside last.endpoint.inside⟩).val
      let left := subdivide overlaps stage depth first middle
      let right := subdivide overlaps stage depth middle last
      ⟨left.val ++ right.val, left.property.1.append right.property.1, by
        rewrite [List.Map.map_append, left.property.2, right.property.2]
        rfl⟩

/-- Construct the complete original parameter path using one supplied retained positional sampling plan.

The same plan supplies every positional request and shared spatial depth.
The supplied seam accuracy can refine the positional request independently.
The endpoint banks and cyclic seam comparisons raise only the common sample
stage, preserving the original power, multiplier and occurrence caches.
-/
def ofSampling (overlaps : BranchOverlaps cycle start capSquare) (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    ParameterPath overlaps requested := by
  let source : Subdivision.Endpoint := ⟨0, by constructor <;> decide⟩
  let target : Subdivision.Endpoint := ⟨1, by constructor <;> decide⟩
  let sources := endpoints.sources
  let targets := endpoints.targets
  let seams := ParameterSeams.ofReadings (cells := cells) (refined := refined) (boundary := boundary)
    (cycle := cycle) (vertices := vertices) (identified := identified) overlaps sources targets seamAccuracy.val
    seamAccuracy.property.1 endpoints.interiors
  let sampling := original.withStageFloor seams.stage
  let first := ParameterPoint.ofReadings overlaps sampling.stage source sources
  let last := ParameterPoint.ofReadings overlaps sampling.stage target targets
  have firstTime := congrArg Subdivision.Endpoint.parameter first.property.1
  have lastTime := congrArg Subdivision.Endpoint.parameter last.property.1
  have firstSame : first.val.readingsAt firstTime source.inside = sources :=
    eq_of_heq ((first.val.readingsAt_heq firstTime source.inside).trans first.property.2)
  have lastSame : last.val.readingsAt lastTime target.inside = targets :=
    eq_of_heq ((last.val.readingsAt_heq lastTime target.inside).trans last.property.2)
  let retained := seams.transport firstSame.symm lastSame.symm rfl
  have paid : retained.stage ≤ sampling.stage :=
    (seams.transport_stage firstSame.symm lastSame.symm rfl).trans_le (original.withStageFloor_ge seams.stage)
  let chords := subdivide overlaps sampling.stage sampling.depth first.val last.val
  exact ⟨sampling, ⟨first.val, firstTime⟩, ⟨last.val, lastTime⟩, chords, seamAccuracy, ⟨retained, paid⟩⟩

/-- Constructing the path preserves the same original retained power polynomial. -/
theorem ofSampling_powerPolynomial (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).sampling.powerPolynomial = original.powerPolynomial := by rfl

/-- Constructing the path preserves the same original cap multiplier. -/
theorem ofSampling_lipschitz (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).sampling.lipschitz = original.lipschitz := by rfl

/-- Constructing the path preserves the same original clipped sampling accuracy. -/
theorem ofSampling_accuracy (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).sampling.accuracy = original.accuracy := by rfl

/-- Constructing the path preserves the same original spatial depth. -/
theorem ofSampling_depth (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).sampling.depth = original.depth := by rfl

/-- Constructing the path preserves the original common stage while also paying its computed seam floor. -/
theorem ofSampling_stage_ge (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    original.stage ≤ (ofSampling overlaps original seamAccuracy endpoints).sampling.stage := Nat.Order.le_max_right _ _

/-- Constructing the path preserves each complete original positional sampling preparation. -/
theorem ofSampling_get (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (position : Fin boundary.keys.length)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    HEq ((ofSampling overlaps original seamAccuracy endpoints).sampling.get position) (original.get position) := by rfl

/-- Constructing the path retains the exact supplied cyclic comparison accuracy. -/
theorem ofSampling_seamAccuracy (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).seamAccuracy = seamAccuracy.val := by rfl

/-- Constructing the path consumes the same supplied complete zero-endpoint program bank. -/
theorem ofSampling_sources (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).sources = endpoints.sources := by
  apply eq_of_heq
  exact ((ofSampling overlaps original seamAccuracy endpoints).first.readingsAt_heq
    (ofSampling overlaps original seamAccuracy endpoints).first_time (by constructor <;> decide)).trans
      (by rfl)

/-- Constructing the path consumes the same supplied complete unit-endpoint program bank. -/
theorem ofSampling_targets (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).targets = endpoints.targets := by
  apply eq_of_heq
  exact ((ofSampling overlaps original seamAccuracy endpoints).last.readingsAt_heq
    (ofSampling overlaps original seamAccuracy endpoints).last_time (by constructor <;> decide)).trans
      (by rfl)

/-- Constructing the path keeps the same incoming clearance retained before its spatial depth was chosen. -/
theorem ofSampling_clearance (overlaps : BranchOverlaps cycle start capSquare)
    (original : ParameterSampling overlaps requested) (index : Fin cycle.edges.length)
    (seamAccuracy : {value : Fraction.Rational // 0 < value ∧ value ≤ original.accuracy} :=
      ⟨original.accuracy, original.accuracy_positive, Basic.le_refl _⟩)
    (endpoints : ParameterSeams.EndpointBanks overlaps := ParameterSeams.EndpointBanks.ofOverlaps overlaps) :
    (ofSampling overlaps original seamAccuracy endpoints).seams.clearance index =
      (endpoints.interiors.get index).clearance := by
  have same := congrArg (fun readings : overlaps.At 1 (by constructor <;> decide) =>
    (readings.samples index).coordinate.interiorClearance)
      (ofSampling_targets overlaps original seamAccuracy endpoints)
  exact ((ofSampling overlaps original seamAccuracy endpoints).seams.clearance_eq index).trans
    (same.trans (endpoints.interiors.get index).clearance_eq.symm)

/-- Construct the complete rational parameter path directly from the original retained hole packet.

The packet's own positive clearance supplies the accuracy. Original
positional occurrences determine a shared sampling preparation, and one
complete endpoint cache at each dyadic node serves all original sheets.
-/
def ofOverlaps (overlaps : BranchOverlaps cycle start capSquare)
    (requested : Fraction.Rational) (positive : 0 < requested) :
    ParameterPath overlaps requested :=
  ofSampling overlaps (ParameterSampling.ofOverlaps overlaps requested positive)

/-- Every actual cached chord interval has the complete subdivision's retained squared width. -/
theorem displacement (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) :
    (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 = quarterRadius 1 path.sampling.depth := by
  have included := List.Map.mem_map_of_mem (f := ParameterChord.interval) member
  rewrite [path.intervals] at included
  have width := Subdivision.dyadicEdges_displacement path.sampling.depth path.first.endpoint path.last.endpoint
    included
  rewrite [path.first_time, path.last_time, show ((0 : Fraction.Rational) - 1) ^ 2 = 1 by decide] at width
  exact width

/-- Every retained affine chord has its original signed edge quadrance times the computed squared dyadic width.

Both endpoints read the same original signed occurrence at their
retained dyadic parameters. Their affine readbacks and exact subdivision
width identify the quadrance without reconstructing either point.
-/
theorem affine_displacement (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (chord.2.affine index - chord.1.affine index) =
      Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1) * quarterRadius 1 path.sampling.depth := by
  rewrite [chord.2.affine_eq, chord.1.affine_eq, Occurrence.point_eq, Occurrence.point_eq, Affine.normSq_line_sub]
  have reverse : (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by ring1
  rewrite [reverse, path.displacement chord member]
  rfl

/-- The endpoints of every original retained dyadic chord have their original increasing parameter order. -/
theorem ordered (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) : chord.1.endpoint.parameter ≤ chord.2.endpoint.parameter := by
  have included := List.Map.mem_map_of_mem (f := ParameterChord.interval) member
  rewrite [path.intervals] at included
  have increasing : path.first.endpoint.parameter ≤ path.last.endpoint.parameter := by
    rewrite [path.first_time, path.last_time]
    decide
  exact (Subdivision.dyadicEdges_between path.sampling.depth path.first.endpoint path.last.endpoint
    increasing included).2.1

/-- Every unit-parameter point stays between the same retained chord's original ordered parameters. -/
theorem parameter_between (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    chord.1.endpoint.parameter ≤ chord.parameter time ∧ chord.parameter time ≤ chord.2.endpoint.parameter := by
  have width := Arithmetic.sub_nonneg_direct (path.ordered chord member)
  have lower := Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl chord.1.endpoint.parameter)
    (Arithmetic.mul_nonneg_direct width inside.1)
  have upper := Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl chord.1.endpoint.parameter)
    (Arithmetic.mul_le_mul_of_nonneg_left_direct inside.2 width)
  constructor
  · exact (show chord.1.endpoint.parameter = chord.1.endpoint.parameter + 0 by ring1).trans_le lower
  · exact upper.trans_eq (by ring1)

/-- Every unit-parameter point of an original retained chord has a parameter inside the same original unit interval. -/
theorem parameter_inside (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ chord.parameter time ∧ chord.parameter time ≤ 1 :=
  ⟨Fraction.Order.Basic.le_trans _ _ _ chord.1.endpoint.inside.1 (path.parameter_between chord member inside).1,
    Fraction.Order.Basic.le_trans _ _ _ (path.parameter_between chord member inside).2 chord.2.endpoint.inside.2⟩

/-- A retained intervening chord supplies a full dyadic parameter gap between its two outside neighbors.

The actual connected chord word orders every intermediate endpoint. Its
retained displacement fixes the skipped chord's squared width, so the two
outside intervals have that same full step between them.
-/
theorem nonadjacent_parameter_gap (path : ParameterPath overlaps requested)
    (first skipped last : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ first :: (between ++ skipped :: last :: after)) :
    first.2.endpoint.parameter ≤ last.1.endpoint.parameter ∧
      quarterRadius 1 path.sampling.depth ≤ (last.1.endpoint.parameter - first.2.endpoint.parameter) ^ 2 := by
  have connected := path.endpoints
  rewrite [word] at connected
  obtain ⟨_start, _prefix, tail⟩ := connected.split_append
  obtain ⟨middle, intervening, remaining⟩ := tail.cons_tail.split_append
  have shared : skipped.2 = last.1 := remaining.cons_tail.cons_start
  have skippedMember : skipped ∈ path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.tail _
      (List.Membership.mem_append.mpr (Or.inr (.head _)))))
  have beforeMiddle : first.2.endpoint.parameter ≤ middle.endpoint.parameter :=
    intervening.relates (fun left right => left.endpoint.parameter ≤ right.endpoint.parameter)
      (fun _ => Fraction.Order.Basic.le_refl _) (fun _ _ _ first last => first.trans last) (by
        intro chord member
        apply path.ordered chord
        rewrite [word]
        exact List.Membership.mem_append.mpr (Or.inr (.tail _
          (List.Membership.mem_append.mpr (Or.inl member)))))
  have beforeSkipped : first.2.endpoint.parameter ≤ skipped.1.endpoint.parameter :=
    beforeMiddle.trans_eq (congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
      point.endpoint.parameter) remaining.cons_start)
  have skippedOrdered := path.ordered skipped skippedMember
  have ordered : first.2.endpoint.parameter ≤ last.1.endpoint.parameter :=
    (beforeSkipped.trans skippedOrdered).trans_eq
      (congrArg (fun point : ParameterPoint overlaps path.sampling.stage => point.endpoint.parameter) shared)
  have gap : skipped.2.endpoint.parameter - skipped.1.endpoint.parameter ≤
      last.1.endpoint.parameter - first.2.endpoint.parameter := by
    rewrite [← shared]
    exact Arithmetic.sub_le_sub_direct (Fraction.Order.Basic.le_refl _) beforeSkipped
  have reverse : (skipped.2.endpoint.parameter - skipped.1.endpoint.parameter) ^ 2 =
      (skipped.1.endpoint.parameter - skipped.2.endpoint.parameter) ^ 2 := by ring1
  have width := (path.displacement skipped skippedMember).symm.trans_le
    (reverse.symm.trans_le (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct skippedOrdered) gap 2))
  exact ⟨ordered, width⟩

/-- Every original parameter chord has endpoint discrepancy below the same internally computed positive accuracy. -/
theorem close (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq (chord.1.get index - chord.2.get index) < path.sampling.accuracy :=
  ParameterPoint.close path.sampling chord.1 chord.2 index (path.displacement chord member).le

/-- Every point of every retained parameter chord keeps one quarter of the original packet's positive quadrance floor.
-/
theorem lower (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) (index : Fin cycle.edges.length)
    {time : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) :
    overlaps.parameters.lower / 4 ≤ Gaussian.Norm.Basic.normSq (chord.point index time) :=
  Affine.Segment.normSq_line_lower_of_close _ _ (chord.1.lower index)
    ((path.close chord member index).le.trans path.sampling.accuracy_le_quarter) inside

/-- Both endpoint discrepancies of an interpolated chord are paid by its original computed squared width. -/
theorem parameter_discrepancy (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    (chord.1.endpoint.parameter - chord.parameter time) ^ 2 ≤ quarterRadius 1 path.sampling.depth ∧
      (chord.2.endpoint.parameter - chord.parameter time) ^ 2 ≤ quarterRadius 1 path.sampling.depth := by
  have between := path.parameter_between chord member inside
  have firstSquare := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct between.1)
    (Arithmetic.sub_le_sub_right_direct between.2 chord.1.endpoint.parameter) 2
  have lastSquare := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct between.2)
    (Arithmetic.sub_le_sub_left_direct between.1 chord.2.endpoint.parameter) 2
  have reverse : (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by ring1
  rewrite [reverse, path.displacement chord member] at firstSquare lastSquare
  exact ⟨(show (chord.1.endpoint.parameter - chord.parameter time) ^ 2 =
    (chord.parameter time - chord.1.endpoint.parameter) ^ 2 by ring1).trans_le firstSquare, lastSquare⟩

/-- Every original chord has a quadratic interpolation bound against its actual same-parameter program reading.

The computed dyadic width pays both endpoint discrepancies internally.
Both Taylor coefficients and inverse margins come from the same retained
branch and cap, and the two actual sample stages remain explicit. The
caller supplies no local analytic or interpolation certificate.
-/
theorem interpolation_error_bound_of_residual (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (path.parameter_inside chord member inside)) (stage : Nat)
    {residual : Fraction.Rational} (paid : quarterRadius 1 path.sampling.stage + quarterRadius 1 stage ≤ residual) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth) residual := by
  let observed := ParameterPoint.ofReadings overlaps stage
    ⟨chord.parameter time, path.parameter_inside chord member inside⟩ readings
  have parameterEq : observed.val.endpoint.parameter = chord.parameter time :=
    congrArg Subdivision.Endpoint.parameter observed.property.1
  have discrepancies := path.parameter_discrepancy chord member inside
  have firstSmall := (congrArg (fun parameter => (chord.1.endpoint.parameter - parameter) ^ 2)
    parameterEq).trans_le discrepancies.1
  have lastSmall := (congrArg (fun parameter => (chord.2.endpoint.parameter - parameter) ^ 2)
    parameterEq).trans_le discrepancies.2
  have bounded := ParameterChord.interpolation_error_bound_of_residual path.sampling chord observed.val index inside
    parameterEq firstSmall lastSmall paid
  exact (congrArg Gaussian.Norm.Basic.normSq
    (congrArg (fun value => chord.point index time - value)
      (ParameterPoint.ofReadings_get overlaps stage
        ⟨chord.parameter time, path.parameter_inside chord member inside⟩ readings index))).symm.trans_le bounded

/-- Every original chord's two actual finite residuals give its quadratic interpolation bound. -/
theorem interpolation_error_bound (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (path.parameter_inside chord member inside)) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth)
        (quarterRadius 1 path.sampling.stage + quarterRadius 1 stage) :=
  path.interpolation_error_bound_of_residual chord member index inside readings stage (Fraction.Order.Basic.le_refl _)

/-- The computed residual refinement gives every actual chord a fourth-order spatial interpolation budget.

The same retained request pays both independent sample stages. Resampling
keeps the original spatial width, inverse banks, affine readings and seam
comparisons. The actual same-parameter program supplies its own reading;
no analytic or residual-payment certificate is supplied by the caller.
-/
theorem resample_interpolation_error_bound (path : ParameterPath overlaps requested)
    (request : Search.Selection 1 path.sampling.stage ((quarterRadius 1 path.sampling.depth) ^ 2 / 2))
    (chord : ParameterChord overlaps (path.resample request.stage).sampling.stage)
    (member : chord ∈ (path.resample request.stage).chords) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time)
      ((path.resample request.stage).parameter_inside chord member inside))
    {stage : Nat} (later : (path.resample request.stage).sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 path.sampling.depth)
        ((quarterRadius 1 path.sampling.depth) ^ 2) := by
  have floor := path.resample_stage_ge request.stage
  have paid := path.sampling.interpolationRequest_paid request floor (floor.trans later)
  have bounded := (path.resample request.stage).interpolation_error_bound_of_residual chord member index
    inside readings stage paid.le
  exact bounded.trans_eq (congrArg (fun depth => 4 * overlaps.remainderBound index (quarterRadius 1 depth)
    ((quarterRadius 1 path.sampling.depth) ^ 2)) (path.resample_depth request.stage))

/-- The actual chord projection has a quadratic lower bound when its stored samples pay the squared width.

The source and target derivative bounds use the same original caches.
The actual dyadic affine displacement supplies the linear term, and the
original Taylor estimate supplies the quadratic coefficient.
-/
theorem chord_projection_lower (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length)
    (paid : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤
      (quarterRadius 1 path.sampling.depth) ^ 2) :
    ((overlaps.cap.neighborhoods.separation higher).margin *
        (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
          (boundary.occurrence (cycle.source index).position).key.1) * quarterRadius 1 path.sampling.depth) /
          path.sampling.lipschitz -
      overlaps.remainderBound index 1 1 * (quarterRadius 1 path.sampling.depth) ^ 2) / 2 ≤
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
                (chord.1.get index)).im := by
  have width := path.displacement chord member
  have reverse : (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by ring1
  have bounded := chord.2.interval_projection_lower path.sampling chord.1 index
    (reverse.trans_le width.le) paid
  have affine := path.affine_displacement chord member index
  rewrite [affine] at bounded
  have quadratic := overlaps.remainderBound_quadratic index
    ⟨quarterRadius_nonneg (by decide) path.sampling.depth,
      quarterRadius_le_scale (by decide) path.sampling.depth⟩
  have numerator := Arithmetic.sub_le_sub_left_direct quadratic
    ((overlaps.cap.neighborhoods.separation higher).margin *
      (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1) * quarterRadius 1 path.sampling.depth) /
          path.sampling.lipschitz)
  exact (Fraction.Order.Field.divide_mono numerator (show (0 : Fraction.Rational) < 2 by decide)).trans bounded

/-- A paid squared width makes the specific retained linear-minus-quadratic budget positive.

The power multiplier, remainder coefficient and squared width are
positive. Multiplying the finite width payment by that same width bounds
the quadratic error strictly below the linear term.
-/
private theorem forward_budget_positive
    (margin direction lipschitz coefficient width : Fraction.Rational)
    (lipschitzPositive : 0 < lipschitz) (coefficientPositive : 0 < coefficient) (widthPositive : 0 < width)
    (paid : width < margin * direction / (lipschitz * coefficient)) :
    0 < (margin * (direction * width) / lipschitz - coefficient * width ^ 2) / 2 := by
  have target := (Fraction.Order.Field.lt_div_iff_pos
    (Arithmetic.mul_pos_direct lipschitzPositive coefficientPositive)).mp paid
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct target widthPositive
  have errorSmall : coefficient * width ^ 2 < margin * (direction * width) / lipschitz := by
    apply (Fraction.Order.Field.lt_div_iff_pos lipschitzPositive).mpr
    exact (show (coefficient * width ^ 2) * lipschitz = width * (lipschitz * coefficient) * width by
      ring1).trans_lt (scaled.trans_eq (by ring1))
  exact Fraction.Order.Field.div_pos_direct (Arithmetic.sub_pos_direct errorSmall) (by decide)

/-- A finite original-width payment makes the actual chord point forward along its linearization.

The width threshold uses only the original branch margin, signed edge
quadrance, cached power multiplier and retained unit remainder coefficient.
The supplied residual payment concerns the actual current sample stage.
-/
theorem chord_forward (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (index : Fin cycle.edges.length)
    (residualPaid : quarterRadius 1 path.sampling.stage + quarterRadius 1 path.sampling.stage ≤
      (quarterRadius 1 path.sampling.depth) ^ 2)
    (paid : quarterRadius 1 path.sampling.depth <
      (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
          (boundary.occurrence (cycle.source index).position).key.1) /
            (path.sampling.lipschitz * overlaps.remainderBound index 1 1)) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval
                (chord.1.get index)).im := by
  have positive := forward_budget_positive (overlaps.cap.neighborhoods.separation higher).margin
    (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
      (boundary.occurrence (cycle.source index).position).key.1)) path.sampling.lipschitz
    (overlaps.remainderBound index 1 1) (quarterRadius 1 path.sampling.depth)
    path.sampling.lipschitz_positive
    (overlaps.remainderBound_positive index (show (0 : Fraction.Rational) < 1 by decide))
    (quarterRadius_pos (by decide) path.sampling.depth) paid
  exact positive.trans_le (path.chord_projection_lower chord member index residualPaid)

namespace InterpolationRefinement

variable {originalPath : ParameterPath overlaps requested}

/-- The retained refinement pays every actual chord's fourth-order interpolation budget internally.

Both independent sample residuals use the same stored successful request.
The original cached coefficients, signed inverse margin and dyadic width
supply the remaining explicit bound. All chord and program data come from
the actual retained resampled originalPath.
-/
theorem interpolation_error_bound (refinement : originalPath.InterpolationRefinement)
    (chord : ParameterChord overlaps refinement.path.sampling.stage)
    (member : chord ∈ refinement.path.chords) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1)
    (readings : overlaps.At (chord.parameter time) (refinement.path.parameter_inside chord member inside))
    {stage : Nat} (later : refinement.path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index time - (readings.overlap index).input.sample stage) ≤
      4 * overlaps.remainderBound index (quarterRadius 1 originalPath.sampling.depth)
        ((quarterRadius 1 originalPath.sampling.depth) ^ 2) := by
  have floor : refinement.request.stage ≤ refinement.path.sampling.stage :=
    (originalPath.resample_stage_ge refinement.request.stage).trans_eq
      (congrArg (fun value : ParameterPath overlaps requested => value.sampling.stage) refinement.path_eq).symm
  have paid := originalPath.sampling.interpolationRequest_paid refinement.request floor (floor.trans later)
  have bounded := refinement.path.interpolation_error_bound_of_residual chord member index inside readings
    stage paid.le
  have depth : refinement.path.sampling.depth = originalPath.sampling.depth :=
    (congrArg (fun value : ParameterPath overlaps requested => value.sampling.depth) refinement.path_eq).trans
      (originalPath.resample_depth refinement.request.stage)
  exact bounded.trans_eq (congrArg (fun value => 4 * overlaps.remainderBound index (quarterRadius 1 value)
    ((quarterRadius 1 originalPath.sampling.depth) ^ 2)) depth)

/-- Every refined chord has a forward-projection lower bound polynomial in its original squared width.

The linear term uses the original branch derivative margin, signed edge
quadrance and cached power multiplier. The quadratic coefficient is the
same retained remainder bound at unit width and residual. Both sample
payments come from the internally computed fourth-order request.
-/
theorem chord_projection_lower (refinement : originalPath.InterpolationRefinement)
    (chord : ParameterChord overlaps refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length) :
    ((overlaps.cap.neighborhoods.separation higher).margin *
        (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
          (boundary.occurrence (cycle.source index).position).key.1) * quarterRadius 1 originalPath.sampling.depth) /
          originalPath.sampling.lipschitz -
      overlaps.remainderBound index 1 1 * (quarterRadius 1 originalPath.sampling.depth) ^ 2) / 2 ≤
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im := by
  have floor : refinement.request.stage ≤ refinement.path.sampling.stage :=
    (originalPath.sampling.withStageFloor_ge refinement.request.stage).trans_eq
      (congrArg ParameterSampling.stage refinement.sampling_eq).symm
  have paid := originalPath.sampling.interpolationRequest_paid refinement.request floor floor
  have depth : refinement.path.sampling.depth = originalPath.sampling.depth :=
    (congrArg ParameterSampling.depth refinement.sampling_eq).trans
      (originalPath.sampling.withStageFloor_depth refinement.request.stage)
  have currentPaid : quarterRadius 1 refinement.path.sampling.stage +
      quarterRadius 1 refinement.path.sampling.stage ≤ (quarterRadius 1 refinement.path.sampling.depth) ^ 2 :=
    paid.le.trans_eq (congrArg (fun value => (quarterRadius 1 value) ^ 2) depth.symm)
  have bounded := refinement.path.chord_projection_lower chord member index currentPaid
  have multiplier : refinement.path.sampling.lipschitz = originalPath.sampling.lipschitz :=
    (congrArg ParameterSampling.lipschitz refinement.sampling_eq).trans
      (originalPath.sampling.withStageFloor_lipschitz refinement.request.stage)
  rewrite [depth, multiplier] at bounded
  exact bounded

/-- A finite original-width payment makes the actual refined chord point forward along its linearization.

The width threshold uses only the original branch margin, signed edge
quadrance, cached power multiplier and retained unit remainder coefficient.
All residual payments have already been computed by the same refinement.
-/
theorem chord_forward (refinement : originalPath.InterpolationRefinement)
    (chord : ParameterChord overlaps refinement.path.sampling.stage) (member : chord ∈ refinement.path.chords)
    (index : Fin cycle.edges.length)
    (paid : quarterRadius 1 originalPath.sampling.depth <
      (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
          (boundary.occurrence (cycle.source index).position).key.1) /
            (originalPath.sampling.lipschitz * overlaps.remainderBound index 1 1)) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative refinement.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im := by
  have positive := forward_budget_positive (overlaps.cap.neighborhoods.separation higher).margin
    (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
      (boundary.occurrence (cycle.source index).position).key.1)) originalPath.sampling.lipschitz
    (overlaps.remainderBound index 1 1) (quarterRadius 1 originalPath.sampling.depth)
    originalPath.sampling.lipschitz_positive
    (overlaps.remainderBound_positive index (show (0 : Fraction.Rational) < 1 by decide))
    (quarterRadius_pos (by decide) originalPath.sampling.depth) paid
  exact positive.trans_le (refinement.chord_projection_lower chord member index)

end InterpolationRefinement

/-- Every retained chord uniformly approximates the actual original parameter programs on its complete interval.

The retained source node and every actual program point lie within the
same computed spatial cell. The original inverse estimate applies at all
later stages, while chord convexity controls every rational chord point.
The displayed error uses four times that same retained clipped accuracy.
-/
theorem error_bound (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) (index : Fin cycle.edges.length) {time chordTime : Fraction.Rational}
    {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (between : chord.1.endpoint.parameter ≤ time ∧ time ≤ chord.2.endpoint.parameter)
    (chordInside : 0 ≤ chordTime ∧ chordTime ≤ 1) {stage : Nat} (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index chordTime - (readings.overlap index).input.sample stage) <
      4 * path.sampling.accuracy := by
  have scalar := Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct between.1)
    (Arithmetic.sub_le_sub_right_direct between.2 chord.1.endpoint.parameter) 2
  have firstSquare : (time - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - time) ^ 2 := by ring1
  have lastSquare : (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by ring1
  rewrite [firstSquare, lastSquare, path.displacement chord member] at scalar
  have actual := chord.1.close_reading path.sampling readings index later scalar
  have nearSource := (Gaussian.Norm.Bounds.normSq_sub_symm (chord.point index chordTime) (chord.1.get index)).trans_le
    (Affine.Segment.normSq_source_sub_line_le (chord.1.get index) (chord.2.get index) chordInside)
  have chordClose := nearSource.trans_lt (path.close chord member index)
  have estimate := (Gaussian.Norm.Bounds.normSq_sub_le_via _ (chord.1.get index) _).trans_lt
    (Arithmetic.mul_lt_mul_of_pos_left_direct (show (0 : Fraction.Rational) < 2 by decide)
      (Arithmetic.add_lt_add_direct chordClose actual))
  have payment : 2 * (path.sampling.accuracy + path.sampling.accuracy) = 4 * path.sampling.accuracy := by ring1
  exact estimate.trans_eq payment

/-- The same retained chord pays its original requested error against every actual program on its complete interval. -/
theorem error (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) (index : Fin cycle.edges.length) {time chordTime : Fraction.Rational}
    {inside : 0 ≤ time ∧ time ≤ 1} (readings : overlaps.At time inside)
    (between : chord.1.endpoint.parameter ≤ time ∧ time ≤ chord.2.endpoint.parameter)
    (chordInside : 0 ≤ chordTime ∧ chordTime ≤ 1) {stage : Nat} (later : path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq (chord.point index chordTime - (readings.overlap index).input.sample stage) <
      requested :=
  (path.error_bound chord member index readings between chordInside later).trans_le path.sampling.accuracy_paid

/-- No point of any complete retained rational parameter chord is zero. -/
theorem nonzero (path : ParameterPath overlaps requested) (chord : ParameterChord overlaps path.sampling.stage)
    (member : chord ∈ path.chords) (index : Fin cycle.edges.length)
    {time : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) : chord.point index time ≠ 0 := by
  intro zero
  have lower := path.lower chord member index inside
  rewrite [zero, Gaussian.Norm.Basic.normSq_zero] at lower
  exact (Fraction.Order.Field.div_pos_direct overlaps.parameters.positive (by decide)).not_ge lower

/-- Every complete retained parameter chord is disjoint from the same packet's entire smaller cap square. -/
theorem outside_innerCap (path : ParameterPath overlaps requested)
    (chord : ParameterChord overlaps path.sampling.stage) (member : chord ∈ path.chords)
    (inner : InnerCap overlaps) (index : Fin cycle.edges.length) {time : Fraction.Rational}
    (inside : 0 ≤ time ∧ time ≤ 1) : ¬inner.val.box.Contains (chord.point index time) :=
  inner.outside_of_quarter (path.lower chord member index inside)

end ParameterPath

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
