module

public import Purelib.Curves.Superelliptic.Branches.ParameterPath
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Nat.Order
import Purelib.Data.Vector.Dependent
public import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Norm.Stability
import Purelib.Data.Gaussian.Cast
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Tactic.Ring
import Purelib.Topology.Chain.PathBoundary
import Init.Data.List.TakeDrop
import Purelib.Data.List.Membership
import Purelib.Data.Gaussian.Field
import Purelib.Polynomial.Dense.Gaussian.GCD
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box.Taylor
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field

/-!
# Computed direction budgets for the original parameter paths

The same original sampling plan supplies every occurrence cache. A finite
request for each actual packet row computes one common spatial depth.
The fourth-order residual request is paid at that depth before any path
node is produced. The original shared-node path constructor then consumes
that retained plan, with no supplied width or residual certificate.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.List.Minimum.Maximality
  (positiveMinimum positiveMinimum_pos positiveMinimum_le_of_mem)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_pos quarterRadius_nonneg quarterRadius_le_scale)
open Purelib.Geometry.Rational
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Geometry.Rectangle.Partition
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

namespace ParameterPath

variable {overlaps : BranchOverlaps cycle start capSquare}

/-- Every two original dyadic chords have the same ordered affine displacement along each packet row.

Both nonnegative parameter steps have the same square, namely the retained
quarter-radius. Rational square comparison identifies those steps, and the
original affine readbacks transport their equality to the same signed edge.
-/
theorem affine_step_eq (path : ParameterPath overlaps requested)
    (first second : ParameterChord overlaps path.sampling.stage)
    (firstMember : first ∈ path.chords) (secondMember : second ∈ path.chords)
    (index : Fin cycle.edges.length) :
    first.2.affine index - first.1.affine index = second.2.affine index - second.1.affine index := by
  have reverse (left right : Fraction.Rational) : (right - left) ^ 2 = (left - right) ^ 2 := by ring1
  have squares := ((reverse first.1.endpoint.parameter first.2.endpoint.parameter).trans
    (path.displacement first firstMember)).trans
      ((reverse second.1.endpoint.parameter second.2.endpoint.parameter).trans
        (path.displacement second secondMember)).symm
  have firstNonnegative := Arithmetic.sub_nonneg_direct (path.ordered first firstMember)
  have secondNonnegative := Arithmetic.sub_nonneg_direct (path.ordered second secondMember)
  have steps := Fraction.Order.Basic.le_antisymm _ _
    (Arithmetic.le_of_sq_le_sq_direct secondNonnegative squares.le)
    (Arithmetic.le_of_sq_le_sq_direct firstNonnegative squares.symm.le)
  have difference (origin direction : Gaussian.Basic.Canonical) (left right : Fraction.Rational) :
      Affine.line origin direction right - Affine.line origin direction left =
        Gaussian.Cast.Path.ofCoordinate (right - left) * direction := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Affine.line, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.add_re, Gaussian.Basic.add_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im,
        Gaussian.Cast.ofCoordinate_re, Gaussian.Cast.ofCoordinate_im] <;> ring1
  rewrite [first.2.affine_eq, first.1.affine_eq, second.2.affine_eq, second.1.affine_eq,
    Occurrence.point_eq, Occurrence.point_eq, Occurrence.point_eq, Occurrence.point_eq,
    difference, difference, steps]
  rfl

/-- The actual first bounded chord starts at the original retained zero endpoint parameter. -/
theorem first_chord_time (path : ParameterPath overlaps requested) (position : Fin path.chords.length)
    (initial : position.val = 0) : (path.chords[position.val]'position.isLt).1.endpoint.parameter = 0 := by
  have firstTime {word : List (ParameterChord overlaps path.sampling.stage)}
      {first last : ParameterPoint overlaps path.sampling.stage}
      (connected : PathEndpoints Prod.fst Prod.snd word first last)
      (position : Fin word.length) (initial : position.val = 0) :
      (word[position.val]'position.isLt).1.endpoint.parameter = first.endpoint.parameter := by
    cases connected with
    | nil point => exact False.elim (Nat.not_lt_zero position.val position.isLt)
    | cons tail =>
        rcases position with ⟨value, bounded⟩
        cases initial
        rfl
  exact (firstTime path.endpoints position initial).trans path.first_time

/-- Ordered original chords keep the earlier target parameter below the later source parameter.

The actual complete chord word supplies the intervening path and its
endpoint incidence. Every retained chord is ordered in its own parameter,
so their finite composition preserves that scalar order.
-/
theorem parameter_end_le_start (path : ParameterPath overlaps requested)
    (first last : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ first :: (between ++ last :: after)) :
    first.2.endpoint.parameter ≤ last.1.endpoint.parameter := by
  have connected := path.endpoints
  rewrite [word] at connected
  obtain ⟨_start, _prefix, tail⟩ := connected.split_append
  obtain ⟨middle, intervening, remaining⟩ := tail.cons_tail.split_append
  have ordered := intervening.relates (fun left right => left.endpoint.parameter ≤ right.endpoint.parameter)
    (fun _ => Basic.le_refl _) (fun _ _ _ first last => first.trans last) (by
      intro chord member
      apply path.ordered chord
      rewrite [word]
      exact List.Membership.mem_append.mpr (Or.inr (.tail _
        (List.Membership.mem_append.mpr (Or.inl member)))))
  exact ordered.trans_eq (congrArg (fun point : ParameterPoint overlaps path.sampling.stage =>
    point.endpoint.parameter) remaining.cons_start)

/-- A following original chord supplies one full dyadic gap from an earlier interval to the unit target.

The later chord's source follows every point of the earlier interval.
Its original nonnegative parameter step has the retained squared width,
and its target remains at most one.
-/
theorem parameter_gap_to_target (path : ParameterPath overlaps requested)
    (first later : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ first :: (between ++ later :: after))
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    quarterRadius 1 path.sampling.depth ≤ (1 - first.parameter time) ^ 2 := by
  have firstMember : first ∈ path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.head _))
  have laterMember : later ∈ path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.tail _
      (List.Membership.mem_append.mpr (Or.inr (.head _)))))
  have beforeLater := (path.parameter_between first firstMember unit).2.trans
    (path.parameter_end_le_start first later before between after word)
  have gap := Arithmetic.sub_le_sub_direct later.2.endpoint.inside.2 beforeLater
  have squared := Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct (path.ordered later laterMember)) gap 2
  exact (path.displacement later laterMember).symm.trans_le
    ((show (later.1.endpoint.parameter - later.2.endpoint.parameter) ^ 2 =
      (later.2.endpoint.parameter - later.1.endpoint.parameter) ^ 2 by ring1).trans_le squared)

/-- A preceding original chord supplies one full dyadic gap from zero to a later interval.

The original nonnegative chord step lies between zero and every later
interval reading. Its exact retained squared width therefore bounds that
reading's squared distance from the unit source.
-/
theorem parameter_gap_from_source (path : ParameterPath overlaps requested)
    (earlier last : ParameterChord overlaps path.sampling.stage)
    (before between after : List (ParameterChord overlaps path.sampling.stage))
    (word : path.chords = before ++ earlier :: (between ++ last :: after))
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    quarterRadius 1 path.sampling.depth ≤ (last.parameter time) ^ 2 := by
  have earlierMember : earlier ∈ path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.head _))
  have lastMember : last ∈ path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.tail _
      (List.Membership.mem_append.mpr (Or.inr (.head _)))))
  have afterEarlier := (path.parameter_end_le_start earlier last before between after word).trans
    (path.parameter_between last lastMember unit).1
  have gap := (Arithmetic.sub_le_sub_direct afterEarlier earlier.1.endpoint.inside.1).trans_eq
    (show last.parameter time - 0 = last.parameter time by ring1)
  have squared := Arithmetic.pow_le_pow_direct
    (Arithmetic.sub_nonneg_direct (path.ordered earlier earlierMember)) gap 2
  exact (path.displacement earlier earlierMember).symm.trans_le
    ((show (earlier.1.endpoint.parameter - earlier.2.endpoint.parameter) ^ 2 =
      (earlier.2.endpoint.parameter - earlier.1.endpoint.parameter) ^ 2 by ring1).trans_le squared)

/-- A bounded chord with an original successor stays a full dyadic parameter gap from the unit target.

The retained index determines its immediately following original chord.
Splitting the same cached word at those two indices supplies the complete
path decomposition internally.
-/
theorem parameter_gap_to_target_index (path : ParameterPath overlaps requested) (position : Fin path.chords.length)
    (following : position.val + 1 < path.chords.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    quarterRadius 1 path.sampling.depth ≤ ((1 - (path.chords[position.val]'position.isLt).parameter time) ^ 2) := by
  let later : Fin path.chords.length := ⟨position.val + 1, following⟩
  have word := (List.take_append_drop position.val path.chords).symm
  rewrite [List.drop_eq_getElem_cons position.isLt, List.drop_eq_getElem_cons later.isLt] at word
  exact path.parameter_gap_to_target _ _ (path.chords.take position.val) [] _ word unit

/-- A positive bounded chord index stays a full dyadic parameter gap from the original zero source.

Its immediately preceding original chord and both exact cached indices
determine the path decomposition. No earlier-chord witness or replacement
word is required from the caller.
-/
theorem parameter_gap_from_source_index (path : ParameterPath overlaps requested) (position : Fin path.chords.length)
    (preceding : 0 < position.val)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    quarterRadius 1 path.sampling.depth ≤ ((path.chords[position.val]'position.isLt).parameter time) ^ 2 := by
  let earlier : Fin path.chords.length :=
    ⟨position.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le position.val 1) position.isLt⟩
  have step : earlier.val + 1 = position.val := Nat.sub_add_cancel preceding
  have word := (List.take_append_drop earlier.val path.chords).symm
  rewrite [List.drop_eq_getElem_cons earlier.isLt, step, List.drop_eq_getElem_cons position.isLt] at word
  exact path.parameter_gap_from_source _ _ (path.chords.take earlier.val) [] _ word unit

end ParameterPath

namespace ParameterSampling

variable {overlaps : BranchOverlaps cycle start capSquare}

set_option genInjectivity false in
/-- One actual row's retained unit remainder coefficient, positive spatial target and complete finite search receipt.

The target uses the original source derivative margin and signed edge
quadrance, divided by the same cached power multiplier and coefficient.
The factor thirty-two reserves a strict direction comparison allowance.
-/
structure DirectionRequest (sampling : ParameterSampling overlaps requested) (index : Fin cycle.edges.length) :
    Type where
  /-- The retained unit remainder coefficient for the row. -/
  coefficientData : {value : Fraction.Rational // value = overlaps.remainderBound index 1 1}
  /-- The retained positive squared affine edge length for the row. -/
  directionData : {value : Fraction.Rational // value =
    Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
      (boundary.occurrence (cycle.source index).position).key.1) ∧ 0 < value}
  /-- The retained positive spatial target paying the direction allowance. -/
  targetData : {value : Fraction.Rational // value =
    ((overlaps.cap.neighborhoods.separation higher).margin * directionData.val /
      (sampling.lipschitz * coefficientData.val)) / 32}
  /-- The retained finite search selection paying the spatial target. -/
  selection : Search.Selection 1 sampling.depth targetData.val

namespace DirectionPreparation

/-- The ordered squared affine steps read from the same retained original row requests. -/
@[expose] def stepReadings {sampling : ParameterSampling overlaps requested}
    (entries : DependentVector sampling.DirectionRequest) : List Fraction.Rational :=
  List.ofFn fun index : Fin cycle.edges.length => (entries.get index).directionData.val

/-- The width allowance keeping the outgoing row near its predecessor's retained incoming sheet box.

The same incoming endpoint supplies the strict-box clearance. The actual
cyclic successor's original positional preparation supplies its cached
movement scale and derivative margin. Both terms reserve a fixed part of
the clearance for complete chord movement and seam retargeting.
-/
def seamTarget (sampling : ParameterSampling overlaps requested) (endpoints : ParameterSeams.EndpointBanks overlaps)
    (index : Fin cycle.edges.length) : Fraction.Rational :=
  let clearance := (endpoints.interiors.get index).clearance
  let outgoing := sampling.get (cycle.source (overlaps.next index)).position
  min (clearance / 64) (clearance * outgoing.margin / (1024 * (outgoing.scale + 1)))

/-- Every retained incoming clearance and original outgoing movement record give a positive width allowance. -/
theorem seamTarget_positive (sampling : ParameterSampling overlaps requested)
    (endpoints : ParameterSeams.EndpointBanks overlaps) (index : Fin cycle.edges.length) :
    0 < seamTarget sampling endpoints index := by
  let outgoing := sampling.get (cycle.source (overlaps.next index)).position
  have marginPositive : 0 < outgoing.margin := by
    rewrite [outgoing.margin_eq]
    exact (boundary.occurrence (cycle.source (overlaps.next index)).position).derivativeMargin_positive
  have scaleNonneg : 0 ≤ outgoing.scale := by
    rewrite [outgoing.scale_eq]
    exact (boundary.occurrence (cycle.source (overlaps.next index)).position).movementScale_nonneg
  have scaleLarge : 1 ≤ outgoing.scale + 1 :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct scaleNonneg (Basic.le_refl _))
  have scalePositive : 0 < outgoing.scale + 1 :=
    (show (0 : Fraction.Rational) < 1 by decide).trans_le scaleLarge
  exact Basic.lt_min
    (Fraction.Order.Field.div_pos_direct (endpoints.interiors.get index).clearance_positive
      (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)))
    (Fraction.Order.Field.div_pos_direct
      (Arithmetic.mul_pos_direct (endpoints.interiors.get index).clearance_positive marginPositive)
      (Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 1024) (by decide))
        scalePositive))

/-- The ordered common-step width targets read the original retained row coefficients.

Every row uses the same positive affine step floor and cap multiplier.
The factor thirty-two retains the original quadratic-error allowance.
-/
@[expose] def stepTargets (sampling : ParameterSampling overlaps requested)
    (entries : DependentVector sampling.DirectionRequest) (endpoints : ParameterSeams.EndpointBanks overlaps)
    (step : Fraction.Rational) : List Fraction.Rational :=
  let numerator := (overlaps.cap.neighborhoods.separation higher).margin * step
  let lipschitz := sampling.lipschitz
  List.ofFn fun index : Fin cycle.edges.length =>
    min ((numerator / (lipschitz * (entries.get index).coefficientData.val)) / 32) (seamTarget sampling endpoints index)

set_option genInjectivity false in
/-- A common affine-step floor, its complete width-target word and one retained finite spatial request.

Both scalar words read the original row entries. Their exact minima are
retained before the shared request is selected, so later depth and error
payments consume these same cached numerical values.
-/
structure StepRequest (sampling : ParameterSampling overlaps requested)
    (entries : DependentVector sampling.DirectionRequest) (endpoints : ParameterSeams.EndpointBanks overlaps) :
    Type where
  /-- The retained word of squared affine steps read from the row requests. -/
  stepsData : {values : List Fraction.Rational // values = stepReadings entries}
  /-- The retained positive minimum across the affine step word. -/
  stepData : {value : Fraction.Rational // value = positiveMinimum stepsData.val}
  /-- The retained word of common-step width targets across all rows. -/
  targetsData : {values : List Fraction.Rational // values = stepTargets sampling entries endpoints stepData.val}
  /-- The retained positive minimum across the common-step target word. -/
  targetData : {value : Fraction.Rational // value = positiveMinimum targetsData.val}
  /-- The retained finite spatial selection paying the common-step target. -/
  selectionData : Search.Selection 1 sampling.depth targetData.val

namespace StepRequest

variable {sampling : ParameterSampling overlaps requested} {entries : DependentVector sampling.DirectionRequest}
  {endpoints : ParameterSeams.EndpointBanks overlaps}

/-- Read the same stored minimum of the original squared affine steps. -/
@[expose] def step (request : StepRequest sampling entries endpoints) : Fraction.Rational := request.stepData.val

/-- The common step is the exact finite minimum of the original retained row readings. -/
theorem step_eq (request : StepRequest sampling entries endpoints) :
    request.step = positiveMinimum (stepReadings entries) :=
  request.stepData.property.trans (congrArg positiveMinimum request.stepsData.property)

/-- The stored common affine step is positive, including the empty-word convention. -/
theorem step_positive (request : StepRequest sampling entries endpoints) : 0 < request.step := by
  rewrite [request.step_eq]
  apply positiveMinimum_pos
  intro value member
  obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
  exact same ▸ (entries.get index).directionData.property.2

/-- The common affine step is no larger than any original retained row's squared step. -/
theorem step_le (request : StepRequest sampling entries endpoints) (index : Fin cycle.edges.length) :
    request.step ≤ (entries.get index).directionData.val := by
  rewrite [request.step_eq]
  exact positiveMinimum_le_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)

/-- Read the same retained minimum of the complete common-step target word. -/
@[expose] def target (request : StepRequest sampling entries endpoints) : Fraction.Rational := request.targetData.val

/-- The common target is the exact finite minimum of the same retained target readings. -/
theorem target_eq (request : StepRequest sampling entries endpoints) :
    request.target = positiveMinimum (stepTargets sampling entries endpoints request.step) :=
  request.targetData.property.trans (congrArg positiveMinimum request.targetsData.property)

/-- Every row's same coefficient is paid by the retained common-step target. -/
theorem target_le (request : StepRequest sampling entries endpoints) (index : Fin cycle.edges.length) :
    request.target ≤ ((overlaps.cap.neighborhoods.separation higher).margin * request.step /
      (sampling.lipschitz * (entries.get index).coefficientData.val)) / 32 := by
  rewrite [request.target_eq]
  exact (positiveMinimum_le_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)).trans (Basic.min_le_left _ _)

/-- The same common target pays each predecessor's incoming clearance and its successor's movement allowance. -/
theorem target_le_seamTarget (request : StepRequest sampling entries endpoints) (index : Fin cycle.edges.length) :
    request.target ≤ seamTarget sampling endpoints index := by
  rewrite [request.target_eq]
  exact (positiveMinimum_le_of_mem (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)).trans (Basic.min_le_right _ _)

/-- Read the actual finite selection computed after retaining both common minima. -/
@[expose] def selection (request : StepRequest sampling entries endpoints) :
    Search.Selection 1 sampling.depth request.target :=
  request.selectionData

/-- Read the returned stage of the same stored common-step selection. -/
@[expose] def stage (request : StepRequest sampling entries endpoints) : Nat := request.selection.stage

/-- Construct the two common scalar summaries and their single finite request from the same retained entries. -/
def ofEntries (sampling : ParameterSampling overlaps requested) (entries : DependentVector sampling.DirectionRequest)
    (endpoints : ParameterSeams.EndpointBanks overlaps) :
    StepRequest sampling entries endpoints := by
  let steps := stepReadings entries
  have stepsPositive : ∀ value ∈ steps, 0 < value := by
    intro value member
    obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
    exact same ▸ (entries.get index).directionData.property.2
  let step := positiveMinimum steps
  have stepPositive : 0 < step := positiveMinimum_pos steps stepsPositive
  let targets := stepTargets sampling entries endpoints step
  have targetsPositive : ∀ value ∈ targets, 0 < value := by
    intro value member
    obtain ⟨index, same⟩ := List.OfFn.Basic.mem_ofFn.mp member
    have coefficientPositive : 0 < (entries.get index).coefficientData.val := by
      rewrite [(entries.get index).coefficientData.property]
      exact overlaps.remainderBound_positive index (by decide)
    exact same ▸ Basic.lt_min
      (Fraction.Order.Field.div_pos_direct
        (Fraction.Order.Field.div_pos_direct
          (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos stepPositive)
          (Arithmetic.mul_pos_direct sampling.lipschitz_positive coefficientPositive))
        (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide)))
      (seamTarget_positive sampling endpoints index)
  let target := positiveMinimum targets
  have targetPositive : 0 < target := positiveMinimum_pos targets targetsPositive
  let request := Search.Selection.build 1 (by decide) sampling.depth target targetPositive
  exact ⟨⟨steps, rfl⟩, ⟨step, rfl⟩, ⟨targets, rfl⟩, ⟨target, rfl⟩, request⟩

end StepRequest

/-- The stored spatial depth pays the original plan, every row receipt and the common-step receipt. -/
@[expose] def DepthBound (sampling : ParameterSampling overlaps requested)
    (entries : DependentVector sampling.DirectionRequest) (endpoints : ParameterSeams.EndpointBanks overlaps)
    (steps : StepRequest sampling entries endpoints) (depth : Nat) : Prop :=
  max (max sampling.depth (entries.maximum (fun _ entry => entry.selection.stage))) steps.stage ≤ depth

/-- The fourth-order residual receipt belongs to the original sampling owner at the retained spatial depth. -/
@[expose] def Residual (sampling : ParameterSampling overlaps requested) (depth : Nat) : Type :=
  Search.Selection 1 (sampling.withDepthFloor depth).stage
    ((quarterRadius 1 (sampling.withDepthFloor depth).depth) ^ 2 / 2)

/-- The retained sampling value is exactly the original plan with its spatial and residual floors paid. -/
@[expose] def SamplingAt (sampling : ParameterSampling overlaps requested) (depth : Nat)
    (residual : Residual sampling depth) : Type 1 :=
  {value : ParameterSampling overlaps requested //
    value = (sampling.withDepthFloor depth).withStageFloor residual.stage}

end DirectionPreparation

set_option genInjectivity false in
/-- Retained endpoint banks, common-step request, and common spatial depth certificate
for a `DirectionPreparation`. -/
structure DirectionPreparation.Spatial (sampling : ParameterSampling overlaps requested)
    (entries : DependentVector sampling.DirectionRequest) : Type 2 where
  /-- The retained endpoint banks along the closed cycle. -/
  endpoints : ParameterSeams.EndpointBanks overlaps
  /-- The retained common-step request built from those endpoint banks. -/
  steps : DirectionPreparation.StepRequest sampling entries endpoints
  /-- The common spatial depth certificate paying all row requests and the common-step request. -/
  depthData : {value : Nat // DirectionPreparation.DepthBound sampling entries endpoints steps value}

set_option genInjectivity false in
/-- All original row requests, their common depth, the paid residual request and the same sampling owner.

The dependent vector retains each computed coefficient and request once.
Its stored depth pays the original plan and every retained request. The
actual residual receipt then raises its stage, with a literal identity to those two original
sampling operations rather than a second point or path representation.
-/
structure DirectionPreparation (sampling : ParameterSampling overlaps requested) : Type 2 where
  /-- The retained per-row direction requests across the closed cycle. -/
  entries : DependentVector sampling.DirectionRequest
  /-- The retained endpoint banks, common-step request and common spatial depth certificate. -/
  spatial : DirectionPreparation.Spatial sampling entries
  /-- The retained fourth-order residual selection at the common spatial depth. -/
  residualData : DirectionPreparation.Residual sampling spatial.depthData.val
  /-- The retained parameter sampling with spatial depth and residual stage raised. -/
  preparedData : DirectionPreparation.SamplingAt sampling spatial.depthData.val residualData
  /-- The retained positive cyclic seam comparison accuracy bounded by the sampling accuracy. -/
  seamAccuracyData : {value : Fraction.Rational // 0 < value ∧ value ≤ preparedData.val.accuracy}

namespace DirectionPreparation

variable {originalSampling : ParameterSampling overlaps requested}

/-- Read the complete original row's retained numerical coefficient, target and successful depth request. -/
@[expose] def entry (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    originalSampling.DirectionRequest index := prepared.entries.get index

/-- Read the original row's same cached unit remainder coefficient. -/
@[expose] def coefficient (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    Fraction.Rational := (prepared.entry index).coefficientData.val

/-- The retained coefficient is exactly the original bound, with its original Taylor and inverse owners. -/
theorem coefficient_eq (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    prepared.coefficient index = overlaps.remainderBound index 1 1 := (prepared.entry index).coefficientData.property

/-- Transporting the complete scalar table constructor preserves its original bounded readings. -/
private theorem coefficientTable_count {count originalCount : Nat} (same : count = originalCount)
    (reading : Fin originalCount → Fraction.Rational) :
    (Eq.ndrec (motive := fun size => (Fin size → Fraction.Rational) → List Fraction.Rational)
      (fun entry : Fin count → Fraction.Rational => List.ofFn entry) same) reading = List.ofFn reading := by
  cases same
  rfl

/-- Bound every original cached row coefficient by one positive retained maximum.

The actual overlap count specializes the complete finite-table callable
before its count identity is transported. Each row reads its retained
coefficient once; one maximum fold and the floor one produce the scalar.
-/
def commonCoefficient (overlaps : BranchOverlaps cycle start capSquare)
    {originalSampling : ParameterSampling overlaps requested} (prepared : originalSampling.DirectionPreparation) :
    {coefficient : Fraction.Rational // 0 < coefficient ∧ 1 ≤ coefficient ∧
      ∀ index, prepared.coefficient index ≤ coefficient} := by
  let collect := fun reading : Fin overlaps.count → Fraction.Rational => List.ofFn reading
  let readings := (Eq.ndrec (motive := fun size => (Fin size → Fraction.Rational) → List Fraction.Rational)
    collect overlaps.count_eq) (fun index => (prepared.entry index).coefficientData.val)
  let largest := Rat.List.Maximum.nonnegativeMaximum readings
  let coefficient := max 1 largest
  have table : readings = List.ofFn prepared.coefficient :=
    coefficientTable_count overlaps.count_eq prepared.coefficient
  refine ⟨coefficient, (show (0 : Fraction.Rational) < 1 by decide).trans_le (Basic.le_max_left _ _),
    Basic.le_max_left _ _, ?_⟩
  intro index
  have member : prepared.coefficient index ∈ readings :=
    Eq.mpr (congrArg (fun values => prepared.coefficient index ∈ values) table)
      (List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  exact (Rat.List.Maximum.le_nonnegativeMaximum_of_mem member).trans (Basic.le_max_right _ _)

/-- Read the same positive target consumed by the original row's bounded spatial search. -/
@[expose] def target (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    Fraction.Rational := (prepared.entry index).targetData.val

/-- The original target uses the same retained row coefficient and cached cap multiplier. -/
theorem target_eq (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    prepared.target index =
      ((overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
          (boundary.occurrence (cycle.source index).position).key.1) /
            (originalSampling.lipschitz * prepared.coefficient index)) / 32 :=
  (prepared.entry index).targetData.property.trans
    (congrArg (fun value => ((overlaps.cap.neighborhoods.separation higher).margin * value /
      (originalSampling.lipschitz * prepared.coefficient index)) / 32)
        (prepared.entry index).directionData.property.1)

/-- Read the complete same successful search receipt for an original packet row. -/
@[expose] def request (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    Search.Selection 1 originalSampling.depth (prepared.target index) := (prepared.entry index).selection

/-- Read the stored common depth without repeating any row request or maximum fold. -/
@[expose] def depth (prepared : originalSampling.DirectionPreparation) : Nat := prepared.spatial.depthData.val

/-- The common depth pays the original plan, all actual row stages and the common-step request. -/
theorem depth_ge (prepared : originalSampling.DirectionPreparation) :
    max (max originalSampling.depth (prepared.entries.maximum (fun _ entry => entry.selection.stage)))
      prepared.spatial.steps.stage ≤ prepared.depth := prepared.spatial.depthData.property

/-- Every original sampling depth is preserved by the computed spatial preparation. -/
theorem original_depth_le (prepared : originalSampling.DirectionPreparation) :
    originalSampling.depth ≤ prepared.depth :=
  ((Nat.Order.le_max_left _ _).trans (Nat.Order.le_max_left _ _)).trans prepared.depth_ge

/-- Every retained row's spatial request is paid by the same stored common depth. -/
theorem request_depth_le (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    (prepared.request index).stage ≤ prepared.depth :=
  (((prepared.entries.get_le_maximum (fun _ entry => entry.selection.stage) index).trans
    (Nat.Order.le_max_right _ _)).trans (Nat.Order.le_max_left _ _)).trans prepared.depth_ge

/-- Read the original endpoint banks and incoming interior prefixes retained before spatial depth selection. -/
@[expose] def endpoints (prepared : originalSampling.DirectionPreparation) : ParameterSeams.EndpointBanks overlaps :=
  prepared.spatial.endpoints

/-- Read the retained common-step summaries and their single finite request. -/
@[expose] def steps (prepared : originalSampling.DirectionPreparation) :
    StepRequest originalSampling prepared.entries prepared.endpoints := prepared.spatial.steps

/-- Read the same positive common squared affine step used by every row's stronger width payment. -/
@[expose] def stepBound (prepared : originalSampling.DirectionPreparation) : Fraction.Rational := prepared.steps.step

/-- The retained common affine-step floor is positive. -/
theorem stepBound_positive (prepared : originalSampling.DirectionPreparation) : 0 < prepared.stepBound :=
  prepared.steps.step_positive

/-- The same common step floor is bounded by every original row's squared affine direction. -/
theorem stepBound_le (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    prepared.stepBound ≤ Gaussian.Norm.Basic.normSq
      ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1) :=
  (prepared.steps.step_le index).trans_eq (prepared.entry index).directionData.property.1

/-- The original prepared depth also pays its one retained common-step request. -/
theorem steps_stage_le (prepared : originalSampling.DirectionPreparation) : prepared.steps.stage ≤ prepared.depth :=
  (Nat.Order.le_max_right _ _).trans prepared.depth_ge

/-- Read the complete fourth-order residual receipt computed after the shared spatial depth. -/
@[expose] def residual (prepared : originalSampling.DirectionPreparation) :
    Residual originalSampling prepared.depth := prepared.residualData

/-- Read the same original sampling owner with only its paid common depth and stage raised. -/
@[expose] def sampling (prepared : originalSampling.DirectionPreparation) : ParameterSampling overlaps requested :=
  prepared.preparedData.val

/-- The computed plan is exactly the original two floor operations driven by its retained receipts. -/
theorem sampling_eq (prepared : originalSampling.DirectionPreparation) :
    prepared.sampling = (originalSampling.withDepthFloor prepared.depth).withStageFloor prepared.residual.stage :=
  prepared.preparedData.property

/-- Read the independently retained cyclic comparison accuracy from the actual prepared owner. -/
@[expose] def seamAccuracy (prepared : originalSampling.DirectionPreparation) : Fraction.Rational :=
  prepared.seamAccuracyData.val

/-- The retained cyclic comparison request is strictly positive. -/
theorem seamAccuracy_positive (prepared : originalSampling.DirectionPreparation) : 0 < prepared.seamAccuracy :=
  prepared.seamAccuracyData.property.1

/-- The cyclic comparison request also pays the actual prepared sampling owner's positional accuracy. -/
theorem seamAccuracy_le (prepared : originalSampling.DirectionPreparation) :
    prepared.seamAccuracy ≤ prepared.sampling.accuracy := prepared.seamAccuracyData.property.2

/-- Refine only the cyclic comparison request while retaining all original spatial and residual preparations.

The minimum reads the actual stored seam accuracy. The complete occurrence
requests, common depth, residual receipt and prepared sampling value are
reused directly; no numerical data are rebuilt from a type index.
-/
def withSeamAccuracy (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) : originalSampling.DirectionPreparation :=
  ⟨prepared.entries, prepared.spatial, prepared.residualData, prepared.preparedData,
    ⟨min prepared.seamAccuracy requested, Basic.lt_min prepared.seamAccuracy_positive positive,
      (Basic.min_le_left _ _).trans prepared.seamAccuracy_le⟩⟩

/-- Refining seam accuracy preserves each complete coefficient, target and row search receipt. -/
theorem withSeamAccuracy_entry (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) (index : Fin cycle.edges.length) :
    (prepared.withSeamAccuracy requested positive).entry index = prepared.entry index := by rfl

/-- Refining seam accuracy preserves the stored common spatial depth. -/
theorem withSeamAccuracy_depth (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) : (prepared.withSeamAccuracy requested positive).depth = prepared.depth := by rfl

/-- Refining seam accuracy preserves the complete original fourth-order residual receipt. -/
theorem withSeamAccuracy_residual (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) : HEq (prepared.withSeamAccuracy requested positive).residual prepared.residual := by rfl

/-- Refining seam accuracy preserves the actual complete prepared sampling value. -/
theorem withSeamAccuracy_sampling (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) : (prepared.withSeamAccuracy requested positive).sampling = prepared.sampling := by rfl

/-- The refined seam request is exactly the minimum of the retained accuracy and supplied positive request. -/
theorem withSeamAccuracy_accuracy (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) :
    (prepared.withSeamAccuracy requested positive).seamAccuracy = min prepared.seamAccuracy requested := by rfl

/-- The refined seam accuracy pays the supplied positive request. -/
theorem withSeamAccuracy_le (prepared : originalSampling.DirectionPreparation) (requested : Fraction.Rational)
    (positive : 0 < requested) : (prepared.withSeamAccuracy requested positive).seamAccuracy ≤ requested :=
  Basic.min_le_right _ _

/-- Pay fourth-order cyclic comparison accuracy at the retained spatial depth before producing any points.

The squared dyadic width is computed once from the stored depth. Refining
the same preparation keeps every original request and cached sampling value,
including any finer seam accuracy already retained.
-/
def refineSeams (prepared : originalSampling.DirectionPreparation) : originalSampling.DirectionPreparation :=
  let width := quarterRadius 1 prepared.depth
  prepared.withSeamAccuracy (width ^ 2)
    (Arithmetic.pow_pos_direct (quarterRadius_pos (show (0 : Fraction.Rational) < 1 by decide) _) _)

/-- Fourth-order seam refinement preserves each complete coefficient, target and row search receipt. -/
theorem refineSeams_entry (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    prepared.refineSeams.entry index = prepared.entry index := by rfl

/-- Fourth-order seam refinement preserves the stored common spatial depth. -/
theorem refineSeams_depth (prepared : originalSampling.DirectionPreparation) :
    prepared.refineSeams.depth = prepared.depth := by rfl

/-- Refining the seam request keeps the same stored common affine-step floor. -/
theorem refineSeams_stepBound (prepared : originalSampling.DirectionPreparation) :
    prepared.refineSeams.stepBound = prepared.stepBound := by rfl

/-- Fourth-order seam refinement reuses both complete endpoint banks and all incoming interior prefixes. -/
theorem refineSeams_endpoints (prepared : originalSampling.DirectionPreparation) :
    prepared.refineSeams.endpoints = prepared.endpoints := by rfl

/-- Fourth-order seam refinement preserves the actual complete prepared sampling value. -/
theorem refineSeams_sampling (prepared : originalSampling.DirectionPreparation) :
    prepared.refineSeams.sampling = prepared.sampling := by rfl

/-- The refined cyclic comparison accuracy is bounded by the retained squared dyadic width. -/
theorem refineSeams_accuracy_le (prepared : originalSampling.DirectionPreparation) :
    prepared.refineSeams.seamAccuracy ≤ (quarterRadius 1 prepared.depth) ^ 2 :=
  Basic.min_le_right _ _

/-- The final retained sampling depth is exactly the already stored common spatial depth. -/
theorem sampling_depth (prepared : originalSampling.DirectionPreparation) :
    prepared.sampling.depth = prepared.depth :=
  (congrArg ParameterSampling.depth prepared.sampling_eq).trans
    ((ParameterSampling.withStageFloor_depth _ _).trans
      (Nat.le_antisymm (Nat.Order.max_le (Nat.le_refl _) prepared.original_depth_le)
        (Nat.Order.le_max_left _ _)))

/-- The final retained sampling stage pays the same computed fourth-order residual receipt. -/
theorem residual_stage_le (prepared : originalSampling.DirectionPreparation) :
    prepared.residual.stage ≤ prepared.sampling.stage :=
  ((originalSampling.withDepthFloor prepared.depth).withStageFloor_ge prepared.residual.stage).trans_eq
    (congrArg ParameterSampling.stage prepared.sampling_eq).symm

/-- The prepared plan keeps the entire original power polynomial. -/
theorem sampling_powerPolynomial (prepared : originalSampling.DirectionPreparation) :
    prepared.sampling.powerPolynomial = originalSampling.powerPolynomial :=
  (congrArg ParameterSampling.powerPolynomial prepared.sampling_eq).trans rfl

/-- The prepared plan keeps the identical cached cap power multiplier. -/
theorem sampling_lipschitz (prepared : originalSampling.DirectionPreparation) :
    prepared.sampling.lipschitz = originalSampling.lipschitz :=
  (congrArg ParameterSampling.lipschitz prepared.sampling_eq).trans rfl

/-- The prepared plan keeps the original clipped approximation request. -/
theorem sampling_accuracy (prepared : originalSampling.DirectionPreparation) :
    prepared.sampling.accuracy = originalSampling.accuracy :=
  (congrArg ParameterSampling.accuracy prepared.sampling_eq).trans rfl

/-- The prepared plan keeps each complete original positional request and its selected witnesses. -/
theorem sampling_get (prepared : originalSampling.DirectionPreparation) (position : Fin boundary.keys.length) :
    HEq (prepared.sampling.get position) (originalSampling.get position) := by
  rewrite [prepared.sampling_eq]
  rfl

/-- The original tuple constructor reads its supplied scalar seam accuracy.

All preceding dependent fields remain abstract values. The scalar
projection therefore needs no reduction of a computed depth, residual
request or sampling preparation.
-/
private theorem seamAccuracy_atFields
    (entries : DependentVector originalSampling.DirectionRequest)
    (endpoints : ParameterSeams.EndpointBanks overlaps)
    (steps : StepRequest originalSampling entries endpoints)
    (depth : Nat) (depthPaid : DepthBound originalSampling entries endpoints steps depth)
    (residual : Residual originalSampling depth)
    (sampling : SamplingAt originalSampling depth residual)
    (accuracy : Fraction.Rational) (positive : 0 < accuracy) (bounded : accuracy ≤ sampling.val.accuracy) :
    seamAccuracy (⟨entries, ⟨endpoints, steps, depth, depthPaid⟩, residual, sampling,
      ⟨accuracy, positive, bounded⟩⟩ : originalSampling.DirectionPreparation) = accuracy := by
  rfl

/-- Raise the common spatial depth and repay its fourth-order residual using the same retained direction data.

The complete row vector, endpoint banks and common-step request are reused
directly. Only the depth and residual receipt change; the original sampling
caches and independently retained seam accuracy remain the same values.
-/
def withDepthFloor (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    originalSampling.DirectionPreparation := by
  let depth := max floor prepared.depth
  let spatial := ParameterSampling.withDepthFloor originalSampling depth
  let residual := spatial.interpolationRequest
  let sampling := spatial.withStageFloor residual.stage
  have depthPaid : DepthBound originalSampling prepared.entries prepared.endpoints prepared.steps depth :=
    (depth_ge prepared).trans (Nat.Order.le_max_right _ _)
  have accuracyEq : sampling.accuracy = prepared.sampling.accuracy :=
    (ParameterSampling.withStageFloor_accuracy spatial residual.stage).trans
      ((ParameterSampling.withDepthFloor_accuracy originalSampling depth).trans prepared.sampling_accuracy.symm)
  exact ⟨prepared.entries, ⟨prepared.endpoints, prepared.steps, depth, depthPaid⟩, residual, ⟨sampling, rfl⟩,
    ⟨prepared.seamAccuracy, prepared.seamAccuracy_positive,
      prepared.seamAccuracy_le.trans_eq accuracyEq.symm⟩⟩

/-- Raising the depth retains the complete original dependent row vector. -/
theorem withDepthFloor_entries (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).entries = prepared.entries := by rfl

/-- Raising the depth retains each complete original coefficient, target and row receipt. -/
theorem withDepthFloor_entry (prepared : originalSampling.DirectionPreparation) (floor : Nat)
    (index : Fin cycle.edges.length) :
    (withDepthFloor prepared floor).entry index = prepared.entry index :=
  congrArg (fun entries : DependentVector originalSampling.DirectionRequest => entries.get index)
    (withDepthFloor_entries prepared floor)

/-- Raising the depth retains the original cached row coefficient. -/
theorem withDepthFloor_coefficient (prepared : originalSampling.DirectionPreparation) (floor : Nat)
    (index : Fin cycle.edges.length) :
    (withDepthFloor prepared floor).coefficient index = prepared.coefficient index :=
  congrArg (fun entry : originalSampling.DirectionRequest index => entry.coefficientData.val)
    (withDepthFloor_entry prepared floor index)

/-- Raising the depth retains the original positive row target. -/
theorem withDepthFloor_target (prepared : originalSampling.DirectionPreparation) (floor : Nat)
    (index : Fin cycle.edges.length) :
    (withDepthFloor prepared floor).target index = prepared.target index :=
  congrArg (fun entry : originalSampling.DirectionRequest index => entry.targetData.val)
    (withDepthFloor_entry prepared floor index)

/-- Raising the depth reuses both complete endpoint banks and all incoming interior prefixes. -/
theorem withDepthFloor_endpoints (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).endpoints = prepared.endpoints := by rfl

/-- Raising the depth reuses the complete original common-step preparation. -/
theorem withDepthFloor_steps (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    HEq (withDepthFloor prepared floor).steps prepared.steps := by
  rcases prepared with ⟨entries, ⟨endpoints, steps, depth⟩, residual, sampling, accuracy⟩
  rfl

/-- Raising the depth keeps the same stored positive common affine-step floor. -/
theorem withDepthFloor_stepBound (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).stepBound = prepared.stepBound :=
  ((withDepthFloor prepared floor).steps.step_eq).trans
    ((congrArg (fun entries : DependentVector originalSampling.DirectionRequest =>
      positiveMinimum (stepReadings entries)) (withDepthFloor_entries prepared floor)).trans
        prepared.steps.step_eq.symm)

/-- The refined spatial depth is exactly the maximum of the supplied floor and retained depth. -/
theorem withDepthFloor_depth (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).depth = max floor prepared.depth := by rfl

/-- The refined spatial depth pays the supplied floor. -/
theorem withDepthFloor_ge (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    floor ≤ (withDepthFloor prepared floor).depth :=
  (Nat.Order.le_max_left _ _).trans_eq (withDepthFloor_depth prepared floor).symm

/-- The refined spatial depth continues to pay the original retained depth. -/
theorem withDepthFloor_depth_ge (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    prepared.depth ≤ (withDepthFloor prepared floor).depth :=
  (Nat.Order.le_max_right _ _).trans_eq (withDepthFloor_depth prepared floor).symm

/-- The refined residual stage is read from the actual interpolation request computed at the new depth. -/
theorem withDepthFloor_residual_stage (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).residual.stage =
      (ParameterSampling.withDepthFloor originalSampling (max floor prepared.depth)).interpolationRequest.stage := by
  rfl

/-- The refined sampling value uses the original depth and stage floor operations with its new receipt. -/
theorem withDepthFloor_sampling (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).sampling =
      (ParameterSampling.withDepthFloor originalSampling (max floor prepared.depth)).withStageFloor
        (withDepthFloor prepared floor).residual.stage :=
  (sampling_eq (withDepthFloor prepared floor)).trans
    (congrArg (fun depth : Nat => (ParameterSampling.withDepthFloor originalSampling depth).withStageFloor
      (withDepthFloor prepared floor).residual.stage) (withDepthFloor_depth prepared floor))

/-- Raising the spatial depth preserves the exact independently retained seam accuracy. -/
theorem withDepthFloor_seamAccuracy (prepared : originalSampling.DirectionPreparation) (floor : Nat) :
    (withDepthFloor prepared floor).seamAccuracy = prepared.seamAccuracy := by
  let depth := max floor prepared.depth
  let spatial := ParameterSampling.withDepthFloor originalSampling depth
  let residual := spatial.interpolationRequest
  let sampling := spatial.withStageFloor residual.stage
  have depthPaid : DepthBound originalSampling prepared.entries prepared.endpoints prepared.steps depth :=
    (depth_ge prepared).trans (Nat.Order.le_max_right _ _)
  have accuracyEq : sampling.accuracy = prepared.sampling.accuracy :=
    (ParameterSampling.withStageFloor_accuracy spatial residual.stage).trans
      ((ParameterSampling.withDepthFloor_accuracy originalSampling depth).trans prepared.sampling_accuracy.symm)
  exact seamAccuracy_atFields prepared.entries prepared.endpoints prepared.steps depth depthPaid residual
    ⟨sampling, rfl⟩ prepared.seamAccuracy prepared.seamAccuracy_positive
    (prepared.seamAccuracy_le.trans_eq accuracyEq.symm)

/-- The computed shared depth pays thirty-two times every later squared width against its own direction threshold.

The original row receipt pays its stored target. The common maximum and
quarter-radius monotonicity preserve that payment, and the target's exact
readback recovers the same cached coefficient in the direction threshold.
-/
theorem width_paid (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length)
    {later : Nat} (afterDepth : prepared.depth ≤ later) :
    32 * quarterRadius 1 later <
      (overlaps.cap.neighborhoods.separation higher).margin *
        Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
          (boundary.occurrence (cycle.source index).position).key.1) /
            (originalSampling.lipschitz * overlaps.remainderBound index 1 1) := by
  have paid := (prepared.request index).later_accurate ((prepared.request_depth_le index).trans afterDepth)
  rewrite [prepared.target_eq index, prepared.coefficient_eq index] at paid
  exact (Fraction.Field.mul_comm _ _).trans_lt
    ((Fraction.Order.Field.lt_div_iff_pos
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))).mp paid)

/-- The same common affine-step floor pays every original row coefficient at all later widths.

The retained common request uses the minimum of the actual row target
word. Its selected stage enters the final shared depth before the
fourth-order residual is prepared, while every original row request and
coefficient remains retained.
-/
theorem width_paid_common (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length)
    {later : Nat} (afterDepth : prepared.depth ≤ later) :
    32 * quarterRadius 1 later <
      (overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
        (originalSampling.lipschitz * overlaps.remainderBound index 1 1) := by
  have selected := prepared.steps.selection.later_accurate (prepared.steps_stage_le.trans afterDepth)
  have bound := prepared.steps.target_le index
  have coefficientEq := congrArg (fun coefficient : Fraction.Rational =>
    ((overlaps.cap.neighborhoods.separation higher).margin * prepared.stepBound /
      (originalSampling.lipschitz * coefficient)) / 32) (prepared.entry index).1.property
  have paid := selected.trans_le (bound.trans_eq coefficientEq)
  exact (Fraction.Field.mul_comm _ _).trans_lt
    ((Fraction.Order.Field.lt_div_iff_pos
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))).mp paid)

/-- Every later width pays the same predecessor's cached incoming source-box clearance. -/
theorem width_paid_clearance (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length)
    {later : Nat} (afterDepth : prepared.depth ≤ later) :
    quarterRadius 1 later < (prepared.endpoints.interiors.get index).clearance / 64 :=
  (prepared.steps.selection.later_accurate (prepared.steps_stage_le.trans afterDepth)).trans_le
    ((prepared.steps.target_le_seamTarget index).trans (Basic.min_le_left _ _))

/-- Every later width pays complete movement along the actual outgoing row using its original cached factors. -/
theorem width_paid_movement (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length)
    {later : Nat} (afterDepth : prepared.depth ≤ later) :
    quarterRadius 1 later < (prepared.endpoints.interiors.get index).clearance *
      (originalSampling.get (cycle.source (overlaps.next index)).position).margin /
        (1024 * ((originalSampling.get (cycle.source (overlaps.next index)).position).scale + 1)) :=
  (prepared.steps.selection.later_accurate (prepared.steps_stage_le.trans afterDepth)).trans_le
    ((prepared.steps.target_le_seamTarget index).trans (Basic.min_le_right _ _))

/-- Every two later samples pay the fourth-order interpolation residual at the final stored spatial depth. -/
theorem residual_paid (prepared : originalSampling.DirectionPreparation) {firstStage secondStage : Nat}
    (firstLater : prepared.sampling.stage ≤ firstStage) (secondLater : prepared.sampling.stage ≤ secondStage) :
    quarterRadius 1 firstStage + quarterRadius 1 secondStage < (quarterRadius 1 prepared.sampling.depth) ^ 2 := by
  have paid := (originalSampling.withDepthFloor prepared.depth).interpolationRequest_paid prepared.residual
    (prepared.residual_stage_le.trans firstLater) (prepared.residual_stage_le.trans secondLater)
  exact paid.trans_eq (congrArg (fun value => (quarterRadius 1 value) ^ 2)
    ((congrArg ParameterSampling.depth prepared.sampling_eq).trans
      (ParameterSampling.withStageFloor_depth _ _)).symm)

/-- Construct the original shared-node path once from the same already paid depth and residual plan.

The original path constructor prepares each endpoint program bank once,
raises only the seam sample floor and shares every interior observation
between its two adjacent chords. No coarse path is produced first.
-/
def path (prepared : originalSampling.DirectionPreparation) : ParameterPath overlaps requested :=
  ParameterPath.ofSampling overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints

/-- The constructed path retains its supplied complete original zero-endpoint program bank. -/
theorem path_sources (prepared : originalSampling.DirectionPreparation) :
    prepared.path.sources = prepared.endpoints.sources :=
  ParameterPath.ofSampling_sources overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints

/-- The constructed path retains its supplied complete original unit-endpoint program bank. -/
theorem path_targets (prepared : originalSampling.DirectionPreparation) :
    prepared.path.targets = prepared.endpoints.targets :=
  ParameterPath.ofSampling_targets overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints

/-- The constructed path keeps the same incoming clearance paid by the retained common spatial request. -/
theorem path_clearance (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    prepared.path.seams.clearance index = (prepared.endpoints.interiors.get index).clearance :=
  ParameterPath.ofSampling_clearance overlaps prepared.sampling index prepared.seamAccuracyData prepared.endpoints

/-- The constructed path consumes the exact independently retained seam accuracy. -/
theorem path_seamAccuracy (prepared : originalSampling.DirectionPreparation) :
    prepared.path.seamAccuracy = prepared.seamAccuracy :=
  ParameterPath.ofSampling_seamAccuracy overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints

/-- The constructed path has exactly the retained common spatial depth. -/
theorem path_depth (prepared : originalSampling.DirectionPreparation) :
    prepared.path.sampling.depth = prepared.depth :=
  (ParameterPath.ofSampling_depth overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints).trans
    prepared.sampling_depth

/-- The constructed path keeps the identical original cap power multiplier. -/
theorem path_lipschitz (prepared : originalSampling.DirectionPreparation) :
    prepared.path.sampling.lipschitz = originalSampling.lipschitz :=
  (ParameterPath.ofSampling_lipschitz overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints).trans
    prepared.sampling_lipschitz

/-- The constructed path keeps the complete original power polynomial. -/
theorem path_powerPolynomial (prepared : originalSampling.DirectionPreparation) :
    prepared.path.sampling.powerPolynomial = originalSampling.powerPolynomial :=
  (ParameterPath.ofSampling_powerPolynomial overlaps prepared.sampling
    prepared.seamAccuracyData prepared.endpoints).trans prepared.sampling_powerPolynomial

/-- The constructed path keeps the same original clipped accuracy. -/
theorem path_accuracy (prepared : originalSampling.DirectionPreparation) :
    prepared.path.sampling.accuracy = originalSampling.accuracy :=
  (ParameterPath.ofSampling_accuracy overlaps prepared.sampling prepared.seamAccuracyData prepared.endpoints).trans
    prepared.sampling_accuracy

/-- The constructed path keeps each complete original positional sampling preparation. -/
theorem path_get (prepared : originalSampling.DirectionPreparation) (position : Fin boundary.keys.length) :
    HEq (prepared.path.sampling.get position) (originalSampling.get position) :=
  (ParameterPath.ofSampling_get overlaps prepared.sampling position
    prepared.seamAccuracyData prepared.endpoints).trans (prepared.sampling_get position)

/-- Both stored endpoint samples of every constructed chord pay the final fourth-order residual bound. -/
theorem path_residual_paid (prepared : originalSampling.DirectionPreparation) :
    quarterRadius 1 prepared.path.sampling.stage + quarterRadius 1 prepared.path.sampling.stage <
      (quarterRadius 1 prepared.path.sampling.depth) ^ 2 := by
  have later := ParameterPath.ofSampling_stage_ge overlaps prepared.sampling
    prepared.seamAccuracyData prepared.endpoints
  exact (prepared.residual_paid later later).trans_eq
    (congrArg (fun value => (quarterRadius 1 value) ^ 2)
      (ParameterPath.ofSampling_depth overlaps prepared.sampling
        prepared.seamAccuracyData prepared.endpoints).symm)

/-- Internally refined seam samples pay fourth-order accuracy at the actual path's retained spatial depth. -/
theorem refineSeams_close (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length) :
    Gaussian.Norm.Basic.normSq
      (prepared.refineSeams.path.last.get index - prepared.refineSeams.path.first.get (overlaps.next index)) <
        (quarterRadius 1 prepared.refineSeams.path.sampling.depth) ^ 2 :=
  ((prepared.refineSeams.path.seam_close_bound index).trans_eq prepared.refineSeams.path_seamAccuracy).trans_le
    (prepared.refineSeams_accuracy_le.trans_eq
      (congrArg (fun value => (quarterRadius 1 value) ^ 2) prepared.refineSeams.path_depth).symm)

/-- Every short initial outgoing observation stays quantitatively near its actual incoming predecessor.

The original same-row movement estimate absorbs the retained cyclic
endpoint discrepancy. The shared spatial receipt pays that movement
against the predecessor's cached strict-box clearance before any points
are produced, using the actual cyclic successor and original sample stage.
-/
theorem refineSeams_near_predecessor (prepared : originalSampling.DirectionPreparation)
    (index : Fin cycle.edges.length)
    (point : ParameterPoint overlaps prepared.refineSeams.path.sampling.stage)
    (small : point.endpoint.parameter ^ 2 ≤ quarterRadius 1 prepared.refineSeams.path.sampling.depth) :
    Gaussian.Norm.Basic.normSq
      (point.get (overlaps.next index) - prepared.refineSeams.path.last.get index) <
        prepared.refineSeams.path.seams.clearance index / 32 := by
  let path := prepared.refineSeams.path
  let width := quarterRadius 1 path.sampling.depth
  let occurrence := boundary.occurrence (cycle.source (overlaps.next index)).position
  let clearance := path.seams.clearance index
  have widthNonneg := quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) path.sampling.depth
  have widthLeOne := quarterRadius_le_scale (show (0 : Fraction.Rational) ≤ 1 by decide) path.sampling.depth
  have smallDifference : (point.endpoint.parameter - path.first.endpoint.parameter) ^ 2 ≤ width := by
    rewrite [path.first_time]
    exact (show (point.endpoint.parameter - 0) ^ 2 = point.endpoint.parameter ^ 2 by ring1).trans_le small
  have gap : Gaussian.Norm.Basic.normSq (path.first.get (overlaps.next index) - path.last.get index) ≤ width ^ 2 :=
    ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt (prepared.refineSeams_close index)).le
  have moved := point.retarget_movement_bound path.sampling path.first path.last (overlaps.next index) index
    ⟨widthNonneg, widthLeOne⟩ smallDifference prepared.refineSeams.path_residual_paid.le gap
  have widthPaid := prepared.refineSeams.width_paid_movement index prepared.refineSeams.path_depth.ge
  rewrite [← prepared.refineSeams.path_clearance index,
    (originalSampling.get (cycle.source (overlaps.next index)).position).margin_eq,
    (originalSampling.get (cycle.source (overlaps.next index)).position).scale_eq] at widthPaid
  have scaleLarge : 1 ≤ occurrence.movementScale + 1 :=
    (Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct occurrence.movementScale_nonneg (Basic.le_refl _))
  have denominatorPositive : 0 < 1024 * (occurrence.movementScale + 1) :=
    Arithmetic.mul_pos_direct (Fraction.Cast.Order.natCast_pos_direct (n := 1024) (by decide))
      ((show (0 : Fraction.Rational) < 1 by decide).trans_le scaleLarge)
  have paid : width * (1024 * (occurrence.movementScale + 1)) < clearance * occurrence.derivativeMargin :=
    (Fraction.Order.Field.lt_div_iff_pos denominatorPositive).mp widthPaid
  have quotient : width * (1024 * (occurrence.movementScale + 1)) / occurrence.derivativeMargin < clearance :=
    (Fraction.Order.Field.div_lt_iff_pos occurrence.derivativeMargin_positive).mpr paid
  have same : (2 * (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) * width) * 32 =
      width * (1024 * (occurrence.movementScale + 1)) / occurrence.derivativeMargin := by
    simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have strict : 2 * (16 * (occurrence.movementScale + 1) / occurrence.derivativeMargin) * width <
      clearance / 32 :=
    (Fraction.Order.Field.lt_div_iff_pos
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))).mpr (same.trans_lt quotient)
  exact moved.trans_lt strict

/-- Every short initial outgoing observation lies in its actual predecessor's original retained sheet box. -/
theorem refineSeams_inside_predecessor (prepared : originalSampling.DirectionPreparation)
    (index : Fin cycle.edges.length)
    (point : ParameterPoint overlaps prepared.refineSeams.path.sampling.stage)
    (small : point.endpoint.parameter ^ 2 ≤ quarterRadius 1 prepared.refineSeams.path.sampling.depth) :
    (prepared.refineSeams.path.last.sheetBox index).Contains (point.get (overlaps.next index)) :=
  prepared.refineSeams.path.contains_of_near_last index
    ((prepared.refineSeams_near_predecessor index point small).le.trans
      (Fraction.Order.Field.divide_le_self (prepared.refineSeams.path.seams.clearance_positive index).le
        (Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 32) (by decide))))

/-- Every refined cyclic connector pays fourth-order error against all later original outgoing readings.

The same comparison bank controls both cached endpoint observations and
the later program sample. Its internally refined accuracy bounds the whole
connector without another inverse preparation or positional request.
-/
theorem refineSeams_discrepancy (prepared : originalSampling.DirectionPreparation) (index : Fin cycle.edges.length)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) {stage : Nat}
    (later : prepared.refineSeams.path.sampling.stage ≤ stage) :
    Gaussian.Norm.Basic.normSq
      (Affine.line (prepared.refineSeams.path.last.get index)
        (prepared.refineSeams.path.first.get (overlaps.next index) - prepared.refineSeams.path.last.get index) time -
          (prepared.refineSeams.path.sources.overlap (overlaps.next index)).input.sample stage) <
        4 * (quarterRadius 1 prepared.refineSeams.path.sampling.depth) ^ 2 :=
  (prepared.refineSeams.path.seam_discrepancy index unit later).trans_le
    (Arithmetic.mul_le_mul_of_nonneg_left_direct
      (prepared.refineSeams.path_seamAccuracy.trans_le
        (prepared.refineSeams_accuracy_le.trans_eq
          (congrArg (fun value => (quarterRadius 1 value) ^ 2) prepared.refineSeams.path_depth).symm))
      (show (0 : Fraction.Rational) ≤ 4 by decide))

/-- Every constructed chord points forward along its actual linearization without any supplied width payment.

The retained row search pays thirty-two times the actual squared width.
Its computed residual receipt pays both endpoint samples at the final
stage, so the original chord theorem applies to these same stored values.
-/
theorem chord_forward (prepared : originalSampling.DirectionPreparation)
    (chord : ParameterChord overlaps prepared.path.sampling.stage) (member : chord ∈ prepared.path.chords)
    (index : Fin cycle.edges.length) :
    0 <
      (chord.2.get index - chord.1.get index).re *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative prepared.path.sampling.powerPolynomial).eval (chord.1.get index)).re +
        (chord.2.get index - chord.1.get index).im *
          ((Dense.Gaussian.GCD.derivative curve.polynomial).eval (chord.1.affine index) *
            (chord.2.affine index - chord.1.affine index) /
              (Dense.Gaussian.GCD.derivative prepared.path.sampling.powerPolynomial).eval
                (chord.1.get index)).im := by
  have widthPaid := prepared.width_paid index prepared.path_depth.ge
  have small : quarterRadius 1 prepared.path.sampling.depth ≤ 32 * quarterRadius 1 prepared.path.sampling.depth :=
    (Fraction.Field.one_mul _).symm.trans_le
      (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 32) (by decide))
        (quarterRadius_nonneg (by decide) prepared.path.sampling.depth))
  have paid := small.trans_lt widthPaid
  rewrite [← prepared.path_lipschitz] at paid
  exact prepared.path.chord_forward chord member index prepared.path_residual_paid.le paid

/-- Multiplying a paid spatial width bounds its same quadratic coefficient below the retained linear margin.

Every scalar factor at most thirty-two consumes the same strict original
width payment. The positive width and coefficient give the quadratic
error factor, while the original power multiplier remains in the denominator.
-/
theorem scaled_direction_budget
    (margin direction lipschitz coefficient width : Fraction.Rational)
    {factor : Fraction.Rational} (factorSmall : factor ≤ 32)
    (lipschitzPositive : 0 < lipschitz) (coefficientPositive : 0 < coefficient) (widthPositive : 0 < width)
    (paid : 32 * width < margin * direction / (lipschitz * coefficient)) :
    factor * (coefficient * width ^ 2) < margin * (direction * width) / lipschitz := by
  have multiplied := (Fraction.Order.Field.lt_div_iff_pos
    (Arithmetic.mul_pos_direct lipschitzPositive coefficientPositive)).mp paid
  have scaled := Arithmetic.mul_lt_mul_of_pos_right_direct multiplied widthPositive
  have paidSquare : 32 * (coefficient * width ^ 2) < margin * (direction * width) / lipschitz := by
    apply (Fraction.Order.Field.lt_div_iff_pos lipschitzPositive).mpr
    exact (show (32 * (coefficient * width ^ 2)) * lipschitz =
      (32 * width * (lipschitz * coefficient)) * width by ring1).trans_lt (scaled.trans_eq (by ring1))
  exact (Arithmetic.mul_le_mul_of_nonneg_right_direct
    factorSmall
    (Arithmetic.mul_nonneg_direct coefficientPositive.le (Arithmetic.sq_nonneg_direct width))).trans_lt paidSquare

/-- Two successive chords sharing their complete original middle observation have positive mutual direction.

Both endpoint remainders are expanded about that same retained middle
point. Their equal ordered affine steps give one common linearization.
The computed spatial and residual receipts make both quadratic errors
small enough for the original Gaussian dot-product stability bound.
-/
theorem shared_chords_forward (prepared : originalSampling.DirectionPreparation)
    (first middle last : ParameterPoint overlaps prepared.path.sampling.stage)
    (firstMember : (first, middle) ∈ prepared.path.chords)
    (lastMember : (middle, last) ∈ prepared.path.chords) (index : Fin cycle.edges.length) :
    0 < (middle.get index - first.get index).re * (last.get index - middle.get index).re +
      (middle.get index - first.get index).im * (last.get index - middle.get index).im := by
  let path := prepared.path
  let width := quarterRadius 1 path.sampling.depth
  let coefficient := overlaps.remainderBound index 1 1
  let linear := (Dense.Gaussian.GCD.derivative curve.polynomial).eval (middle.affine index) *
    (last.affine index - middle.affine index) /
      (Dense.Gaussian.GCD.derivative path.sampling.powerPolynomial).eval (middle.get index)
  have residual := prepared.path_residual_paid.le
  have firstError := first.interval_remainder_bound path.sampling middle index
    (path.displacement (first, middle) firstMember).le residual
  have reverseWidth : (last.endpoint.parameter - middle.endpoint.parameter) ^ 2 =
      (middle.endpoint.parameter - last.endpoint.parameter) ^ 2 := by ring1
  have lastError := last.interval_remainder_bound path.sampling middle index
    (reverseWidth.trans_le (path.displacement (middle, last) lastMember).le) residual
  have quadratic := overlaps.remainderBound_quadratic index
    ⟨quarterRadius_nonneg (by decide) path.sampling.depth,
      quarterRadius_le_scale (by decide) path.sampling.depth⟩
  have affine := path.affine_step_eq (first, middle) (middle, last) firstMember lastMember index
  have reverseDifference (left right : Gaussian.Basic.Canonical) : left - right = -(right - left) := by
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.neg_re, Gaussian.Basic.neg_im] <;> ring1
  have backward : first.affine index - middle.affine index = -(last.affine index - middle.affine index) :=
    (reverseDifference _ _).trans (congrArg Neg.neg affine)
  have reverseError (left right slope direction denominator : Gaussian.Basic.Canonical) :
      left - right - slope * (-direction) / denominator =
        -((right - left) - slope * direction / denominator) := by
    change left - right - slope * (-direction) * denominator⁻¹ =
      -((right - left) - slope * direction * denominator⁻¹)
    apply Gaussian.Basic.ext <;>
      simp only [-eq_self, -iff_self, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
        Gaussian.Basic.neg_re, Gaussian.Basic.neg_im, Gaussian.Basic.mul_re, Gaussian.Basic.mul_im] <;> ring1
  rewrite [backward, reverseError, Gaussian.Norm.Basic.normSq_neg] at firstError
  have firstClose : Gaussian.Norm.Basic.normSq ((middle.get index - first.get index) - linear) ≤
      coefficient * width ^ 2 := firstError.trans quadratic
  have lastClose : Gaussian.Norm.Basic.normSq ((last.get index - middle.get index) - linear) ≤
      coefficient * width ^ 2 := lastError.trans quadratic
  have linearLower := last.linear_displacement_lower path.sampling middle index index
  rewrite [path.affine_displacement (middle, last) lastMember index] at linearLower
  have widthPaid := prepared.width_paid index prepared.path_depth.ge
  rewrite [← prepared.path_lipschitz] at widthPaid
  have small := scaled_direction_budget (factor := 2) (overlaps.cap.neighborhoods.separation higher).margin
    (Gaussian.Norm.Basic.normSq ((boundary.occurrence (cycle.source index).position).key.2 -
      (boundary.occurrence (cycle.source index).position).key.1)) path.sampling.lipschitz coefficient width
    (Fraction.Cast.Order.natCast_le_direct (m := 2) (n := 32) (by decide))
    path.sampling.lipschitz_positive
    (overlaps.remainderBound_positive index (show (0 : Fraction.Rational) < 1 by decide))
    (quarterRadius_pos (by decide) path.sampling.depth) widthPaid
  exact Norm.Stability.dot_pos_of_common_approximation _ _ linear firstClose lastClose (small.trans_le linearLower)

/-- Consecutive entries of the actual retained chord word have strictly positive mutual direction.

The original endpoint path supplies equality of their complete shared
observations. Word membership and that original incidence identity reduce
the comparison to the already paid common-middle chord theorem; callers
supply no analytic, width or turning certificate.
-/
theorem consecutive_forward (prepared : originalSampling.DirectionPreparation)
    (first second : ParameterChord overlaps prepared.path.sampling.stage)
    (before after : List (ParameterChord overlaps prepared.path.sampling.stage))
    (word : prepared.path.chords = before ++ first :: second :: after) (index : Fin cycle.edges.length) :
    0 < (first.2.get index - first.1.get index).re * (second.2.get index - second.1.get index).re +
      (first.2.get index - first.1.get index).im * (second.2.get index - second.1.get index).im := by
  have connected := prepared.path.endpoints
  rewrite [word] at connected
  obtain ⟨_point, _prefix, tail⟩ := connected.split_append
  have shared : first.2 = second.1 := tail.cons_tail.cons_start
  have firstMember : first ∈ prepared.path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.head _))
  have secondMember : second ∈ prepared.path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.tail _ (.head _)))
  have lastMember : (first.2, second.2) ∈ prepared.path.chords := by
    rewrite [shared]
    exact secondMember
  have forward := prepared.shared_chords_forward first.1 first.2 second.2 firstMember lastMember index
  rewrite [← shared]
  exact forward

/-- Every constructed chord has a quadratic curve-equation residual throughout its complete unit interval.

The two original polynomial Taylor coefficients control interpolation in
both channels. The original endpoint residuals and movement bound give
the same retained unit remainder coefficient. Its power-derivative margin
is at most one eighth, so this equation residual costs at most half that
coefficient times the squared dyadic width squared.
-/
theorem chord_residual_bound (prepared : originalSampling.DirectionPreparation)
    (chord : ParameterChord overlaps prepared.path.sampling.stage) (member : chord ∈ prepared.path.chords)
    (index : Fin cycle.edges.length) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval
          (Affine.line (chord.1.affine index) (chord.2.affine index - chord.1.affine index) time) -
        chord.point index time ^ sheets) ≤
      (overlaps.remainderBound index 1 1 * (quarterRadius 1 prepared.path.sampling.depth) ^ 2) / 2 := by
  let path := prepared.path
  let width := quarterRadius 1 path.sampling.depth
  let occurrence := boundary.occurrence (cycle.source index).position
  let sourceCoefficient := overlaps.cap.neighborhoods.sourceTaylor higher (faces.holes[hole.val]'hole.isLt).index
  let targetCoefficient := overlaps.cap.coefficient
  let movement := 16 * (occurrence.movementScale * width + width ^ 2) / occurrence.derivativeMargin
  let numerator := sourceCoefficient *
      (Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1) * width) ^ 2 +
    targetCoefficient * movement ^ 2 + width ^ 2
  have stageNonnegative := quarterRadius_nonneg (show (0 : Fraction.Rational) ≤ 1 by decide) path.sampling.stage
  have singleResidual : quarterRadius 1 path.sampling.stage ≤ width ^ 2 :=
    ((Fraction.Field.zero_add _).symm.trans_le
      (Arithmetic.add_le_add_direct stageNonnegative (Fraction.Order.Basic.le_refl _))).trans
        prepared.path_residual_paid.le
  have endpointResidual (point : ParameterPoint overlaps path.sampling.stage) :
      Gaussian.Norm.Basic.normSq (curve.polynomial.eval (point.affine index) -
        path.sampling.powerPolynomial.eval (point.get index)) ≤ width ^ 2 := by
    rewrite [path.sampling.powerPolynomial_eval]
    exact ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le (point.curve_residual index)).trans singleResidual
  have bounded := Taylor.normSq_graph_segment_residual_le curve.polynomial path.sampling.powerPolynomial
    (chord.1.affine_source_inside index) (chord.2.affine_source_inside index)
    (chord.1.power_inside index) (chord.2.power_inside index)
    (endpointResidual chord.1) (endpointResidual chord.2) inside
  have powerCoefficient : Taylor.denseTaylorRemainderBound path.sampling.powerPolynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index) = targetCoefficient :=
    (congrArg (fun polynomial => Taylor.denseTaylorRemainderBound polynomial
      (overlaps.cap.neighborhoods.box (faces.holes[hole.val]'hole.isLt).index)) path.sampling.powerPolynomial_eq).trans
      overlaps.cap.coefficient_eq.symm
  rewrite [powerCoefficient,
    ← overlaps.cap.neighborhoods.sourceTaylor_eq higher (faces.holes[hole.val]'hole.isLt).index,
    path.sampling.powerPolynomial_eval] at bounded
  have reverse : (chord.2.endpoint.parameter - chord.1.endpoint.parameter) ^ 2 =
      (chord.1.endpoint.parameter - chord.2.endpoint.parameter) ^ 2 := by ring1
  have moved := chord.2.movement_bound chord.1 index
  rewrite [reverse, path.displacement chord member] at moved
  have residualNumerator := Arithmetic.add_le_add_direct
    (Fraction.Order.Basic.le_refl (occurrence.movementScale * width)) prepared.path_residual_paid.le
  have associated : occurrence.movementScale * width + quarterRadius 1 path.sampling.stage +
      quarterRadius 1 path.sampling.stage =
      occurrence.movementScale * width + (quarterRadius 1 path.sampling.stage +
        quarterRadius 1 path.sampling.stage) := by ring1
  have movedBound : Gaussian.Norm.Basic.normSq (chord.2.get index - chord.1.get index) ≤ movement :=
    moved.trans (Fraction.Order.Field.divide_mono
      (Arithmetic.mul_le_mul_of_nonneg_left_direct (associated.trans_le residualNumerator)
        (show (0 : Fraction.Rational) ≤ 16 by decide)) occurrence.derivativeMargin_positive)
  have targetPositive : 0 < targetCoefficient := by
    change 0 < overlaps.cap.coefficient
    rewrite [overlaps.cap.coefficient_eq]
    exact Taylor.denseTaylorRemainderBound_pos _ _
  have targetBound := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.pow_le_pow_direct (Gaussian.Norm.Basic.normSq_nonneg _) movedBound 2) targetPositive.le
  rewrite [path.affine_displacement chord member index] at bounded
  have numeratorBound := Arithmetic.add_le_add_right_direct
    (Arithmetic.add_le_add_direct (Fraction.Order.Basic.le_refl
      (sourceCoefficient * (Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1) * width) ^ 2))
      targetBound) (width ^ 2)
  have estimate : Gaussian.Norm.Basic.normSq
      (curve.polynomial.eval
          (Affine.line (chord.1.affine index) (chord.2.affine index - chord.1.affine index) time) -
        chord.point index time ^ sheets) ≤ 16 * numerator :=
    bounded.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct numeratorBound
      (show (0 : Fraction.Rational) ≤ 16 by decide))
  have numeratorNonnegative : 0 ≤ numerator :=
    (Fraction.Field.zero_add (0 : Fraction.Rational)).symm.trans_le
      (Arithmetic.add_le_add_direct
        ((Fraction.Field.zero_add (0 : Fraction.Rational)).symm.trans_le
          (Arithmetic.add_le_add_direct
            (Arithmetic.mul_nonneg_direct
              (overlaps.cap.neighborhoods.sourceTaylor_positive higher (faces.holes[hole.val]'hole.isLt).index).le
              (Arithmetic.sq_nonneg_direct _))
            (Arithmetic.mul_nonneg_direct targetPositive.le (Arithmetic.sq_nonneg_direct movement))))
        (Arithmetic.sq_nonneg_direct width))
  have marginSmall : overlaps.parameters.derivativeMargin ≤ 1 / 8 := Fraction.Order.Basic.min_le_left _ _
  have marginPaid := (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 8 by decide)).mp marginSmall
  have errorPaid : 16 * numerator ≤ overlaps.remainderBound index width (width ^ 2) / 2 := by
    apply (Fraction.Order.Field.le_div_iff_pos (show (0 : Fraction.Rational) < 2 by decide)).mpr
    apply (Fraction.Order.Field.le_div_iff_pos overlaps.parameters.derivativeMargin_positive).mpr
    change (16 * numerator * 2) * overlaps.parameters.derivativeMargin ≤ 4 * numerator
    have scaled := Arithmetic.mul_le_mul_of_nonneg_left_direct marginPaid
      (Arithmetic.mul_nonneg_direct (show (0 : Fraction.Rational) ≤ 4 by decide) numeratorNonnegative)
    exact (show (16 * numerator * 2) * overlaps.parameters.derivativeMargin =
      (4 * numerator) * (overlaps.parameters.derivativeMargin * 8) by ring1).trans_le
        (scaled.trans_eq (Fraction.Field.mul_one_direct _))
  have quadratic := overlaps.remainderBound_quadratic index
    ⟨quarterRadius_nonneg (by decide) path.sampling.depth,
      quarterRadius_le_scale (by decide) path.sampling.depth⟩
  exact (estimate.trans errorPaid).trans (Fraction.Order.Field.divide_mono quadratic (by decide))

/-- A full dyadic step between two retained affine subintervals excludes coincidence of their complete chords.

Both curve-equation residuals are paid quadratically by the same retained
coefficient. Coincident parameter readings would violate the original
source inverse estimate and its actual affine gap. The original spatial
receipt pays this contradiction throughout both unit intervals.
-/
theorem ne_of_parameter_gap (prepared : originalSampling.DirectionPreparation)
    (first last : ParameterChord overlaps prepared.path.sampling.stage)
    (firstMember : first ∈ prepared.path.chords) (lastMember : last ∈ prepared.path.chords)
    (index : Fin cycle.edges.length)
    (ordered : first.2.endpoint.parameter ≤ last.1.endpoint.parameter)
    (gap : quarterRadius 1 prepared.path.sampling.depth ≤
      (last.1.endpoint.parameter - first.2.endpoint.parameter) ^ 2)
    {firstTime lastTime : Fraction.Rational} (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1)
    (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) : first.point index firstTime ≠ last.point index lastTime := by
  intro same
  let path := prepared.path
  let width := quarterRadius 1 path.sampling.depth
  let coefficient := overlaps.remainderBound index 1 1
  let occurrence := boundary.occurrence (cycle.source index).position
  let direction := Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1)
  let firstBase := Affine.line (first.1.affine index) (first.2.affine index - first.1.affine index) firstTime
  let lastBase := Affine.line (last.1.affine index) (last.2.affine index - last.1.affine index) lastTime
  have firstBetween := path.parameter_between first firstMember firstUnit
  have lastBetween := path.parameter_between last lastMember lastUnit
  have parameterGap := Arithmetic.sub_le_sub_direct lastBetween.1 firstBetween.2
  have squaredGap := gap.trans
    (Arithmetic.pow_le_pow_direct (Arithmetic.sub_nonneg_direct ordered) parameterGap 2)
  have affineDistance : Gaussian.Norm.Basic.normSq (firstBase - lastBase) =
      direction * (last.parameter lastTime - first.parameter firstTime) ^ 2 := by
    change Gaussian.Norm.Basic.normSq
      (Affine.line (first.1.affine index) (first.2.affine index - first.1.affine index) firstTime -
        Affine.line (last.1.affine index) (last.2.affine index - last.1.affine index) lastTime) = _
    rewrite [first.affine_point_eq, last.affine_point_eq, Occurrence.point_eq, Occurrence.point_eq,
      Affine.normSq_line_sub]
    exact congrArg (fun value => direction * value) (show
      (first.parameter firstTime - last.parameter lastTime) ^ 2 =
        (last.parameter lastTime - first.parameter firstTime) ^ 2 by ring1)
  have affineGap : direction * width ≤ Gaussian.Norm.Basic.normSq (firstBase - lastBase) :=
    (Arithmetic.mul_le_mul_of_nonneg_left_direct squaredGap (Gaussian.Norm.Basic.normSq_nonneg _)).trans_eq
      affineDistance.symm
  have firstInside := boundary.point_inside (cycle.source index).position
    (path.parameter_inside first firstMember firstUnit)
  have lastInside := boundary.point_inside (cycle.source index).position
    (path.parameter_inside last lastMember lastUnit)
  rewrite [← first.affine_point_eq index firstTime] at firstInside
  rewrite [← last.affine_point_eq index lastTime] at lastInside
  have inverse := (Fraction.Order.Field.le_div_iff_pos (neighborhoods.separation higher).margin_pos).mp
    (domains.inverse_bound (faces.holes[hole.val]'hole.isLt).index firstInside lastInside)
  have marginEq := congrArg (fun family : Neighborhoods curve => (family.separation higher).margin)
    overlaps.cap.neighborhoods_eq
  rewrite [← marginEq] at inverse
  have firstError := prepared.chord_residual_bound first firstMember index firstUnit
  have lastError := prepared.chord_residual_bound last lastMember index lastUnit
  rewrite [← same] at lastError
  have values := (Gaussian.Norm.Bounds.normSq_sub_le_via
    (curve.polynomial.eval firstBase) (first.point index firstTime ^ sheets)
    (curve.polynomial.eval lastBase)).trans
      (Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.add_le_add_direct firstError ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le lastError))
        (show (0 : Fraction.Rational) ≤ 2 by decide))
  have halfSum : coefficient * width ^ 2 / 2 + coefficient * width ^ 2 / 2 = coefficient * width ^ 2 := by
    calc
      _ = (coefficient * width ^ 2 / 2) * 2 := by ring1
      _ = _ := Fraction.Field.div_mul_cancel_of_ne _ 2 (by decide)
  have valueBound : Gaussian.Norm.Basic.normSq (curve.polynomial.eval firstBase - curve.polynomial.eval lastBase) ≤
      2 * (coefficient * width ^ 2) :=
    values.trans_eq (congrArg (fun value => 2 * value) halfSum)
  have upper : (overlaps.cap.neighborhoods.separation higher).margin *
      Gaussian.Norm.Basic.normSq (firstBase - lastBase) ≤ 8 * (coefficient * width ^ 2) :=
    (Fraction.Field.mul_comm _ _).trans_le (inverse.trans
      ((Arithmetic.mul_le_mul_of_nonneg_left_direct valueBound
        (show (0 : Fraction.Rational) ≤ 4 by decide)).trans_eq (by ring1)))
  have widthPaid := prepared.width_paid index prepared.path_depth.ge
  rewrite [← prepared.path_lipschitz] at widthPaid
  have small := scaled_direction_budget (factor := 8) (overlaps.cap.neighborhoods.separation higher).margin
    direction path.sampling.lipschitz coefficient width
    (Fraction.Cast.Order.natCast_le_direct (m := 8) (n := 32) (by decide))
    path.sampling.lipschitz_positive
    (overlaps.remainderBound_positive index (show (0 : Fraction.Rational) < 1 by decide))
    (quarterRadius_pos (by decide) path.sampling.depth) widthPaid
  have linearNonnegative : 0 ≤ (overlaps.cap.neighborhoods.separation higher).margin * (direction * width) :=
    Arithmetic.mul_nonneg_direct
    (overlaps.cap.neighborhoods.separation higher).margin_pos.le
    (Arithmetic.mul_nonneg_direct (Gaussian.Norm.Basic.normSq_nonneg _) (quarterRadius_nonneg (by decide) _))
  have quotientSmall : (overlaps.cap.neighborhoods.separation higher).margin * (direction * width) /
      path.sampling.lipschitz ≤ (overlaps.cap.neighborhoods.separation higher).margin * (direction * width) :=
    (Fraction.Order.Field.div_le_iff_pos path.sampling.lipschitz_positive).mpr
      ((Fraction.Field.mul_one_direct _).symm.trans_le
        (Arithmetic.mul_le_mul_of_nonneg_left_direct path.sampling.one_le_lipschitz linearNonnegative))
  have lower := Arithmetic.mul_le_mul_of_nonneg_left_direct affineGap
    (overlaps.cap.neighborhoods.separation higher).margin_pos.le
  have impossible := (small.trans_le quotientSmall).trans_le (lower.trans upper)
  exact impossible.not_ge (Fraction.Order.Basic.le_refl _)

/-- Two actual chord-word entries with at least one intervening chord have disjoint complete parameter segments.

The retained endpoint path orders every intervening dyadic interval.
One actual skipped chord supplies a full spatial step in the affine gap.
Its original width and incidence identities pay the whole-segment
comparison without a supplied numerical separation certificate.
-/
theorem nonadjacent_chords_ne (prepared : originalSampling.DirectionPreparation)
    (first skipped last : ParameterChord overlaps prepared.path.sampling.stage)
    (before between after : List (ParameterChord overlaps prepared.path.sampling.stage))
    (word : prepared.path.chords = before ++ first :: (between ++ skipped :: last :: after))
    (index : Fin cycle.edges.length) {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    first.point index firstTime ≠ last.point index lastTime := by
  have firstMember : first ∈ prepared.path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.head _))
  have lastMember : last ∈ prepared.path.chords := by
    rewrite [word]
    exact List.Membership.mem_append.mpr (Or.inr (.tail _
      (List.Membership.mem_append.mpr (Or.inr (.tail _ (.head _))))))
  have gap := prepared.path.nonadjacent_parameter_gap first skipped last before between after word
  exact prepared.ne_of_parameter_gap first last firstMember lastMember index gap.1 gap.2 firstUnit lastUnit

/-- Every actual constructed chord has distinct retained parameter endpoints.

Its computed forward projection is strictly positive. Equal endpoint
readings would make the whole actual displacement zero, contradicting
that same internally paid scalar projection.
-/
private theorem chord_endpoints_ne (prepared : originalSampling.DirectionPreparation)
    (chord : ParameterChord overlaps prepared.path.sampling.stage) (member : chord ∈ prepared.path.chords)
    (index : Fin cycle.edges.length) : chord.1.get index ≠ chord.2.get index := by
  intro same
  have forward := prepared.chord_forward chord member index
  have zero : chord.2.get index - chord.1.get index = 0 := by
    rewrite [same, Gaussian.Basic.sub_self]
    rfl
  rewrite [zero, Gaussian.Basic.zero_re, Gaussian.Basic.zero_im, Fraction.Field.zero_mul_direct,
    Fraction.Field.zero_mul_direct, Fraction.Field.zero_add] at forward
  exact forward.not_ge (Fraction.Order.Basic.le_refl _)

/-- Each constructed chord is injective in its rational affine parameter.

The same retained endpoint distinction makes its actual displacement
nonzero. The original affine-line injectivity law then applies to every
rational parameter, without extra interval or separation evidence.
-/
theorem chord_injective (prepared : originalSampling.DirectionPreparation)
    (chord : ParameterChord overlaps prepared.path.sampling.stage) (member : chord ∈ prepared.path.chords)
    (index : Fin cycle.edges.length) : Function.Injective (chord.point index) :=
  Affine.line_injective _ _ (fun zero =>
    prepared.chord_endpoints_ne chord member index (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero).symm)

/-- Consecutive entries of the actual retained chord word meet exactly at their complete shared endpoint.

The original path supplies literal equality of both middle observations,
including their full program caches. Its computed consecutive-direction
bound and the affine join law identify the two unit parameters precisely.
The reverse implication reads that same retained endpoint at one and zero.
-/
theorem consecutive_point_eq_iff (prepared : originalSampling.DirectionPreparation)
    (first second : ParameterChord overlaps prepared.path.sampling.stage)
    (before after : List (ParameterChord overlaps prepared.path.sampling.stage))
    (word : prepared.path.chords = before ++ first :: second :: after) (index : Fin cycle.edges.length)
    {firstTime lastTime : Fraction.Rational}
    (firstUnit : 0 ≤ firstTime ∧ firstTime ≤ 1) (lastUnit : 0 ≤ lastTime ∧ lastTime ≤ 1) :
    first.point index firstTime = second.point index lastTime ↔ firstTime = 1 ∧ lastTime = 0 := by
  have connected := prepared.path.endpoints
  rewrite [word] at connected
  obtain ⟨_point, _prefix, tail⟩ := connected.split_append
  have shared : first.2 = second.1 := tail.cons_tail.cons_start
  constructor
  · intro same
    have forward := prepared.consecutive_forward first second before after word index
    rewrite [← shared] at forward
    change Affine.line (first.1.get index) (first.2.get index - first.1.get index) firstTime =
      Affine.line (second.1.get index) (second.2.get index - second.1.get index) lastTime at same
    rewrite [← shared] at same
    exact Affine.Segment.parameters_eq_join_of_forward _ _ _ forward firstUnit lastUnit same
  · rintro ⟨firstEq, lastEq⟩
    change Affine.line (first.1.get index) (first.2.get index - first.1.get index) firstTime =
      Affine.line (second.1.get index) (second.2.get index - second.1.get index) lastTime
    rewrite [firstEq, lastEq, Affine.Segment.line_segment_one, Affine.Segment.line_segment_zero]
    exact congrArg (fun point : ParameterPoint overlaps prepared.path.sampling.stage => point.get index) shared

end DirectionPreparation

/-- Compute every spatial direction request and the residual stage before constructing any path observations.

The original margin and cap multiplier are read before the finite row
producer. Each row retains its coefficient, positive target and complete
bounded search receipt once. One maximum and one fourth-order residual
request raise the original sampling owner without rebuilding its caches.
-/
def prepareDirections (sampling : ParameterSampling overlaps requested) : sampling.DirectionPreparation := by
  let margin := (overlaps.cap.neighborhoods.separation higher).margin
  let lipschitz := sampling.lipschitz
  let entries : DependentVector sampling.DirectionRequest := DependentVector.ofFn fun index => by
    let coefficient := overlaps.remainderBound index 1 1
    let direction := Gaussian.Norm.Basic.normSq
      ((boundary.occurrence (cycle.source index).position).key.2 -
        (boundary.occurrence (cycle.source index).position).key.1)
    let target := (margin * direction / (lipschitz * coefficient)) / 32
    have different := PreparedBoxBoundary.boundaryEdges_nonloop cells.depth
      (faces.holes[hole.val]'hole.isLt).cell.box (faces.holes[hole.val]'hole.isLt).cell.box_proper
      (boundary.key_hole_member (cycle.source index).position)
    have directionPositive : 0 < direction := Gaussian.Norm.Basic.normSq_pos (fun zero =>
      different (Gaussian.Basic.gaussian_eq_of_sub_eq_zero zero))
    have positive : 0 < target := Fraction.Order.Field.div_pos_direct
      (Fraction.Order.Field.div_pos_direct
        (Arithmetic.mul_pos_direct (overlaps.cap.neighborhoods.separation higher).margin_pos directionPositive)
        (Arithmetic.mul_pos_direct sampling.lipschitz_positive
          (overlaps.remainderBound_positive index (show (0 : Fraction.Rational) < 1 by decide))))
      (Fraction.Cast.Order.natCast_pos_direct (n := 32) (by decide))
    exact ⟨⟨coefficient, rfl⟩, ⟨direction, rfl, directionPositive⟩, ⟨target, rfl⟩,
      Search.Selection.build 1 (by decide) sampling.depth target positive⟩
  let endpoints := ParameterSeams.EndpointBanks.ofOverlaps overlaps
  let steps := DirectionPreparation.StepRequest.ofEntries sampling entries endpoints
  let depth := max (max sampling.depth (entries.maximum (fun _ entry => entry.selection.stage))) steps.stage
  let spatial := sampling.withDepthFloor depth
  let residual := spatial.interpolationRequest
  let prepared := spatial.withStageFloor residual.stage
  exact ⟨entries, ⟨endpoints, steps, depth, Nat.le_refl _⟩, residual, ⟨prepared, rfl⟩,
    ⟨prepared.accuracy, prepared.accuracy_positive, Basic.le_refl _⟩⟩

end ParameterSampling

end PuncturedFaces.CellMeshes.Refinement.Exteriors.HoleBoundary.Continuations.Lift.Cycle.BranchOverlaps

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid
