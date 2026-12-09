module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Segment
public import Purelib.RootIsolation.Power.Mesh.Exterior
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Mesh.Transport
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
import Purelib.RootIsolation.Owner.Local.Fibre.Derivative
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Data.List.Flatten
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric.QuarterRadius
open Purelib.Approximation.Rational
open Purelib.Data.Rat.Fraction

/-!
# Original curve programs along retained mesh-side transports

Every actual entry in a mesh move bank comes from one of its original leaf
sides. That proof supplies the common inverse allowance throughout its affine
parameterization. The programs consume the same cached source fibre, inverse
bank and stored move, including its original target sheet selection.

`Coordinates.ofEntry` prepares the same cached source frame. `samples`
retains one point coordinate, its constant-input sample family and both
geometric channels. `signedSamples` uses that same bank in either direction;
the endpoint comparisons read the original move's stored classifications.
-/

public section

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.List
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.Polynomial.Approximation.Gaussian
open Purelib.RootIsolation
open Purelib.RootIsolation.Track.Inverse.Neighborhood
open Purelib.Approximation.Rational.Geometric
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree}

namespace Faces

/-- Each original side entry retains both endpoints in its own original leaf. -/
private theorem entry_inside {vertices : Vertices budget} {leaf : Box}
    {member : leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box}
    (faces : Faces vertices leaf member) {entry : Mesh.EdgeBank.Entry vertices}
    (side : entry ∈ faces.edgeEntries) : leaf.Contains entry.first ∧ leaf.Contains entry.last := by
  rcases Membership.mem_cons.mp side with same | rest
  · subst entry
    exact ⟨Box.Gaussian.Corners.lowerLeft_inside leaf, Box.Gaussian.Corners.lowerRight_inside leaf⟩
  · rcases Membership.mem_cons.mp rest with same | rest
    · subst entry
      exact ⟨Box.Gaussian.Corners.lowerRight_inside leaf, Box.Gaussian.Corners.upperRight_inside leaf⟩
    · rcases Membership.mem_cons.mp rest with same | rest
      · subst entry
        exact ⟨Box.Gaussian.Corners.upperRight_inside leaf, Box.Gaussian.Corners.upperLeft_inside leaf⟩
      · rcases Membership.mem_cons.mp rest with same | rest
        · subst entry
          exact ⟨Box.Gaussian.Corners.upperLeft_inside leaf, Box.Gaussian.Corners.lowerLeft_inside leaf⟩
        · exact (List.not_mem_nil rest).elim

end Faces

namespace Mesh.EdgeBank

variable {mesh : Mesh budget}

/-- Every retained move-bank entry has both endpoints in an actual original dyadic leaf.

The bank's original traversal identity recovers the supporting leaf in the
proposition. Its side containment proof supplies whole-segment variation
bounds without selecting another geometric or root owner.
-/
theorem entry_supported (bank : EdgeBank mesh) {entry : Entry mesh.vertices} (member : entry ∈ bank.entries) :
    ∃ leaf, leaf ∈ PreparedBoxPartitions.cells budget.depth cell.box ∧
      leaf.Contains entry.first ∧ leaf.Contains entry.last := by
  have original : entry ∈ mesh.leaves.flatMap (fun leaf => leaf.2.edgeEntries) := bank.entries_eq ▸ member
  rcases Flatten.mem_flatMap.mp original with ⟨leaf, _included, side⟩
  exact ⟨leaf.1.val, leaf.1.property, Faces.entry_inside leaf.2 side⟩

namespace Entry

/-- The original directed entry's affine base parameterization. -/
@[expose] def point (entry : Entry mesh.vertices) (time : Fraction.Rational) : Gaussian.Basic.Canonical :=
  Affine.line entry.first (entry.last - entry.first) time

/-- The original affine edge starts at its retained source coordinate. -/
theorem point_zero (entry : Entry mesh.vertices) : entry.point 0 = entry.first := Affine.line_zero _ _

/-- The original affine edge finishes at its retained target coordinate. -/
theorem point_one (entry : Entry mesh.vertices) : entry.point 1 = entry.last := Affine.line_one _ _

/-- Every unit parameter of a retained move-bank entry stays in its original cleared cell. -/
theorem point_inside (bank : EdgeBank mesh) (entry : Entry mesh.vertices) (member : entry ∈ bank.entries)
    {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) : cell.box.Contains (entry.point time) := by
  rcases bank.entry_supported member with ⟨leaf, included, firstInside, lastInside⟩
  exact (PreparedBoxPartitions.cells_refine budget.depth cell.box included).contains
    (Box.contains_line firstInside lastInside inside)

/-- The same original source fibre's retained inverse-coordinate bank. -/
abbrev Coordinates (mesh : Mesh budget) (entry : Entry mesh.vertices) : Type 1 :=
  ScalarBudget.FibreAt.Coordinates (budget := budget.data)
    (mesh.vertices.cachedAt entry.first entry.firstMember).2

namespace Coordinates

/-- Prepare the original stored source frame's inverse bank from the supplied retained budget and mesh. -/
def ofEntry (budget : Budget cell clearance degree) (mesh : Mesh budget) (entry : Entry mesh.vertices)
    (atLeastTwo : 2 ≤ degree.value) : Coordinates mesh entry :=
  ScalarBudget.FibreAt.Coordinates.ofFibre (budget := budget.data)
    (mesh.vertices.cachedAt entry.first entry.firstMember).2 atLeastTwo

end Coordinates

/-- Every original edge parameter pays the retained inverse bank's common displacement allowance.

The original side membership supplies one actual dyadic leaf. Convexity
keeps the whole affine edge in that leaf, whose computed movement allowance
pays the same source inverse radius.
-/
theorem displacement_paid (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) (stage : Nat) :
    Gaussian.Norm.Basic.normSq ((budget.displacement entry.first
      (GeometricApproximation.exact (entry.point time))).sample stage) ≤ coordinates.radius ^ 2 := by
  rewrite [budget.displacement_sample, coordinates.radius_eq]
  rcases bank.entry_supported member with ⟨leaf, included, firstInside, lastInside⟩
  exact (budget.leaf_coordinate_movement_small included
    (Box.contains_line firstInside lastInside inside) firstInside).le

/-- Cached input and displacement identities pay the same original side's inverse allowance. -/
theorem cached_displacement_paid (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1)
    (input : GeometricApproximation) (input_eq : input = GeometricApproximation.exact (entry.point time))
    (delta : GeometricApproximation) (delta_eq : delta = budget.displacement entry.first input) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (delta.sample stage) ≤ coordinates.radius ^ 2 := by
  rewrite [delta_eq, input_eq]
  exact displacement_paid budget mesh bank entry member coordinates time inside stage

/-- The same stored affine-point displacement has identical scalar readings at every stage. -/
theorem cached_displacement_constant (budget : Budget cell clearance degree) (mesh : Mesh budget)
    (entry : Entry mesh.vertices) (time : Fraction.Rational)
    (input : GeometricApproximation) (input_eq : input = GeometricApproximation.exact (entry.point time))
    (delta : GeometricApproximation) (delta_eq : delta = budget.displacement entry.first input) (stage : Nat) :
    delta.sample stage = delta.sample 0 := by
  rewrite [delta_eq, budget.displacement_sample entry.first input stage,
    budget.displacement_sample entry.first input 0, input_eq]
  rfl

set_option genInjectivity false in
/-- Cached original inverse programs over an actual retained side's complete rational unit parameter interval.

The supporting bank membership identifies the actual original leaf side.
The affine input, its polynomial displacement, one original point coordinate,
inverse samples and geometric output are retained with their defining
identities. Endpoint comparisons and curve requests consume these same caches.
-/
structure Samples (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (sheet : Fin degree.value) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) : Type 1 where
  /-- The stored exact affine input program and its edge-point identity. -/
  inputData : { value : GeometricApproximation // value = GeometricApproximation.exact (entry.point time) }
  /-- The stored polynomial displacement program and its defining identity. -/
  deltaData : { value : GeometricApproximation // value = budget.displacement entry.first inputData.val }
  /-- The one original point coordinate shared by every retained inverse sample. -/
  coordinate : Owner.Local.Fibre.Neighborhood.Coordinate (coordinates.inverse sheet).fibre (deltaData.val.sample 0)
    (coordinates.target_contains sheet
      (cached_displacement_paid budget mesh bank entry member coordinates time inside
        inputData.val inputData.property deltaData.val deltaData.property 0))
  /-- The retained inverse-cache family and its constant-coordinate identity. -/
  originalData : { family : Track.Inverse.Neighborhood.CoordinateSamples (coordinates.inverse sheet) deltaData.val
    (fun stage => coordinates.target_contains sheet
      (cached_displacement_paid budget mesh bank entry member coordinates time inside
        inputData.val inputData.property deltaData.val deltaData.property stage)) //
    family = Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate coordinate deltaData.val
      (fun stage => coordinates.target_contains sheet
        (cached_displacement_paid budget mesh bank entry member coordinates time inside
          inputData.val inputData.property deltaData.val deltaData.property stage))
      (cached_displacement_constant budget mesh entry time inputData.val inputData.property
        deltaData.val deltaData.property) }
  /-- The stored geometric output and its family readback identity. -/
  outputData : { output : GeometricApproximation // output = originalData.val.geometric }

/-- Construct the original sheet program along the actual edge using its retained source inverse bank.

One coordinate at the actual parameter point supplies every requested
stage through the original constant-coordinate sampling constructor.
The input, displacement, coordinate, sample family and geometric output
are materialized once and retained together.
-/
def samples (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (sheet : Fin degree.value) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Samples budget mesh bank entry member coordinates sheet time inside :=
  let input := GeometricApproximation.exact (entry.point time)
  let delta := budget.displacement entry.first input
  let paid := cached_displacement_paid budget mesh bank entry member coordinates time inside input rfl delta rfl
  let coordinate := (coordinates.inverse sheet).fibre.coordinate (delta.sample 0)
    (coordinates.target_contains sheet (paid 0))
  let original := Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate coordinate delta
    (fun stage => coordinates.target_contains sheet (paid stage))
    (cached_displacement_constant budget mesh entry time input rfl delta rfl)
  let output := original.geometric
  ⟨⟨input, rfl⟩, ⟨delta, rfl⟩, coordinate, ⟨original, rfl⟩, ⟨output, rfl⟩⟩

namespace Samples

section

variable {bank : EdgeBank mesh} {entry : Entry mesh.vertices} {member : entry ∈ bank.entries}
  {coordinates : Coordinates mesh entry} {sheet : Fin degree.value}
  {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}

/-- Read the same stored affine input of the original edge program. -/
@[expose] def input (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    GeometricApproximation := retained.inputData.val

/-- Read the same stored polynomial displacement consumed by the original inverse caches. -/
@[expose] def displacement (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    GeometricApproximation := retained.deltaData.val

/-- Read the actual retained inverse-cache family on its same stored displacement program. -/
@[expose] def original (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    Track.Inverse.Neighborhood.CoordinateSamples (coordinates.inverse sheet) retained.displacement
      (fun stage => coordinates.target_contains sheet
        (cached_displacement_paid budget mesh bank entry member coordinates time inside
          retained.inputData.val retained.inputData.property retained.deltaData.val
          retained.deltaData.property stage)) := retained.originalData.val

/-- The same stored inverse family uses the retained point coordinate at every original sample stage. -/
theorem original_eq (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    retained.original = Track.Inverse.Neighborhood.CoordinateSamples.ofConstantCoordinate
      retained.coordinate retained.displacement
      (fun stage => coordinates.target_contains sheet
        (cached_displacement_paid budget mesh bank entry member coordinates time inside
          retained.inputData.val retained.inputData.property retained.deltaData.val
          retained.deltaData.property stage))
      (cached_displacement_constant budget mesh entry time retained.inputData.val retained.inputData.property
        retained.deltaData.val retained.deltaData.property) := retained.originalData.property

/-- Read the same stored geometric output of the original inverse-cache family. -/
@[expose] def geometric (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    GeometricApproximation := retained.outputData.val

/-- The stored geometric output belongs to the same complete retained inverse-cache family. -/
theorem geometric_eq (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    retained.geometric = retained.original.geometric := retained.outputData.property

/-- The point coordinate's original initial box is the same retained edge inverse source box. -/
theorem source_box_eq (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    retained.coordinate.source.initial.box = (coordinates.inverse sheet).state.box :=
  Owner.Local.Fibre.Neighborhood.Coordinate.source_initial_box_eq retained.coordinate

/-- Every retained edge output sample remains in its same original inverse source box. -/
theorem geometric_inside (retained : Samples budget mesh bank entry member coordinates sheet time inside)
    (stage : Nat) : (coordinates.inverse sheet).state.box.Contains (retained.geometric.sample stage) := by
  rewrite [retained.geometric_eq]
  exact retained.original.geometric_inside stage

/-- Compute one original root-interior sampling request from the edge's retained point coordinate.

The request retains its complete bounded-search receipt. Its positive
scale is the same original source diagonal, and subsequent stages consume
that same coordinate and shared root-state cache.
-/
def interiorRequest (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    Search.Selection 1 0 (CoherentRoot.scale retained.coordinate.source) :=
  CoordinateSamples.interiorRequest retained.coordinate

/-- The edge's first cached point box is strictly inside its same original inverse source box. -/
theorem first_state_strict (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    (retained.coordinate.state 1).box.StrictInterior (coordinates.inverse sheet).state.box :=
  CoordinateSamples.first_state_strict retained.coordinate

/-- Every edge output beyond its retained request remains in the same first strict point box.

The original point coordinate supplies all inverse samples. Its exact
constant-target identity transports those samples without constructing a
replacement coordinate or another root track.
-/
theorem geometric_inside_first_state
    (retained : Samples budget mesh bank entry member coordinates sheet time inside)
    (request : Search.Selection 1 0 (CoherentRoot.scale retained.coordinate.source))
    {stage : Nat} (later : request.stage ≤ stage) :
    (retained.coordinate.state 1).box.Contains (retained.geometric.sample stage) := by
  rewrite [retained.geometric_eq, retained.original_eq]
  exact CoordinateSamples.ofConstantCoordinate_inside_first_state _ _ _ _ request later

/-- A point near the same paid edge reading remains in the original sheet source box.

The reference and its strict cached box belong to the same retained point
coordinate. The original bounded request supplies membership, and that
coordinate's own positive clearance pays the displacement.
-/
theorem source_contains_of_near
    (retained : Samples budget mesh bank entry member coordinates sheet time inside)
    (request : Search.Selection 1 0 (CoherentRoot.scale retained.coordinate.source))
    {stage : Nat} (later : request.stage ≤ stage) {point : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (point - retained.geometric.sample stage) ≤
      retained.coordinate.interiorClearance) : (coordinates.inverse sheet).state.box.Contains point := by
  rewrite [← retained.source_box_eq]
  exact retained.coordinate.contains_of_near (retained.geometric_inside_first_state request later) near

/-- Read the original edge program's coherent name from its same stored geometric output. -/
@[expose] def value (retained : Samples budget mesh bank entry member coordinates sheet time inside) : CoherentNamed :=
  CoherentNamed.ofApproximation retained.geometric.toApproximation

/-- The original program's name is exactly the coherent name of its retained inverse family. -/
theorem value_eq_original (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    retained.value = retained.original.value :=
  congrArg (fun output : GeometricApproximation => CoherentNamed.ofApproximation output.toApproximation)
    retained.geometric_eq

/-- Each actual stored input sample is the original affine edge point at the supplied parameter. -/
theorem input_sample (retained : Samples budget mesh bank entry member coordinates sheet time inside) (stage : Nat) :
    retained.input.sample stage = entry.point time :=
  congrArg (fun input : GeometricApproximation => input.sample stage) retained.inputData.property

/-- Each stored displacement sample is the actual curve polynomial difference at the original edge point. -/
theorem displacement_sample (retained : Samples budget mesh bank entry member coordinates sheet time inside)
    (stage : Nat) :
    retained.displacement.sample stage = polynomial.eval (entry.point time) - polynomial.eval entry.first :=
  (congrArg (fun delta : GeometricApproximation => delta.sample stage) retained.deltaData.property).trans (by
    have readback := budget.displacement_sample entry.first retained.input stage
    rewrite [retained.input_sample stage] at readback
    exact readback)

/-- Two actual readings on one retained edge have a uniform spatial bound with both original residual payments.

Both point caches use the same original inverse occurrence. Its retained
derivative margin controls target displacement, and the original cell's
cached polynomial slope bounds that displacement at the two affine points.
The reading indices are independent; neither point is prepared again.
-/
theorem movement_bound {otherTime : Fraction.Rational} {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Samples budget mesh bank entry member coordinates sheet time inside)
    (second : Samples budget mesh bank entry member coordinates sheet otherTime otherInside)
    (firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex - second.geometric.sample secondIndex) ≤
      16 * (budget.baseLipschitz * Gaussian.Norm.Basic.normSq (entry.point time - entry.point otherTime) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) / Segment.margin budget.source := by
  have inverse := first.original.readings_bound second.original firstIndex secondIndex
  have marginRead := (ScalarBudget.FibreAt.inverseSeparation_margin (budget := budget.data)
    (mesh.vertices.cachedAt entry.first entry.firstMember).2 sheet).trans (Segment.Budget.margin_eq budget.data)
  have inverse := inverse.trans_eq
    (congrArg (fun margin : Fraction.Rational =>
      16 * (Gaussian.Norm.Basic.normSq
        (first.displacement.sample firstIndex - second.displacement.sample secondIndex) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) / margin) marginRead)
  rewrite [← first.geometric_eq, ← second.geometric_eq, first.displacement_sample,
    second.displacement_sample] at inverse
  rewrite [show polynomial.eval (entry.point time) - polynomial.eval entry.first -
    (polynomial.eval (entry.point otherTime) - polynomial.eval entry.first) =
      polynomial.eval (entry.point time) - polynomial.eval (entry.point otherTime) by ring1] at inverse
  have variation := Dense.Gaussian.Bounds.Box.normSq_eval_sub_eval_le_denseLipschitzBound polynomial
    (entry.point_inside bank member inside) (entry.point_inside bank member otherInside)
  rewrite [← budget.baseLipschitz_eq] at variation
  have paid := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct variation
      (Fraction.Order.Basic.le_refl (quarterRadius 1 firstIndex)))
    (Fraction.Order.Basic.le_refl (quarterRadius 1 secondIndex))
  exact inverse.trans
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct
      (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct paid (by decide))
      (Fraction.Order.Field.inv_pos_direct (Segment.margin_positive budget.source)).le)

/-- Every actual edge sample satisfies the same original curve equation with its paid residual allowance.

The stored displacement law translates the original inverse polynomial's
residual into the displayed curve equation without changing its sample
index or geometric allowance.
-/
theorem curve_residual
    (retained : Samples budget mesh bank entry member coordinates sheet time inside) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (retained.geometric.sample stage ^ degree.value - polynomial.eval (entry.point time)) ≤
      quarterRadius 1 stage :=
  by
    rewrite [retained.geometric_eq]
    have residual := (retained.original stage).reading_residual
    rewrite [Polynomial.Power.Gaussian.rootPolynomial_eval] at residual
    change Gaussian.Norm.Basic.normSq (retained.original.geometric.sample stage ^ degree.value -
      polynomial.eval entry.first - retained.displacement.sample stage) ≤ _ at residual
    rewrite [retained.displacement_sample stage] at residual
    have scalar : retained.original.geometric.sample stage ^ degree.value - polynomial.eval entry.first -
        (polynomial.eval (entry.point time) - polynomial.eval entry.first) =
          retained.original.geometric.sample stage ^ degree.value - polynomial.eval (entry.point time) := by ring1
    rewrite [scalar] at residual
    exact residual

/-- A supplied geometric power of the retained output satisfies the original exact curve equation.

The actual cached input supplies the polynomial target. The supplied
power program is used directly in every comparison request; its sample
law transports the original output's retained residual bound.
-/
def power_equation
    (retained : Samples budget mesh bank entry member coordinates sheet time inside)
    (power : GeometricApproximation)
    (powerLaw : ∀ stage, power.sample stage = retained.geometric.sample stage ^ degree.value) :
    NamedEquivalent power.toApproximation.toNamed
      (Name.Basic.Named.exact (polynomial.eval (entry.point time))) := by
  let radicand := GeometricApproximation.exact (polynomial.eval (retained.input.sample 0))
  have residual : ∀ stage, Gaussian.Norm.Basic.normSq (power.sample stage - radicand.sample stage) ≤
      quarterRadius 1 stage := by
    intro stage
    rewrite [powerLaw stage]
    change Gaussian.Norm.Basic.normSq (retained.geometric.sample stage ^ degree.value -
      polynomial.eval (retained.input.sample 0)) ≤ _
    rewrite [retained.input_sample 0]
    exact curve_residual retained stage
  have compared := (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (power.equivalent_of_residual radicand 1 (by decide) residual)).trans
      (Evaluation.Geometric.exact_equivalent (polynomial.eval (retained.input.sample 0))).symm
  exact compared.transport rfl (congrArg (fun point => Name.Basic.Named.exact (polynomial.eval point))
    (retained.input_sample 0))

/-- The actual retained edge program satisfies its original named curve equation at every unit parameter.

The same stored geometric output supplies one finite power program. Its
retained sample law and original curve residual construct each positive
comparison request through the shared geometric power equation.
-/
def curve_equation
    (retained : Samples budget mesh bank entry member coordinates sheet time inside) :
    NamedEquivalent (Name.Coherent.Power.namedPower retained.value degree.value).name
      (Name.Basic.Named.exact (polynomial.eval (entry.point time))) :=
  let output := retained.geometric
  let power := output.power degree.value
  (output.power_equivalent_namedPower_of_samples degree.value power (output.power_sample degree.value)).symm.trans
    (power_equation retained power (output.power_sample degree.value))

end

/-- The edge's actual source endpoint program agrees with its original cached source sheet. -/
def source_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (sheet : Fin degree.value)
    (retained : Samples budget mesh bank entry member coordinates sheet 0 (by constructor <;> decide)) :
    NamedEquivalent retained.value.name (mesh.vertices.valueAt entry.first entry.firstMember sheet).name :=
  (coordinates.source_equivalent sheet retained.original (by
    intro stage
    rewrite [retained.displacement_sample stage, point_zero]
    exact Gaussian.Basic.sub_self _) ⟨retained.geometric, retained.geometric_eq⟩)

/-- The edge's actual target endpoint program agrees at its same stored original forward sheet label.

The retained move's continued occurrence identifies the inverse reading.
Its existing target comparison and cached forward-label law recover the
same original target-fibre program.
-/
def target_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (sheet : Fin degree.value)
    (retained : Samples budget mesh bank entry member coordinates sheet 1 (by constructor <;> decide)) :
    NamedEquivalent retained.value.name
      (mesh.vertices.valueAt entry.last entry.lastMember (entry.matching.forward sheet)).name := by
  have compared := coordinates.move_equivalent entry.move sheet retained.original (by
    intro stage
    rewrite [retained.displacement_sample stage, point_one]
    rfl) ⟨retained.geometric, retained.geometric_eq⟩
  rewrite [← entry.matching_forward sheet] at compared
  exact compared

end Samples

/-- Read the same original positive-edge sheet corresponding to a supplied traversal's initial sheet. -/
@[expose] def sourceSheet (entry : Entry mesh.vertices) (reversed : Bool) (sheet : Fin degree.value) :
    Fin degree.value :=
  if reversed then entry.matching.backward sheet else sheet

/-- The signed incoming label recovers the same supplied positive-source sheet. -/
theorem sourceSheet_from_positive (entry : Entry mesh.vertices) (reversed : Bool)
    (sheet : Fin degree.value) :
    entry.sourceSheet reversed (if reversed then entry.matching.forward sheet else sheet) = sheet := by
  cases reversed with
  | false => rfl
  | true => exact entry.matching.backward_forward sheet

/-- The original signed traversal preserves distinct sheet labels through its stored matching.

Forward traversal retains the label directly. Reverse traversal uses the
same backward bijection, whose original forward inverse recovers it.
-/
theorem sourceSheet_injective (entry : Entry mesh.vertices) (reversed : Bool) :
    Function.Injective (entry.sourceSheet reversed) := by
  cases reversed with
  | false =>
    intro first last same
    exact same
  | true =>
    intro first last same
    change entry.matching.backward first = entry.matching.backward last at same
    have original := congrArg entry.matching.forward same
    exact (entry.matching.forward_backward first).symm.trans
      (original.trans (entry.matching.forward_backward last))

/-- Convert an oriented unit parameter to the same original positive-edge parameter. -/
@[expose] def orientedTime (reversed : Bool) (time : Fraction.Rational) : Fraction.Rational :=
  if reversed then 1 - time else time

/-- Reversing the original unit parameter keeps it in the same closed unit interval. -/
theorem orientedTime_inside (reversed : Bool) {time : Fraction.Rational} (inside : 0 ≤ time ∧ time ≤ 1) :
    0 ≤ orientedTime reversed time ∧ orientedTime reversed time ≤ 1 := by
  cases reversed with
  | false => exact inside
  | true =>
      exact ⟨Order.Arithmetic.sub_nonneg_direct inside.2,
        (Order.Arithmetic.sub_le_sub_left_direct inside.1 1).trans_eq
          (show (1 : Fraction.Rational) - 0 = 1 by decide)⟩

/-- The same retained edge's base point in its selected traversal orientation. -/
@[expose] def signedPoint (entry : Entry mesh.vertices) (reversed : Bool) (time : Fraction.Rational) :
    Gaussian.Basic.Canonical :=
  entry.point (orientedTime reversed time)

/-- Oriented parameterization uses exactly the retained signed coordinate endpoints. -/
theorem signedPoint_eq (entry : Entry mesh.vertices) (reversed : Bool) (time : Fraction.Rational) :
    entry.signedPoint reversed time = Affine.line (signedKey entry reversed).1
      ((signedKey entry reversed).2 - (signedKey entry reversed).1) time := by
  cases reversed with
  | false => rfl
  | true => exact Affine.Segment.line_reverse entry.last entry.first time

/-- Original edge samples read in either traversal orientation using the same inverse bank and cached label inverse. -/
abbrev SignedSamples (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (reversed : Bool) (sheet : Fin degree.value) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  Samples budget mesh bank entry member coordinates (entry.sourceSheet reversed sheet) (orientedTime reversed time)
    (orientedTime_inside reversed inside)

/-- Construct an oriented original edge program from the same retained positive-edge inverse bank. -/
def signedSamples (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (reversed : Bool) (sheet : Fin degree.value) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    SignedSamples budget mesh bank entry member coordinates reversed sheet time inside :=
  samples budget mesh bank entry member coordinates (entry.sourceSheet reversed sheet) (orientedTime reversed time)
    (orientedTime_inside reversed inside)

namespace SignedSamples

/-- A supplied power program of the actual oriented output agrees with its same exact signed curve target. -/
def power_equation {bank : EdgeBank mesh} {entry : Entry mesh.vertices} {member : entry ∈ bank.entries}
    {coordinates : Coordinates mesh entry} {reversed : Bool} {sheet : Fin degree.value} {time : Fraction.Rational}
    {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : SignedSamples budget mesh bank entry member coordinates reversed sheet time inside)
    (power : GeometricApproximation)
    (powerLaw : ∀ stage, power.sample stage = retained.geometric.sample stage ^ degree.value) :
    NamedEquivalent power.toApproximation.toNamed
      (Name.Basic.Named.exact (polynomial.eval (entry.signedPoint reversed time))) :=
  Samples.power_equation retained power powerLaw

/-- The actual oriented program satisfies the original curve equation on its same signed affine base point. -/
def curve_equation {bank : EdgeBank mesh} {entry : Entry mesh.vertices} {member : entry ∈ bank.entries}
    {coordinates : Coordinates mesh entry} {reversed : Bool} {sheet : Fin degree.value} {time : Fraction.Rational}
    {inside : 0 ≤ time ∧ time ≤ 1}
    (retained : SignedSamples budget mesh bank entry member coordinates reversed sheet time inside) :
    NamedEquivalent (Name.Coherent.Power.namedPower retained.value degree.value).name
      (Name.Basic.Named.exact (polynomial.eval (entry.signedPoint reversed time))) :=
  Samples.curve_equation retained

/-- The oriented source program recovers its original supplied sheet at the same signed coordinate endpoint.

Reverse traversal uses the original target comparison on the cached
inverse label. Its retained bijection law recovers the supplied source
sheet without another matching or classification.
-/
def source_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (reversed : Bool) (sheet : Fin degree.value)
    (retained : SignedSamples budget mesh bank entry member coordinates reversed sheet 0 (by constructor <;> decide)) :
    NamedEquivalent retained.value.name
      (mesh.vertices.valueAt (signedKey entry reversed).1 (entry.signedFirstMember reversed) sheet).name := by
  cases reversed with
  | false => exact Samples.source_equivalent budget mesh bank entry member coordinates sheet retained
  | true =>
      have compared := Samples.target_equivalent budget mesh bank entry member coordinates
        (entry.matching.backward sheet) retained
      rewrite [entry.matching.forward_backward sheet] at compared
      exact compared

/-- The oriented target program recovers the original signed move's cached forward target sheet.

Forward traversal uses the original target comparison. Reverse traversal
reads the original source on the same cached inverse label; both cases
retain the signed coordinate and original target-sheet action.
-/
def target_equivalent (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (entry : Entry mesh.vertices) (member : entry ∈ bank.entries) (coordinates : Coordinates mesh entry)
    (reversed : Bool) (sheet : Fin degree.value)
    (retained : SignedSamples budget mesh bank entry member coordinates reversed sheet 1 (by constructor <;> decide)) :
    NamedEquivalent retained.value.name (mesh.vertices.valueAt (signedKey entry reversed).2
      (entry.signedLastMember reversed) ((signedMatching entry reversed).forward sheet)).name := by
  cases reversed with
  | false => exact Samples.target_equivalent budget mesh bank entry member coordinates sheet retained
  | true =>
      exact Samples.source_equivalent budget mesh bank entry member coordinates (entry.matching.backward sheet) retained

end SignedSamples

end Entry

end Mesh.EdgeBank

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget
