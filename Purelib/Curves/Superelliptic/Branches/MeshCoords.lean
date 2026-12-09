module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.Data.Gaussian.Power.Bounds
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Field
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Rational.Box.Bounds


import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates

import Purelib.RootIsolation.Power.Frame.Preparation.Segment

public import Purelib.Curves.Superelliptic.Branches.Mesh.Sewing
public import Purelib.Curves.Superelliptic.Branches.Mesh.Corners
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.Curves.Superelliptic.Branches.Mesh
import Purelib.Curves.Superelliptic.Charts.Branch
import Purelib.Curves.Superelliptic.Branches.Grid
import Purelib.Curves.Superelliptic.Branches.Punctures
import Purelib.RootIsolation.Power.Grid.FrameBank
import Purelib.RootIsolation.Power.Grid.EdgeBank
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Mesh
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.Approximation.Gaussian.Geometric
import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Tactic.Ring

open Purelib.Approximation.Rational
open Purelib.Data.Rat.Fraction

/-!
# Curve programs on the original signed exterior occurrences

Each bounded occurrence retains its actual signed move and original face.
Its inverse bank uses that face's stored budget and refined mesh. Every
unit parameter consumes the same bank and move membership, retaining the
actual input, displacement, point coordinate and output sample program.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors

open Purelib
open Purelib.RootIsolation.Power.Frame.Preparation renaming Budget -> ScalarBudget
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg normSq_eq_zero)
open Purelib.Data.Gaussian.Power.Bounds
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank (Entry)
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Rational.Geometric
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_antitone quarterRadius_eq_mul_pow)

variable {chosenDepth : Nat}

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth} {exteriors : Exteriors refined}

namespace Occurrence

/-- The original source inverse bank of the same retained positive move underlying a signed occurrence. -/
abbrev Coordinates (occurrence : exteriors.Occurrence) : Type 1 :=
  Entry.Coordinates (refined.mesh occurrence.face) occurrence.entry.1

namespace Coordinates

/-- Prepare an occurrence's inverse bank using its actual original cell budget and retained refined mesh.

The two depth floors retain the original numerical budget. The actual
cell bank and refinement are passed as data, so no preparation is
reconstructed from a dependent type.
-/
def ofOccurrence (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    {exteriors : Exteriors refined} (occurrence : exteriors.Occurrence) : Coordinates occurrence :=
  let original := cells.get occurrence.face
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  let mesh := refined.mesh occurrence.face
  Entry.Coordinates.ofEntry budget mesh occurrence.entry.1 mesh.atLeastTwo

/-- Read the original inverse source box at the actual positive-edge label of a signed sheet.

The signed occurrence and its retained coordinate bank remain value
arguments. Reversal uses the same stored backward matching as the original
signed sample program, so this view retains the original frame owner.
-/
@[expose] def sourceBox (occurrence : exteriors.Occurrence) (coordinates : Coordinates occurrence)
    (sheet : Fin degree.value) : Geometry.Rational.Box :=
  (coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)).state.box

/-- The signed source-box view reads the same original inverse and original transported sheet label. -/
theorem sourceBox_eq (occurrence : exteriors.Occurrence) (coordinates : Coordinates occurrence)
    (sheet : Fin degree.value) :
    sourceBox occurrence coordinates sheet =
      (coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 sheet)).state.box := rfl

/-- Different signed sheet labels retain separated original inverse source boxes on the same occurrence.

The positive-edge source frame has separated initial root boxes. Its exact
inverse-state identity and the original matching's inverse law preserve
that separation for either signed traversal direction.
-/
theorem sourceBox_separated (occurrence : exteriors.Occurrence) (coordinates : Coordinates occurrence)
    {first last : Fin degree.value} (different : first ≠ last) :
    (sourceBox occurrence coordinates first).Separated (sourceBox occurrence coordinates last) := by
  have labels : occurrence.entry.1.sourceSheet occurrence.entry.2 first ≠
      occurrence.entry.1.sourceSheet occurrence.entry.2 last := by
    intro same
    exact different (occurrence.entry.1.sourceSheet_injective occurrence.entry.2 same)
  change (coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 first)).state.box.Separated
    (coordinates.inverse (occurrence.entry.1.sourceSheet occurrence.entry.2 last)).state.box
  exact ScalarBudget.FibreAt.Coordinates.source_boxes_separated coordinates labels

end Coordinates

/-- The original signed exterior occurrence's affine base point at a rational parameter. -/
@[expose] def point (occurrence : exteriors.Occurrence) (time : Fraction.Rational) : Gaussian.Basic.Canonical :=
  occurrence.entry.1.signedPoint occurrence.entry.2 time

/-- The same signed base point uses the original cached occurrence's exact ordered endpoints. -/
theorem point_eq (occurrence : exteriors.Occurrence) (time : Fraction.Rational) :
    occurrence.point time = Geometry.Rational.Affine.line occurrence.key.1
      (occurrence.key.2 - occurrence.key.1) time :=
  occurrence.entry.1.signedPoint_eq occurrence.entry.2 time

/-- The cached cell slope times the same signed edge's endpoint quadrance. -/
@[expose] def movementScale (occurrence : exteriors.Occurrence) : Fraction.Rational :=
  (cells.get occurrence.face).budget.baseLipschitz * Gaussian.Norm.Basic.normSq (occurrence.key.2 - occurrence.key.1)

/-- The original cell's positive slope and endpoint quadrance make its edge movement scale nonnegative. -/
theorem movementScale_nonneg (occurrence : exteriors.Occurrence) : 0 ≤ occurrence.movementScale := by
  have slope : 0 < (cells.get occurrence.face).budget.baseLipschitz := by
    rewrite [(cells.get occurrence.face).budget.baseLipschitz_eq]
    exact Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos _ _
  exact Order.Arithmetic.mul_nonneg_direct slope.le (Gaussian.Norm.Basic.normSq_nonneg _)

/-- The common derivative margin of the original source inverse bank on this signed occurrence. -/
@[expose] def derivativeMargin (occurrence : exteriors.Occurrence) : Fraction.Rational :=
  Segment.margin (cells.get occurrence.face).budget.source

/-- The original cleared-cell preparation gives the same signed occurrence a positive derivative margin. -/
theorem derivativeMargin_positive (occurrence : exteriors.Occurrence) : 0 < occurrence.derivativeMargin :=
  Segment.margin_positive (cells.get occurrence.face).budget.source

/-- The original derivative margin of every signed occurrence is bounded by one. -/
theorem derivativeMargin_le_one (occurrence : exteriors.Occurrence) : occurrence.derivativeMargin ≤ 1 :=
  (Fraction.Order.Basic.min_le_left _ _).trans (by decide : (1 / 8 : Fraction.Rational) ≤ 1)

set_option genInjectivity false in
/-- Cached spatial and residual payments for approximating one original signed edge to a positive squared accuracy.

The original occurrence remains the owner. Its retained slope and derivative
margin compute one common allowance; a dyadic depth and sample stage pay
that allowance independently. No inverse cache or root program is rebuilt.
-/
structure Sampling (occurrence : exteriors.Occurrence) (target : Fraction.Rational) (start : Nat) : Type where
  /-- The retained squared movement scale of the signed edge. -/
  scaleData : {value : Fraction.Rational // value = occurrence.movementScale}
  /-- The retained derivative margin of the original source inverse. -/
  marginData : {value : Fraction.Rational // value = occurrence.derivativeMargin}
  /-- The retained positive common allowance paid by spatial and residual refinement. -/
  allowanceData : {value : Fraction.Rational // value = target * marginData.val / 64}
  /-- The retained finite dyadic depth paying the spatial movement allowance. -/
  depthData : {depth : Nat // quarterRadius scaleData.val depth < allowanceData.val}
  /-- The retained sample stage respecting the start floor and paying the residual allowance. -/
  stageData : {stage : Nat // start ≤ stage ∧ quarterRadius 1 stage < allowanceData.val}

namespace Sampling

variable {occurrence : exteriors.Occurrence} {target : Fraction.Rational} {start : Nat}

/-- Read the signed edge's cached squared movement scale. -/
@[expose] def scale (sampling : Sampling occurrence target start) : Fraction.Rational := sampling.scaleData.val

/-- The stored movement scale belongs to the same original signed occurrence. -/
theorem scale_eq (sampling : Sampling occurrence target start) : sampling.scale = occurrence.movementScale :=
  sampling.scaleData.property

/-- Read the original source inverse's retained derivative margin. -/
@[expose] def margin (sampling : Sampling occurrence target start) : Fraction.Rational := sampling.marginData.val

/-- The stored derivative margin belongs to the same original signed occurrence. -/
theorem margin_eq (sampling : Sampling occurrence target start) : sampling.margin = occurrence.derivativeMargin :=
  sampling.marginData.property

/-- Read the common positive allowance paid by both spatial and residual refinement. -/
@[expose] def allowance (sampling : Sampling occurrence target start) : Fraction.Rational := sampling.allowanceData.val

/-- The retained allowance is one sixty-fourth of the actual target times the original derivative margin. -/
theorem allowance_eq (sampling : Sampling occurrence target start) :
    sampling.allowance = target * sampling.margin / 64 := sampling.allowanceData.property

/-- The displayed sampling allowance is positive when both of its scalar factors are positive. -/
private theorem allowance_positive_of_factors (target margin : Fraction.Rational)
    (positive : 0 < target) (marginPositive : 0 < margin) : 0 < target * margin / 64 :=
  Fraction.Order.Field.div_pos_direct (Order.Arithmetic.mul_pos_direct positive marginPositive)
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))

/-- A positive requested accuracy makes the retained common allowance positive. -/
theorem allowance_positive (sampling : Sampling occurrence target start) (positive : 0 < target) :
    0 < sampling.allowance := by
  rewrite [sampling.allowance_eq, sampling.margin_eq]
  exact allowance_positive_of_factors target occurrence.derivativeMargin positive occurrence.derivativeMargin_positive

/-- The retained residual allowance is no larger than its same positive requested squared accuracy. -/
theorem allowance_le (sampling : Sampling occurrence target start) (positive : 0 < target) :
    sampling.allowance ≤ target := by
  rewrite [sampling.allowance_eq]
  apply (Fraction.Order.Field.div_le_iff_pos
    (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide))).mpr
  exact Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (sampling.margin_eq.trans_le (occurrence.derivativeMargin_le_one.trans
      (Fraction.Cast.Order.natCast_le_direct (m := 1) (n := 64) (by decide)))) positive.le

/-- Read the finite dyadic depth paying the original edge's spatial allowance. -/
@[expose] def depth (sampling : Sampling occurrence target start) : Nat := sampling.depthData.val

/-- The stored dyadic depth pays the same cached movement allowance. -/
theorem depth_paid (sampling : Sampling occurrence target start) :
    quarterRadius sampling.scale sampling.depth < sampling.allowance := sampling.depthData.property

/-- Read the common original sample stage paying both inverse residuals. -/
@[expose] def stage (sampling : Sampling occurrence target start) : Nat := sampling.stageData.val

/-- The retained sample stage respects the original starting request. -/
theorem stage_ge (sampling : Sampling occurrence target start) : start ≤ sampling.stage :=
  sampling.stageData.property.1

/-- The stored sample stage pays the same cached residual allowance. -/
theorem stage_paid (sampling : Sampling occurrence target start) :
    quarterRadius 1 sampling.stage < sampling.allowance := sampling.stageData.property.2

/-- Compute spatial and residual refinement once from the original signed edge's cached numerical data. -/
def ofOccurrence (occurrence : exteriors.Occurrence) (target : Fraction.Rational) (positive : 0 < target)
    (start : Nat) : Sampling occurrence target start :=
  let scale := occurrence.movementScale
  let margin := occurrence.derivativeMargin
  let allowance := target * margin / 64
  have allowancePositive : 0 < allowance :=
    allowance_positive_of_factors target margin positive occurrence.derivativeMargin_positive
  let depth := Search.firstQuarterBelow scale 0 allowance
  let stage := Search.firstQuarterBelow 1 start allowance
  ⟨⟨scale, rfl⟩, ⟨margin, rfl⟩, ⟨allowance, rfl⟩,
    ⟨depth, Search.firstQuarterBelow_accurate scale occurrence.movementScale_nonneg 0 allowance allowancePositive⟩,
    ⟨stage, Search.firstQuarterBelow_ge 1 start allowance,
      Search.firstQuarterBelow_accurate 1 (by decide) start allowance allowancePositive⟩⟩

end Sampling

/-- The original signed move's exact retained coordinate samples at one unit parameter and source sheet. -/
abbrev Samples (occurrence : exteriors.Occurrence) (coordinates : Coordinates occurrence)
    (sheet : Fin degree.value) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) : Type 1 :=
  Entry.SignedSamples
    ((cells.get occurrence.face).budget.withDepthFloor (cells.get occurrence.face).comparison.floor
      |>.withDepthFloor chosenDepth)
    (refined.mesh occurrence.face) (refined.moves occurrence.face) occurrence.entry.1 occurrence.bank_member
    coordinates occurrence.entry.2 sheet time inside

/-- Construct an actual signed occurrence program from its same cached inverse bank and retained mesh parents. -/
def samples (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth) {exteriors : Exteriors refined}
    (occurrence : exteriors.Occurrence) (coordinates : Coordinates occurrence)
    (sheet : Fin degree.value) (time : Fraction.Rational) (inside : 0 ≤ time ∧ time ≤ 1) :
    Samples occurrence coordinates sheet time inside :=
  let original := cells.get occurrence.face
  let budget := original.budget.withDepthFloor original.comparison.floor |>.withDepthFloor chosenDepth
  Entry.signedSamples budget (refined.mesh occurrence.face) (refined.moves occurrence.face)
    occurrence.entry.1 occurrence.bank_member coordinates occurrence.entry.2 sheet time inside

namespace Samples

variable {occurrence : exteriors.Occurrence} {coordinates : Coordinates occurrence}
  {sheet : Fin degree.value} {time : Fraction.Rational} {inside : 0 ≤ time ∧ time ≤ 1}

/-- Read the same exact affine input retained by the original signed occurrence's point cache. -/
@[expose] def input (retained : Samples occurrence coordinates sheet time inside) : GeometricApproximation :=
  Entry.Samples.input (bank := refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Entry.orientedTime_inside occurrence.entry.2 inside) retained

/-- Every retained affine input sample is the actual same original signed edge point. -/
theorem input_sample (retained : Samples occurrence coordinates sheet time inside) (stage : Nat) :
    retained.input.sample stage = occurrence.point time :=
  Entry.Samples.input_sample (bank := refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Entry.orientedTime_inside occurrence.entry.2 inside) retained stage

/-- Read the same original point coordinate retained by the signed occurrence's inverse program. -/
def coordinate (retained : Samples occurrence coordinates sheet time inside) :=
  Entry.Samples.coordinate (bank := refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Entry.orientedTime_inside occurrence.entry.2 inside) retained

/-- Read the identical geometric output stored by the original signed occurrence's point-coordinate cache. -/
@[expose] def geometric (retained : Samples occurrence coordinates sheet time inside) : GeometricApproximation :=
  Entry.Samples.geometric (bank := refined.moves occurrence.face) (member := occurrence.bank_member)
    (inside := Entry.orientedTime_inside occurrence.entry.2 inside) retained

/-- The actual signed point coordinate retains the exact original inverse source-frame box. -/
theorem source_box_eq (retained : Samples occurrence coordinates sheet time inside) :
    retained.coordinate.source.initial.box = Coordinates.sourceBox occurrence coordinates sheet :=
  Entry.Samples.source_box_eq retained

/-- The original bounded root-interior request at the same retained signed point coordinate. -/
abbrev InteriorRequest (retained : Samples occurrence coordinates sheet time inside) : Type :=
  Search.Selection 1 0 (CoherentRoot.scale retained.coordinate.source)

/-- Every original signed output sample remains in its same original source-frame box. -/
theorem geometric_inside (retained : Samples occurrence coordinates sheet time inside) (stage : Nat) :
    (Coordinates.sourceBox occurrence coordinates sheet).Contains (retained.geometric.sample stage) :=
  Entry.Samples.geometric_inside retained stage

/-- Compute one retained request entering this signed program's original strict point box. -/
def interiorRequest (retained : Samples occurrence coordinates sheet time inside) :
    InteriorRequest retained := Entry.Samples.interiorRequest retained

/-- The first cached point box belongs strictly to the same original signed source-frame box. -/
theorem first_state_strict (retained : Samples occurrence coordinates sheet time inside) :
    (retained.coordinate.state 1).box.StrictInterior (Coordinates.sourceBox occurrence coordinates sheet) :=
  Entry.Samples.first_state_strict retained

/-- Every paid later signed output sample lies in that same first cached strict point box. -/
theorem geometric_inside_first_state (retained : Samples occurrence coordinates sheet time inside)
    (request : InteriorRequest retained)
    {stage : Nat} (later : request.stage ≤ stage) :
    (retained.coordinate.state 1).box.Contains (retained.geometric.sample stage) :=
  Entry.Samples.geometric_inside_first_state retained request later

/-- A point within the retained strict-box budget of a paid signed reading stays in its original sheet box. -/
theorem source_contains_of_near (retained : Samples occurrence coordinates sheet time inside)
    (request : InteriorRequest retained) {stage : Nat} (later : request.stage ≤ stage)
    {point : Gaussian.Basic.Canonical}
    (near : Gaussian.Norm.Basic.normSq (point - retained.geometric.sample stage) ≤
      retained.coordinate.interiorClearance) : (Coordinates.sourceBox occurrence coordinates sheet).Contains point :=
  Entry.Samples.source_contains_of_near retained request later near

/-- Read the coherent value of the same original cached occurrence output. -/
@[expose] def value (retained : Samples occurrence coordinates sheet time inside) : CoherentNamed :=
  CoherentNamed.ofApproximation retained.geometric.toApproximation

/-- Every original signed output sample pays its retained curve-power residual at the same sample stage. -/
theorem curve_residual (retained : Samples occurrence coordinates sheet time inside) (stage : Nat) :
    Gaussian.Norm.Basic.normSq (retained.geometric.sample stage ^ degree.value -
      curve.polynomial.eval (occurrence.point time)) ≤ quarterRadius 1 stage :=
  Entry.Samples.curve_residual retained stage

/-- The actual signed parameter programs have a uniform movement bound at independent original sample stages.

The same original inverse occurrence supplies both readings. Its cached
cell slope, actual directed endpoint difference and retained derivative
margin control the squared parameter displacement and both residuals.
-/
theorem movement_bound {otherTime : Fraction.Rational} {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Samples occurrence coordinates sheet time inside)
    (second : Samples occurrence coordinates sheet otherTime otherInside) (firstIndex secondIndex : Nat) :
    Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex - second.geometric.sample secondIndex) ≤
      16 * (occurrence.movementScale * (time - otherTime) ^ 2 +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) / occurrence.derivativeMargin := by
  have bound := Entry.Samples.movement_bound (bank := refined.moves occurrence.face)
    (member := occurrence.bank_member) (inside := Entry.orientedTime_inside occurrence.entry.2 inside)
    (otherInside := Entry.orientedTime_inside occurrence.entry.2 otherInside) first second firstIndex secondIndex
  change Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex - second.geometric.sample secondIndex) ≤
    16 * ((cells.get occurrence.face).budget.baseLipschitz *
      Gaussian.Norm.Basic.normSq (occurrence.point time - occurrence.point otherTime) +
        quarterRadius 1 firstIndex +
        quarterRadius 1 secondIndex) / occurrence.derivativeMargin at bound
  rewrite [occurrence.point_eq, occurrence.point_eq, Geometry.Rational.Affine.normSq_line_sub] at bound
  exact bound.trans_eq (congrArg (fun movement =>
    16 * (movement + quarterRadius 1 firstIndex +
      quarterRadius 1 secondIndex) / occurrence.derivativeMargin)
    (Fraction.Field.mul_assoc _ _ _).symm)

/-- Normalized powers of two actual signed readings have a uniform spatial and two-residual bound.

Both outputs retain the same original inverse occurrence and source box.
The supplied positive quadrance floor controls both reciprocal spatial
powers. The original edge movement bound controls the numerator powers,
including their independent reading indices; no resampled power program
or replacement point coordinate is constructed.
-/
theorem normalized_power_movement_bound
    {otherTime : Fraction.Rational} {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Samples occurrence coordinates sheet time inside)
    (second : Samples occurrence coordinates sheet otherTime otherInside)
    (numeratorPower denominatorPower firstIndex secondIndex : Nat)
    {inputBound lowerSq : Fraction.Rational} (inputNonnegative : 0 ≤ inputBound)
    (lowerPositive : 0 < lowerSq)
    (firstUpper : normSq (occurrence.point time) ≤ inputBound)
    (secondUpper : normSq (occurrence.point otherTime) ≤ inputBound)
    (firstLower : lowerSq ≤ normSq (occurrence.point time))
    (secondLower : lowerSq ≤ normSq (occurrence.point otherTime)) :
    normSq (first.geometric.sample firstIndex ^ numeratorPower *
        (occurrence.point time ^ denominatorPower)⁻¹ -
      second.geometric.sample secondIndex ^ numeratorPower *
        (occurrence.point otherTime ^ denominatorPower)⁻¹) ≤
      2 * ((Coordinates.sourceBox occurrence coordinates sheet).normSqBound ^ numeratorPower *
          (inverseSlope inputBound lowerSq denominatorPower *
            normSq (occurrence.point time - occurrence.point otherTime)) +
        (ApproximationQuotientVariation.powerSlope
            (Coordinates.sourceBox occurrence coordinates sheet).normSqBound numeratorPower *
          (16 * (occurrence.movementScale * (time - otherTime) ^ 2 +
            quarterRadius 1 firstIndex + quarterRadius 1 secondIndex) / occurrence.derivativeMargin)) *
          (lowerSq ^ denominatorPower)⁻¹) := by
  let sourceBox := Coordinates.sourceBox occurrence coordinates sheet
  let firstPower : Gaussian.Basic.Canonical := first.geometric.sample firstIndex ^ numeratorPower
  let secondPower : Gaussian.Basic.Canonical := second.geometric.sample secondIndex ^ numeratorPower
  let firstScale : Gaussian.Basic.Canonical := (occurrence.point time ^ denominatorPower)⁻¹
  let secondScale : Gaussian.Basic.Canonical := (occurrence.point otherTime ^ denominatorPower)⁻¹
  have firstBound : normSq (first.geometric.sample firstIndex) ≤ sourceBox.normSqBound :=
    sourceBox.normSq_le_normSqBound (first.geometric_inside firstIndex)
  have secondBound : normSq (second.geometric.sample secondIndex) ≤ sourceBox.normSqBound :=
    sourceBox.normSq_le_normSqBound (second.geometric_inside secondIndex)
  have firstPowerBound : normSq firstPower ≤ sourceBox.normSqBound ^ numeratorPower :=
    (Gaussian.Power.normSq_pow _ _).trans_le
      (Order.Arithmetic.pow_le_pow_direct (normSq_nonneg _) firstBound numeratorPower)
  have powerMovement :=
    (ApproximationQuotientVariation.normSq_pow_sub_pow_le sourceBox.normSqBound_nonneg
      numeratorPower firstBound secondBound).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
          (first.movement_bound second firstIndex secondIndex)
          (ApproximationQuotientVariation.powerSlope_nonnegative sourceBox.normSqBound_nonneg numeratorPower))
  have scaleMovement := normSq_inv_sub_inv_le inputNonnegative lowerPositive denominatorPower
    firstUpper secondUpper firstLower secondLower
  have lastNonzero : occurrence.point otherTime ≠ 0 := by
    intro zero
    exact (lowerPositive.trans_le secondLower).ne' (normSq_eq_zero.mpr zero)
  have powerLower : lowerSq ^ denominatorPower ≤ normSq (occurrence.point otherTime ^ denominatorPower) :=
    (Order.Arithmetic.pow_le_pow_direct lowerPositive.le secondLower denominatorPower).trans_eq
      (Gaussian.Power.normSq_pow _ _).symm
  have reciprocalRead : normSq secondScale = (normSq (occurrence.point otherTime ^ denominatorPower))⁻¹ :=
    (congrArg normSq (Gaussian.Field.inv_eq _)).trans
      (Gaussian.Field.normSq_inv _ (Gaussian.Power.pow_ne_zero_direct _ lastNonzero denominatorPower))
  have scaleUpper : normSq secondScale ≤ (lowerSq ^ denominatorPower)⁻¹ :=
    reciprocalRead.trans_le (Fraction.Order.Field.inv_le_inv_of_pos_direct
      (Order.Arithmetic.pow_pos_direct lowerPositive denominatorPower) powerLower)
  have firstTerm :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct scaleMovement (normSq_nonneg firstPower)).trans
      (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct firstPowerBound
        (Order.Arithmetic.mul_nonneg_direct
          (inverseSlope_nonnegative inputNonnegative lowerPositive denominatorPower) (normSq_nonneg _)))
  have secondTerm :=
    (Order.Arithmetic.mul_le_mul_of_nonneg_right_direct powerMovement
      (normSq_nonneg secondScale)).trans
        (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct scaleUpper
          ((normSq_nonneg (firstPower - secondPower)).trans powerMovement))
  have terms := Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Order.Arithmetic.add_le_add_direct firstTerm secondTerm)
    (show (0 : Fraction.Rational) ≤ 2 by decide)
  have identity : firstPower * firstScale - secondPower * secondScale =
      firstPower * (firstScale - secondScale) + (firstPower - secondPower) * secondScale := by ring1
  have triangle := Gaussian.Norm.Bounds.normSq_add_le_two
    (firstPower * (firstScale - secondScale)) ((firstPower - secondPower) * secondScale)
  rewrite [Gaussian.Norm.Basic.normSq_mul, Gaussian.Norm.Basic.normSq_mul] at triangle
  change normSq (firstPower * firstScale - secondPower * secondScale) ≤ _
  rewrite [identity]
  exact triangle.trans terms

/-- The original signed edge's finite sampling preparation pays a uniform comparison at all later sample stages.

The spatial interval may be refined further and the two actual readings
may use independent later indices. Both original inverse residuals and
the cached polynomial variation remain within the same requested accuracy.
-/
theorem movement_lt {otherTime : Fraction.Rational} {otherInside : 0 ≤ otherTime ∧ otherTime ≤ 1}
    (first : Samples occurrence coordinates sheet time inside)
    (second : Samples occurrence coordinates sheet otherTime otherInside)
    {target : Fraction.Rational} {start depth firstIndex secondIndex : Nat}
    (sampling : Sampling occurrence target start) (positive : 0 < target) (refined : sampling.depth ≤ depth)
    (small : (time - otherTime) ^ 2 ≤ quarterRadius 1 depth)
    (firstLater : sampling.stage ≤ firstIndex) (secondLater : sampling.stage ≤ secondIndex) :
    Gaussian.Norm.Basic.normSq (first.geometric.sample firstIndex - second.geometric.sample secondIndex) <
      target := by
  have scaleNonnegative := sampling.scale_eq.symm ▸ occurrence.movementScale_nonneg
  have spatial := (Order.Arithmetic.mul_le_mul_of_nonneg_left_direct small
    occurrence.movementScale_nonneg).trans_eq
      (show occurrence.movementScale * quarterRadius 1 depth = quarterRadius sampling.scale depth by
        rewrite [sampling.scale_eq, quarterRadius_eq_mul_pow, quarterRadius_eq_mul_pow,
          Fraction.Field.one_mul]
        rfl)
  have spacePaid := spatial.trans_lt
    ((quarterRadius_antitone scaleNonnegative refined).trans_lt sampling.depth_paid)
  have firstPaid := (quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide) firstLater).trans_lt
    sampling.stage_paid
  have secondPaid := (quarterRadius_antitone (show (0 : Fraction.Rational) ≤ 1 by decide) secondLater).trans_lt
    sampling.stage_paid
  have total := Order.Arithmetic.add_le_add_direct
    (Order.Arithmetic.add_le_add_direct spacePaid.le firstPaid.le) secondPaid.le
  have more : sampling.allowance + sampling.allowance + sampling.allowance < 4 * sampling.allowance :=
    (show sampling.allowance + sampling.allowance + sampling.allowance = 3 * sampling.allowance by ring1).trans_lt
      (Order.Arithmetic.mul_lt_mul_of_pos_right_direct (by decide)
        (sampling.allowance_positive positive))
  have numerator := Order.Arithmetic.mul_lt_mul_of_pos_left_direct
    (show (0 : Fraction.Rational) < 16 by decide) (total.trans_lt more)
  have payment : 16 * (4 * sampling.allowance) = target * occurrence.derivativeMargin := by
    calc
      16 * (4 * sampling.allowance) = sampling.allowance * 64 := by ring1
      _ = target * sampling.margin := by
        rewrite [sampling.allowance_eq]
        exact Fraction.Field.div_mul_cancel_of_ne _ 64
          (Fraction.Cast.Order.natCast_pos_direct (n := 64) (by decide)).ne'
      _ = target * occurrence.derivativeMargin := congrArg (fun margin => target * margin) sampling.margin_eq
  exact (first.movement_bound second firstIndex secondIndex).trans_lt
    ((Fraction.Order.Field.div_lt_iff_pos occurrence.derivativeMargin_positive).mpr
      (numerator.trans_eq payment))

/-- A supplied power of the same original occurrence output agrees with its actual signed curve target. -/
def power_equation (retained : Samples occurrence coordinates sheet time inside) (power : GeometricApproximation)
    (powerLaw : ∀ stage, power.sample stage = retained.geometric.sample stage ^ degree.value) :
    NamedEquivalent power.toApproximation.toNamed
      (Basic.Named.exact (curve.polynomial.eval (occurrence.point time))) :=
  Entry.SignedSamples.power_equation (bank := refined.moves occurrence.face)
    (member := occurrence.bank_member) (inside := inside) retained power powerLaw

end Samples

end Occurrence

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Corner

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation.Power.Frame.Preparation
open Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget (Mesh)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {chosenDepth sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {bank : BranchGrid neighborhoods higher}
  {faces : PuncturedFaces bank} {degree : Nat.Positive.RootDegree}
  {frames : RootIsolation.Power.Grid.FrameBank bank.grid degree}
  {edges : RootIsolation.Power.Grid.EdgeBank frames} {cells : faces.CellMeshes edges}
  {refined : Refinement cells chosenDepth}

/-- Actual signed endpoint programs in two retained cells agree through their original shared-corner transport.

The incoming label of the second cell is the original corner transport
of the first signed move's target label. Original grid-root comparisons
compare the two different local vertex banks, without replacing either
budget, mesh, inverse bank or sample family by a common cell owner.
-/
def endpoint_equivalent (cells : faces.CellMeshes edges) (refined : Refinement cells chosenDepth)
    (first last : refined.Corner) (same : first.point = last.point)
    (firstEntry : Mesh.EdgeBank.Entry (refined.mesh first.face).vertices)
    (lastEntry : Mesh.EdgeBank.Entry (refined.mesh last.face).vertices)
    (firstMember : firstEntry ∈ (refined.moves first.face).entries)
    (lastMember : lastEntry ∈ (refined.moves last.face).entries)
    (firstCoordinates : Mesh.EdgeBank.Entry.Coordinates (refined.mesh first.face) firstEntry)
    (lastCoordinates : Mesh.EdgeBank.Entry.Coordinates (refined.mesh last.face) lastEntry)
    (firstReversed lastReversed : Bool)
    (firstEnd : (Mesh.EdgeBank.signedKey firstEntry firstReversed).2 = first.point)
    (lastStart : (Mesh.EdgeBank.signedKey lastEntry lastReversed).1 = last.point) (initial : Fin degree.value)
    (firstSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get first.face).budget.withDepthFloor (cells.get first.face).comparison.floor
        |>.withDepthFloor chosenDepth)
      (refined.mesh first.face) (refined.moves first.face) firstEntry firstMember firstCoordinates firstReversed
      initial 1 (by constructor <;> decide))
    (lastSamples : Mesh.EdgeBank.Entry.SignedSamples
      ((cells.get last.face).budget.withDepthFloor (cells.get last.face).comparison.floor
        |>.withDepthFloor chosenDepth)
      (refined.mesh last.face) (refined.moves last.face) lastEntry lastMember lastCoordinates lastReversed
      ((first.transport last same).forward ((Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward initial))
      0 (by constructor <;> decide)) :
    NamedEquivalent
      (Mesh.EdgeBank.Entry.Samples.value (mesh := refined.mesh first.face) (bank := refined.moves first.face)
        (member := firstMember)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside firstReversed (time := 1) (by constructor <;> decide))
          firstSamples).name
      (Mesh.EdgeBank.Entry.Samples.value (mesh := refined.mesh last.face) (bank := refined.moves last.face)
        (member := lastMember)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside lastReversed (time := 0) (by constructor <;> decide))
          lastSamples).name := by
  let firstOriginal := cells.get first.face
  let lastOriginal := cells.get last.face
  let firstBudget := firstOriginal.budget.withDepthFloor firstOriginal.comparison.floor |>.withDepthFloor chosenDepth
  let lastBudget := lastOriginal.budget.withDepthFloor lastOriginal.comparison.floor |>.withDepthFloor chosenDepth
  let firstMesh := refined.mesh first.face
  let lastMesh := refined.mesh last.face
  let firstMoves := refined.moves first.face
  let lastMoves := refined.moves last.face
  let target := (Mesh.EdgeBank.signedMatching firstEntry firstReversed).forward initial
  let globalSheet := first.unlabel target
  let incoming := (first.transport last same).forward target
  let firstAt := Mesh.EdgeBank.Entry.SignedSamples.target_equivalent firstBudget firstMesh firstMoves firstEntry
    firstMember
    firstCoordinates firstReversed initial firstSamples
  let lastAt := Mesh.EdgeBank.Entry.SignedSamples.source_equivalent lastBudget lastMesh lastMoves lastEntry lastMember
    lastCoordinates lastReversed incoming lastSamples
  have firstIndexed := (congrArg CoherentNamed.name
    (firstMesh.vertices.value_index first.point first.member (first.label globalSheet))).trans
      (congrArg (fun label => (firstMesh.vertices.valueAt first.point first.member label).name)
        (first.label_unlabel target))
  have firstName := (congrArg CoherentNamed.name
    (firstMesh.vertices.valueAt_congr firstEnd (firstEntry.signedLastMember firstReversed) first.member target)).trans
      firstIndexed.symm
  have lastIndexed := (congrArg CoherentNamed.name
    (lastMesh.vertices.value_index last.point last.member (last.label globalSheet))).trans
      (congrArg (fun label => (lastMesh.vertices.valueAt last.point last.member label).name)
        (first.transport_forward last same target).symm)
  have lastName := lastIndexed.trans
    (congrArg CoherentNamed.name
      (lastMesh.vertices.valueAt_congr lastStart (lastEntry.signedFirstMember lastReversed)
        last.member incoming)).symm
  let corner := (first.index_compare last same globalSheet).transport firstName.symm lastName
  exact firstAt.trans (corner.trans lastAt.symm)

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.PuncturedFaces.CellMeshes.Refinement.Corner
