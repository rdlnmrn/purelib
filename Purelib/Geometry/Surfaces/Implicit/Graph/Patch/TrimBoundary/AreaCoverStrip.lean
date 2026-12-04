module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.TrimBoundary.AreaCoverRefinement
import Purelib.Geometry.Surfaces.Implicit.Curvature.Area.Patch.Trim.Cover
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Interval.Arithmetic.Width
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Fin.Check
import Purelib.Data.List.Flatten
import Purelib.Data.List.Fold
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.List.Map
import Purelib.Data.List.Membership
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Search
import Purelib.Tactic.Ring

/-! # Dyadic strip covers of undecided original trimmed area tags -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.AreaCover

open Purelib.Data.Fin (Check)
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_add_le_direct abs_neg_direct)
open Interval (Bounds)
open Interval.Bisection (parts leftHalf rightHalf midpoint)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Rational renaming Box → Rectangle
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {equation trim : Sparse Rational 3} {ambient : Box} {normal : Fin 3}
variable {patch : Patch equation ambient normal} {first : DerivativeRanges equation ambient}
variable {jet : PolynomialJet first} {grid : Quadrature} {heightDepth count : Nat}
variable {mesh : Mesh patch.parameterBox}
variable {area : AreaReading patch trim jet grid heightDepth mesh}
variable {bank : Fin count → ChartArc equation trim}

set_option genInjectivity false in
/-- A diagonal margin and bounds on original trim widths and graph residuals per half-power. -/
public structure StripScales where
  /-- The upper scale of the actual spatial mesh diagonals. -/
  diagonal : Rational
  /-- Enlargement of the original cover is nonnegative. -/
  diagonal_nonneg : 0 ≤ diagonal
  /-- The original G interval widths, measured in units of the dyadic half-power. -/
  trimWidth : Rational
  /-- The original F residuals at the retained lower brackets in the same units. -/
  graphResidual : Rational

set_option genInjectivity false in
/-- The same retained original stage supplies both variation bounds and actual mesh fineness. -/
public structure StripStage (scales : StripScales) (rounds : Nat)
    (area : AreaReading patch trim jet grid heightDepth mesh) : Prop where
  /-- The real original mesh has sufficiently small squared diagonals. -/
  fine : mesh.Fine ((scales.diagonal * (1 / 2 : Rational) ^ rounds) ^ 2)
  /-- Every actual undecided original trim interval has the prescribed width. -/
  trim_paid : ∀ index : Fin area.cells.length, (area.cells.get index).item.unresolved = true →
    (area.cells.get index).item.trimRange.range.width ≤ scales.trimWidth * (1 / 2 : Rational) ^ rounds
  /-- The original finite selected height point pays the actual graph residual. -/
  graph_paid : ∀ index : Fin area.cells.length, (area.cells.get index).item.unresolved = true →
    Fraction.abs (equation.eval (area.cells.get index).item.height.point) ≤
      scales.graphResidual * (1 / 2 : Rational) ^ rounds

namespace StripStage

/-- The finite size of the original projected mesh is decidable by its existing cut tree. -/
private def fineDecidable (limit : Rational) : {box : Rectangle} → (mesh : Mesh box) → Decidable (mesh.Fine limit)
  | box, .leaf _ => inferInstanceAs (Decidable (box.diagonalSq ≤ limit))
  | _, .vertical _ _ left right =>
    letI := fineDecidable limit left
    letI := fineDecidable limit right
    inferInstanceAs (Decidable (left.Fine limit ∧ right.Fine limit))
  | _, .horizontal _ _ lower upper =>
    letI := fineDecidable limit lower
    letI := fineDecidable limit upper
    inferInstanceAs (Decidable (lower.Fine limit ∧ upper.Fine limit))

/-- The original selected height bracket already holds the exact graph residual magnitude. -/
private theorem residual_eq (leaf : AreaLeaf patch trim jet grid heightDepth) :
    Fraction.abs (equation.eval leaf.height.point) = Fraction.abs leaf.height.selected.lowerValue := by
  let base : Plane.Point Rational := ⟨leaf.tag.point.re, leaf.tag.point.im⟩
  let inside := patch.contains_tag_of_refines leaf.height.nested leaf.tag
  let fiber := patch.fiber base inside
  let clock := leaf.height.selected.interval.lower
  rw [leaf.height.point_eq, patch.liftAt_eq_fiber, ← leaf.height.selected_eq, leaf.height.selected.lower_eq]
  have same (sign : StrictSign (patch.tests.secants normal).range) :
      Fraction.abs (equation.eval (fiber.point clock)) =
        Fraction.abs ((patch.tests.secants normal).orientedEval (fiber := fiber) sign clock) := by
    cases sign with
    | positive positive => rw [AxisSecants.orientedEval_positive]
    | negative negative => rw [AxisSecants.orientedEval_negative, abs_neg_direct]
  exact same patch.orientation

/-- The unresolved row's two computed rates use the cached G range and cached lower F value. -/
@[expose] public def RowPaid (scales : StripScales) (rounds : Nat)
    (leaf : AreaLeaf patch trim jet grid heightDepth) : Prop :=
  leaf.unresolved = true →
    leaf.trimRange.range.width ≤ scales.trimWidth * (1 / 2 : Rational) ^ rounds ∧
      Fraction.abs leaf.height.selected.lowerValue ≤ scales.graphResidual * (1 / 2 : Rational) ^ rounds

set_option genInjectivity false in
/-- A finite stage test retains the exact original rate that failed or a certificate for the stage. -/
public inductive Outcome (scales : StripScales) (rounds : Nat)
    (area : AreaReading patch trim jet grid heightDepth mesh) where
  /-- The original mesh violates the submitted squared-diagonal bound. -/
  | tooCoarse (failed : ¬ mesh.Fine ((scales.diagonal * (1 / 2 : Rational) ^ rounds) ^ 2))
  /-- The exact original row did not meet its finite residual or range-width bound. -/
  | limited (index : Fin area.cells.length) (failed : ¬ RowPaid scales rounds (area.cells.get index).item)
  /-- The exact computed stage has both uniform bounds on every physical undecided tag. -/
  | ready (stage : StripStage scales rounds area)

/-- Check the actual input mesh and the two already retained rational readings of every undecided cell. -/
public def inspect (area : AreaReading patch trim jet grid heightDepth mesh) (scales : StripScales) (rounds : Nat) :
    Outcome scales rounds area := by
  letI := fineDecidable ((scales.diagonal * (1 / 2 : Rational) ^ rounds) ^ 2) mesh
  if fine : mesh.Fine ((scales.diagonal * (1 / 2 : Rational) ^ rounds) ^ 2) then
    letI (leaf : AreaLeaf patch trim jet grid heightDepth) : Decidable (RowPaid scales rounds leaf) := by
      unfold RowPaid
      infer_instance
    match Check.check (fun index => RowPaid scales rounds (area.cells.get index).item) with
    | .invalid index failed => exact .limited index failed
    | .valid paid =>
      exact .ready ⟨fine, fun index uncertain => (paid index uncertain).1,
        fun index uncertain => (residual_eq _) ▸ (paid index uncertain).2⟩
  else exact .tooCoarse fine

end StripStage

/-- The original arc's exact clock interval in the common chart coordinates. -/
public def clockSpan (arc : ChartArc equation trim) : Bounds :=
  arc.box.axis (clockAxis arc.normal arc.readingClock)

/-- The strip radius before dyadic rescaling, using the original arc's own strict directional slope. -/
public def stripRadius (scales : StripScales) (arc : ChartArc equation trim) : Rational :=
  let direction := arc.readingDirection
  let along := clockAxis arc.normal arc.readingClock
  max 0 ((scales.trimWidth + scales.trimWidth +
    (clockSpan arc).width * (arc.patch.trimSlopeRange direction.secants along).magnitude +
    (scales.graphResidual + scales.graphResidual) *
      (arc.patch.trimResidualRange direction.secants).magnitude) / direction.signed.margin)

/-- The exact finite dyadic parts cover each point of their original closed clock. -/
private theorem clockPart (rounds : Nat) (span : Bounds) {time : Rational}
    (inside : span.Contains time) : ∃ bin ∈ parts rounds span, bin.Contains time := by
  induction rounds generalizing span with
  | zero => exact ⟨span, .head _, inside⟩
  | succ preceding previous =>
    rw [Interval.Bisection.parts_split]
    by_cases before : time ≤ midpoint span
    · obtain ⟨bin, member, contained⟩ := previous (leftHalf span) ⟨inside.1, before⟩
      exact ⟨bin, Membership.mem_append.mpr (.inl member), contained⟩
    · obtain ⟨bin, member, contained⟩ := previous (rightHalf span)
        ⟨(Arithmetic.lt_of_not_ge_direct before).le, inside.2⟩
      exact ⟨bin, Membership.mem_append.mpr (.inr member), contained⟩

/-- A strip box uses the original clock interval and a radius about a retained solve coordinate. -/
private def bandBox (clock : Bool) (bin : Bounds) (center radius : Rational) (positive : 0 ≤ radius) : Rectangle :=
  let lower := center - radius
  let upper := center + radius
  have ordered : lower ≤ upper := by
    have first := (Arithmetic.sub_le_sub_left_direct positive center).trans_eq
      (show center - 0 = center by ring1)
    have last := (show center + 0 = center by ring1).symm.trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl center) positive)
    exact first.trans last
  if clock then ⟨bin.lower, bin.upper, lower, upper, bin.valid, ordered⟩
  else ⟨lower, upper, bin.lower, bin.upper, ordered, bin.valid⟩

variable (cover : AreaCover area bank)

/-- An accepted original tag is undecided, assigned to this exact arc, and in this original clock interval. -/
private def InBin (index : Fin count) (bin : Bounds) (row : Fin area.cells.length) : Prop :=
  ∃ uncertain : (area.cells.get row).item.unresolved = true,
    (cover.omissionChart row uncertain).val = index ∧
      bin.Contains ((area.cells.get row).item.height.point
        (clockAxis (bank index).normal (bank index).readingClock))

/-- Decide the bin predicate using the same retained finite row and assignment. -/
private def inBinDecidable (index : Fin count) (bin : Bounds) (row : Fin area.cells.length) :
    Decidable (InBin cover index bin row) := by
  unfold InBin
  if uncertain : (area.cells.get row).item.unresolved = true then
    let clock := clockAxis (bank index).normal (bank index).readingClock
    letI : Decidable (bin.Contains ((area.cells.get row).item.height.point clock)) := inferInstance
    if selected : (cover.omissionChart row uncertain).val = index ∧
        bin.Contains ((area.cells.get row).item.height.point clock) then
      exact isTrue ⟨uncertain, selected⟩
    else exact isFalse fun rejected => selected rejected.2
  else exact isFalse fun rejected => uncertain rejected.1

/-- Choose the first actual source tag of this occupied bin. -/
private def binRepresentative (index : Fin count) (bin : Bounds) :
    Option (Search.Occurrence (InBin cover index bin) (List.ofFn (fun row : Fin area.cells.length => row))) :=
  Search.firstOccurrence (InBin cover index bin) (inBinDecidable cover index bin) (List.ofFn fun row => row)

/-- Read the same original central solve coordinate when a bin is occupied. -/
private def binCenter (index : Fin count) (bin : Bounds) : Rational :=
  match binRepresentative cover index bin with
  | none => 0
  | some retained => (area.cells.get retained.entry).item.height.point
      (solvingAxis (bank index).normal (bank index).readingClock)

/-- Cover the original dyadic clock bins using the original selected arc and actual retained tags. -/
public def stripBoxes (scales : StripScales) (rounds : Nat) : List Rectangle :=
  (List.ofFn (fun index : Fin count => index)).flatMap fun index =>
    let arc := bank index
    let radius := stripRadius scales arc * (1 / 2 : Rational) ^ rounds
    let nonnegative := Arithmetic.mul_nonneg_direct (Basic.le_max_left _ _)
      (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) _)
    (parts rounds (clockSpan arc)).map fun bin =>
      bandBox arc.readingClock bin (binCenter cover index bin) radius nonnegative

/-- Two original uncertain tags in one bin stay within its paid scaled solve radius. -/
private theorem binGap {scales : StripScales} {rounds : Nat} (stage : StripStage scales rounds area)
    {index : Fin count} {bin : Bounds} (member : bin ∈ parts rounds (clockSpan (bank index)))
    {reference row : Fin area.cells.length}
    (first : InBin cover index bin reference) (next : InBin cover index bin row) :
    let arc := bank index
    let solve := solvingAxis arc.normal arc.readingClock
    Fraction.abs ((area.cells.get row).item.height.point solve -
      (area.cells.get reference).item.height.point solve) ≤
      stripRadius scales arc * (1 / 2 : Rational) ^ rounds := by
  obtain ⟨firstUncertain, firstOwner, firstClock⟩ := first
  obtain ⟨lastUncertain, lastOwner, lastClock⟩ := next
  let arc := bank index
  let dir := arc.readingDirection
  let along := clockAxis arc.normal arc.readingClock
  let p := (area.cells.get reference).item.height.point
  let q := (area.cells.get row).item.height.point
  let half := (1 / 2 : Rational) ^ rounds
  let margin := dir.signed.margin
  let clockRate := (arc.patch.trimSlopeRange dir.secants along).magnitude
  let residualRate := (arc.patch.trimResidualRange dir.secants).magnitude
  have restricted := cover.omission_solve_gap reference row firstUncertain lastUncertain
    (firstOwner.trans lastOwner.symm) (area.cells.get reference).item.height.point_inside
      (area.cells.get row).item.height.point_inside
  rw [firstOwner] at restricted
  have clockGap : Fraction.abs (q along - p along) ≤ (clockSpan arc).width * half :=
    (bin.abs_sub_le_width lastClock firstClock).trans_eq (Interval.Bisection.parts_width rounds _ member)
  have normalGap : Fraction.abs (equation.eval q - equation.eval p) ≤
      scales.graphResidual * half + scales.graphResidual * half := by
    rw [show equation.eval q - equation.eval p = equation.eval q + -equation.eval p by ring1]
    refine (abs_add_le_direct _ _).trans ?_
    rw [abs_neg_direct]
    exact Arithmetic.add_le_add_direct (stage.graph_paid row lastUncertain)
      (stage.graph_paid reference firstUncertain)
  refine restricted.trans ?_
  let numerator := scales.trimWidth * half + scales.trimWidth * half +
    (clockSpan arc).width * half * clockRate +
    (scales.graphResidual * half + scales.graphResidual * half) * residualRate
  let unscaled := scales.trimWidth + scales.trimWidth + (clockSpan arc).width * clockRate +
    (scales.graphResidual + scales.graphResidual) * residualRate
  calc
    _ ≤ numerator / margin := by
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      apply Arithmetic.mul_le_mul_of_nonneg_right_direct _ (Field.inv_pos_direct dir.signed.margin_pos).le
      exact Arithmetic.add_le_add_direct
        (Arithmetic.add_le_add_direct
          (Arithmetic.add_le_add_direct (stage.trim_paid row lastUncertain)
            (stage.trim_paid reference firstUncertain))
          (Arithmetic.mul_le_mul_of_nonneg_right_direct clockGap (Bounds.magnitude_nonneg _)))
        (Arithmetic.mul_le_mul_of_nonneg_right_direct normalGap (Bounds.magnitude_nonneg _))
    _ = (unscaled / margin) * half := by
      unfold numerator unscaled
      rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
      ring1
    _ ≤ _ := Arithmetic.mul_le_mul_of_nonneg_right_direct (Basic.le_max_right _ _)
      (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) _)

/-- A physical graph point's projected coordinates read its same actual retained leaf tag. -/
private theorem point_tag (row : AreaLeaf patch trim jet grid heightDepth) :
    row.height.point (graphAxes normal).t = row.tag.point.re ∧
      row.height.point (graphAxes normal).r = row.tag.point.im := by
  have projected : patch.project row.height.point = ⟨row.tag.point.re, row.tag.point.im⟩ := by
    rw [row.height.point_eq, patch.liftAt_project]
  exact ⟨congrArg Plane.Point.x projected, congrArg Plane.Point.y projected⟩

/-- A paid clock and solve displacement put the original graph tag in the assigned strip box. -/
private theorem tag_band (row : AreaLeaf patch trim jet grid heightDepth) (arc : ChartArc equation trim)
    (same : arc.normal = normal) (bin : Bounds) {center radius : Rational} (positive : 0 ≤ radius)
    (clock : bin.Contains (row.height.point (clockAxis arc.normal arc.readingClock)))
    (gap : Fraction.abs (row.height.point (solvingAxis arc.normal arc.readingClock) - center) ≤ radius) :
    (bandBox arc.readingClock bin center radius positive).Contains row.tag.point := by
  let x := row.height.point (solvingAxis arc.normal arc.readingClock)
  have upper : x ≤ center + radius := by
    have maximum := (Basic.le_max_left (x - center) (-(x - center))).trans gap
    have added := Arithmetic.add_le_add_right_direct maximum center
    exact (show x = (x - center) + center by ring1).trans_le (added.trans_eq (by ring1))
  have lower : center - radius ≤ x := by
    have maximum := (Basic.le_max_right (x - center) (-(x - center))).trans gap
    have added := Arithmetic.neg_le_neg_direct maximum
    have translated := Arithmetic.add_le_add_right_direct added center
    exact (show center - radius = -radius + center by ring1).trans_le (translated.trans_eq (by ring1))
  have limits : center - radius ≤ x ∧ x ≤ center + radius := ⟨lower, upper⟩
  rcases point_tag row with ⟨horizontal, vertical⟩
  unfold x at limits
  rw [same] at clock limits
  cases axis : arc.readingClock
  · rw [axis] at clock limits
    change bin.Contains (row.height.point (graphAxes normal).r) at clock
    change center - radius ≤ row.height.point (graphAxes normal).t ∧
      row.height.point (graphAxes normal).t ≤ center + radius at limits
    rw [vertical] at clock
    rw [horizontal] at limits
    exact ⟨limits.1, limits.2, clock.1, clock.2⟩
  · rw [axis] at clock limits
    change bin.Contains (row.height.point (graphAxes normal).t) at clock
    change center - radius ≤ row.height.point (graphAxes normal).r ∧
      row.height.point (graphAxes normal).r ≤ center + radius at limits
    rw [horizontal] at clock
    rw [vertical] at limits
    exact ⟨clock.1, clock.2, limits.1, limits.2⟩

/-- Every undecided retained tag is covered by the generated dyadic strip of its actual chart assignment. -/
public theorem unresolved_tag_in_strips {scales : StripScales} {rounds : Nat} (stage : StripStage scales rounds area)
    (row : Fin area.cells.length) (uncertain : (area.cells.get row).item.unresolved = true) :
    ∃ candidate ∈ stripBoxes cover scales rounds, candidate.Contains (area.cells.get row).item.tag.point := by
  let index := (cover.omissionChart row uncertain).val
  let arc := bank index
  let sample := (area.cells.get row).item
  let point := sample.height.point
  have inChart : arc.box.Contains point := (cover.omissionChart row uncertain).property.1.contains
    sample.height.point_inside
  obtain ⟨bin, member, inBin⟩ := clockPart rounds (clockSpan arc)
    (inChart (clockAxis arc.normal arc.readingClock))
  have available : InBin cover index bin row := ⟨uncertain, rfl, inBin⟩
  let actual := Search.firstAccepted (InBin cover index bin) (inBinDecidable cover index bin)
    (List.ofFn fun row : Fin area.cells.length => row) ⟨row, OfFn.Basic.mem_ofFn.mpr ⟨row, rfl⟩, available⟩
  have saved : binRepresentative cover index bin = some actual.val := actual.property
  let radius := stripRadius scales arc * (1 / 2 : Rational) ^ rounds
  have nonnegative : 0 ≤ radius := Arithmetic.mul_nonneg_direct (Basic.le_max_left _ _)
    (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) _)
  let candidate := bandBox arc.readingClock bin (binCenter cover index bin) radius nonnegative
  refine ⟨candidate, ?_, ?_⟩
  · exact Flatten.mem_flatMap.mpr ⟨index, OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩,
      Map.mem_map.mpr ⟨bin, member, rfl⟩⟩
  · apply tag_band sample arc (cover.charts index).1 bin nonnegative inBin
    change Fraction.abs (point (solvingAxis arc.normal arc.readingClock) - binCenter cover index bin) ≤ _
    unfold binCenter
    rw [saved]
    exact binGap cover stage member actual.val.accepted available

/-- The enlarged proof box has the original clock width times the original enlarged solve width. -/
private theorem band_content (clock : Bool) (bin : Bounds) (center radius margin : Rational)
    (radiusNonneg : 0 ≤ radius) (marginNonneg : 0 ≤ margin) :
    Rectangle.Content.boxContent ((bandBox clock bin center radius radiusNonneg).enlarge margin marginNonneg) =
      (bin.width + 2 * margin) * (2 * radius + 2 * margin) := by
  cases clock
  · change ((center + radius + margin) - (center - radius - margin)) *
      ((bin.upper + margin) - (bin.lower - margin)) = _
    change _ = (bin.upper - bin.lower + 2 * margin) * (2 * radius + 2 * margin)
    ring1
  · change ((bin.upper + margin) - (bin.lower - margin)) *
      ((center + radius + margin) - (center - radius - margin)) = _
    change _ = (bin.upper - bin.lower + 2 * margin) * (2 * radius + 2 * margin)
    ring1

/-- The original displayed dyadic interval word has the exact doubled constant sum. -/
private theorem sum_part_constant (rounds : Nat) (span : Bounds) (value : Rational) :
    ((parts rounds span).map fun _ => value).sum = (2 : Rational) ^ rounds * value := by
  induction rounds generalizing span with
  | zero =>
    change value + 0 = (2 : Rational) ^ 0 * value
    rw [pow_zero]
    ring1
  | succ previous step =>
    rw [Interval.Bisection.parts_split, Map.map_append,
      Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc,
      step (leftHalf span), step (rightHalf span), pow_succ]
    ring1

/-- A weighted flattened list is the sum of each original inner word's weights. -/
private theorem sum_flatMap {α β : Type} (entries : α → List β) (weight : β → Rational) :
    ∀ word : List α, ((word.flatMap entries).map weight).sum =
      (word.map fun item => ((entries item).map weight).sum).sum
  | [] => rfl
  | entry :: remaining => by
    rw [Flatten.flatMap_cons, Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc]
    exact congrArg (((entries entry).map weight).sum + ·) (sum_flatMap entries weight remaining)

/-- The original arc contributes this enlarged strip area per unit dyadic half-power. -/
public def stripAreaCoefficient (scales : StripScales) (arc : ChartArc equation trim) : Rational :=
  ((clockSpan arc).width + 2 * scales.diagonal) * (2 * stripRadius scales arc + 2 * scales.diagonal)

/-- The complete original chart bank supplies the total area coefficient. -/
public def stripAreaScale (scales : StripScales) (bank : Fin count → ChartArc equation trim) : Rational :=
  (List.ofFn (fun index => stripAreaCoefficient scales (bank index))).sum

/-- All original enlarged strip coefficients are nonnegative. -/
public theorem stripAreaScale_nonneg (scales : StripScales) (bank : Fin count → ChartArc equation trim) :
    0 ≤ stripAreaScale scales bank := by
  unfold stripAreaScale
  rw [show List.ofFn (fun index => stripAreaCoefficient scales (bank index)) =
      (List.ofFn fun index : Fin count => index).map (fun index => stripAreaCoefficient scales (bank index)) by
    exact (OfFn.Basic.map_ofFn (function := fun index : Fin count => index)
      (transform := fun index => stripAreaCoefficient scales (bank index))).symm]
  apply Rat.Linear.sum_nonnegative
  intro index _
  have twice := Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2) scales.diagonal_nonneg
  have addNonnegative {a b : Rational} (first : 0 ≤ a) (last : 0 ≤ b) : 0 ≤ a + b :=
    (show (0 : Rational) = 0 + 0 by decide +kernel).trans_le (Arithmetic.add_le_add_direct first last)
  exact Arithmetic.mul_nonneg_direct (addNonnegative (clockSpan (bank index)).width_nonneg twice)
    (addNonnegative (Arithmetic.mul_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 2)
      (Basic.le_max_left _ _)) twice)

/-- The exact generated strip rectangles and actual enlargement have the displayed geometric decay. -/
private theorem strip_content (scales : StripScales) (rounds : Nat) :
    let half := (1 / 2 : Rational) ^ rounds
    let margin := scales.diagonal * half
    let nonneg := Arithmetic.mul_nonneg_direct scales.diagonal_nonneg
      (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) rounds)
    ((stripBoxes cover scales rounds).map fun box => Rectangle.Content.boxContent (box.enlarge margin nonneg)).sum =
      stripAreaScale scales bank * half := by
  let half := (1 / 2 : Rational) ^ rounds
  let nonnegative := Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) rounds
  let margin := scales.diagonal * half
  let nonneg := Arithmetic.mul_nonneg_direct scales.diagonal_nonneg nonnegative
  let weight := fun box : Rectangle => Rectangle.Content.boxContent (box.enlarge margin nonneg)
  let arcBoxes (index : Fin count) :=
    let arc := bank index
    (parts rounds (clockSpan arc)).map fun bin =>
      bandBox arc.readingClock bin (binCenter cover index bin) (stripRadius scales arc * half)
        (Arithmetic.mul_nonneg_direct (Basic.le_max_left _ _) nonnegative)
  have partner : (2 : Rational) ^ rounds * half = 1 := by
    unfold half
    rw [← Fraction.Field.mul_pow_direct, show (2 : Rational) * (1 / 2) = 1 by decide +kernel, one_pow]
  have row (index : Fin count) :
      ((arcBoxes index).map weight).sum = stripAreaCoefficient scales (bank index) * half := by
    let arc := bank index
    let radius := stripRadius scales arc * half
    let scale := stripAreaCoefficient scales arc
    have constant : ((arcBoxes index).map weight).sum =
        ((parts rounds (clockSpan arc)).map fun _ => scale * half * half).sum := by
      unfold arcBoxes
      rw [Map.map_map]
      apply Rat.Linear.sum_congr
      intro bin member
      change Rectangle.Content.boxContent
        ((bandBox arc.readingClock bin (binCenter cover index bin) radius _).enlarge margin nonneg) = _
      rw [band_content, Interval.Bisection.parts_width rounds _ member]
      unfold scale stripAreaCoefficient radius margin half
      ring1
    rw [constant, sum_part_constant]
    calc
      _ = scale * half * ((2 : Rational) ^ rounds * half) := by ring1
      _ = _ := by rw [partner, Fraction.Field.mul_one_direct]
  change (((List.ofFn (fun index : Fin count => index)).flatMap arcBoxes).map weight).sum = _
  rw [sum_flatMap]
  calc
    _ = ((List.ofFn (fun index : Fin count => index)).map
        fun index => stripAreaCoefficient scales (bank index) * half).sum :=
      Rat.Linear.sum_congr _ _ _ (fun index _ => row index)
    _ = _ := by
      rw [Rat.Linear.sum_mul_right]
      unfold stripAreaScale
      rw [OfFn.Basic.map_ofFn]
      rfl

/-- The actual projected unresolved weight decays at the displayed half-power under the checked stage rates.

Every source leaf is the same retained leaf of the original signed
area observation. The proof uses possible G contact and actual F
residuals for every zero-possible interval, including false-positive contact cells.
-/
public theorem unresolvedWeight_le_strip (cover : AreaCover area bank) {scales : StripScales} {rounds : Nat}
    (stage : StripStage scales rounds area) :
    area.unresolvedWeight ≤ stripAreaScale scales bank * (1 / 2 : Rational) ^ rounds := by
  have nonneg := Arithmetic.mul_nonneg_direct scales.diagonal_nonneg
    (Arithmetic.pow_nonneg_direct (by decide +kernel : (0 : Rational) ≤ 1 / 2) rounds)
  refine (area.unresolvedWeight_le_cover (stripBoxes cover scales rounds) nonneg stage.fine ?_).trans_eq
    (strip_content cover scales rounds)
  intro row member uncertain
  obtain ⟨index, bounded, same⟩ := Membership.getElem_of_mem member
  let original : Fin area.cells.length := ⟨index, bounded⟩
  have readback : area.cells.get original = row := same
  have readUncertain : (area.cells.get original).item.unresolved = true := readback.symm ▸ uncertain
  exact readback ▸ cover.unresolved_tag_in_strips stage original readUncertain

/-- Compute a sufficient finite spatial depth for a positive unresolved-area tolerance. -/
public def stripDepth (scales : StripScales) (bank : Fin count → ChartArc equation trim)
    (tolerance : Rational) : Nat :=
  Purelib.Data.Rat.Geometric.Depth.geometricDepth (stripAreaScale scales bank) tolerance

/-- At the computed sufficient depth, the displayed original stage rates pay the requested area. -/
public theorem unresolvedWeight_le_at_stripDepth (cover : AreaCover area bank)
    {scales : StripScales} {tolerance : Rational}
    (positive : 0 < tolerance) (stage : StripStage scales (stripDepth scales bank tolerance) area) :
    area.unresolvedWeight ≤ tolerance := by
  have nonnegative := stripAreaScale_nonneg scales bank
  refine (cover.unresolvedWeight_le_strip stage).trans ?_
  calc
    _ ≤ stripAreaScale scales bank * (2 / 3 : Rational) ^ stripDepth scales bank tolerance :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.pow_le_pow_direct (by decide +kernel) (by decide +kernel) _) nonnegative
    _ ≤ _ := by
      rw [Fraction.Field.mul_comm]
      exact Purelib.Data.Rat.Geometric.Depth.geometricDepth_sufficient nonnegative positive

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Trim.Boundary.AreaCover
