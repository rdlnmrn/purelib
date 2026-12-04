module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Sample
public import Purelib.Data.Rat.Interval.Bisection.Bracket.Approximation
public import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Covered patches of a regular implicit equation

A strict coordinate secant gives an oriented original restriction on
every fiber. Opposite strict signs on the two full faces give a retained
bracket for each transverse point in the original box.
-/

namespace Purelib.Geometry.Surfaces.Implicit.Graph

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- The original secant intervals and two opposing face evaluations of one box. -/
public structure PatchTests (equation : Sparse Rational 3) (box : Box) (normal : Fin 3) where
  /-- The three original axis secant enclosures. -/
  secants : SecantRanges equation box
  /-- The original equation range over the complete lower face. -/
  lower : ValueRange equation (box.face normal false)
  /-- The original equation range over the complete upper face. -/
  upper : ValueRange equation (box.face normal true)

namespace PatchTests

/-- Enclose the three axis secants and both complete opposing faces. -/
public def ofEquation (equation : Sparse Rational 3) (box : Box) (normal : Fin 3) :
    PatchTests equation box normal :=
  ⟨SecantRanges.ofEquation equation box, ValueRange.ofEquation equation (box.face normal false),
    ValueRange.ofEquation equation (box.face normal true)⟩

/-- The complete face range has the sign expected on its oriented side of the bracket. -/
@[expose] public def FaceSign {secants : Bounds} (orientation : StrictSign secants)
    (upper : Bool) (range : Bounds) : Prop :=
  match orientation with
  | .positive _ => if upper then 0 < range.lower else range.upper < 0
  | .negative _ => if upper then range.upper < 0 else 0 < range.lower

/-- Check the exact corresponding endpoint of the same retained face range. -/
public instance {secants : Bounds} (orientation : StrictSign secants) (upper : Bool) (range : Bounds) :
    Decidable (FaceSign orientation upper range) := by
  cases orientation <;> cases upper <;> unfold FaceSign <;> infer_instance

end PatchTests

set_option genInjectivity false in
/-- A regular implicit graph over the two original transverse intervals of its box.

The normal axis has one uniform signed secant throughout the box. Its two
entire original faces lie strictly on the opposing sides of the target.
-/
public structure Patch (equation : Sparse Rational 3) (box : Box) (normal : Fin 3) where
  /-- The original checked axis and face ranges. -/
  tests : PatchTests equation box normal
  /-- The signed margin for the original normal secant. -/
  orientation : StrictSign (tests.secants normal).range
  /-- The original lower face is strictly below the oriented target. -/
  lowerSign : PatchTests.FaceSign orientation false tests.lower.range
  /-- The original upper face is strictly above the oriented target. -/
  upperSign : PatchTests.FaceSign orientation true tests.upper.range

namespace PatchTests

set_option genInjectivity false in
/-- Outcome of checking a single original box for a covered implicit graph.

An unresolved result retains its original bounds and all decisions made.
A face enclosure that fails its sign test can be refined.
-/
public inductive Outcome {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}
    (tests : PatchTests equation box normal) where
  /-- Retain the complete checked graph patch. -/
  | certified (patch : Patch equation box normal) (original : patch.tests = tests)
  /-- The original normal secant range contains zero. -/
  | unresolvedSecant (possible : (tests.secants normal).range.Contains 0)
  /-- At least one original face sign test is unresolved. -/
  | unresolvedFaces (orientation : StrictSign (tests.secants normal).range)
      (lower : Decidable (FaceSign orientation false tests.lower.range))
      (upper : Decidable (FaceSign orientation true tests.upper.range))
      (unpaid : ¬ FaceSign orientation false tests.lower.range ∨ ¬ FaceSign orientation true tests.upper.range)

/-- Check the signed normal and both original opposing face signs without repeating evaluations. -/
public def verify {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}
    (tests : PatchTests equation box normal) : Outcome tests :=
  match StrictSign.check (tests.secants normal).range with
  | .possible possible => .unresolvedSecant possible
  | .signed orientation =>
    let lower : Decidable (FaceSign orientation false tests.lower.range) := inferInstance
    let upper : Decidable (FaceSign orientation true tests.upper.range) := inferInstance
    match lower, upper with
    | .isTrue below, .isTrue above => .certified ⟨tests, orientation, below, above⟩ rfl
    | .isFalse missing, upper => .unresolvedFaces orientation (.isFalse missing) upper (.inl missing)
    | .isTrue known, .isFalse missing => .unresolvedFaces orientation (.isTrue known) (.isFalse missing) (.inr missing)

/-- A checked patch is the exact certified outcome of its retained axis and face tests. -/
public theorem verify_certifies {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}
    (patch : Patch equation box normal) {tests : PatchTests equation box normal} (reads : patch.tests = tests) :
    tests.verify = .certified patch reads := by
  cases reads
  rcases patch with ⟨tests, orientation, below, above⟩
  unfold verify
  cases checked : StrictSign.check (tests.secants normal).range with
  | possible possible => exact (orientation.ne_zero possible rfl).elim
  | signed found =>
    have same : found = orientation := by
      have ordered := (tests.secants normal).range.valid
      cases found <;> cases orientation
      · rfl
      · rename_i positive negative
        exact ((positive.trans_le ordered).trans negative).2 le_rfl |>.elim
      · rename_i negative positive
        exact ((positive.trans_le ordered).trans negative).2 le_rfl |>.elim
      · rfl
    cases same
    dsimp only
    split
    · rfl
    · rename_i _ _ missing _
      exact (missing below).elim
    · rename_i missing _ _
      exact (missing above).elim

end PatchTests

namespace Patch

variable {equation : Sparse Rational 3} {box : Box} {normal : Fin 3}

/-- Test the original equation on a whole displayed box and its two opposing faces. -/
public def inspect (equation : Sparse Rational 3) (box : Box) (normal : Fin 3) :
    PatchTests.Outcome (PatchTests.ofEquation equation box normal) :=
  let observed := PatchTests.ofEquation equation box normal
  observed.verify

/-- The original graph inspector certifies a patch carrying its exact computed tests. -/
public theorem inspect_certifies (patch : Patch equation box normal)
    (reads : patch.tests = PatchTests.ofEquation equation box normal) :
    inspect equation box normal = .certified patch reads :=
  PatchTests.verify_certifies patch reads

/-- A base point lies in the two original transverse intervals in cyclic axis order. -/
@[expose] public def Contains (_patch : Patch equation box normal) (point : Point Rational) : Prop :=
  let axes := graphAxes normal
  (box.axis axes.t).Contains point.x ∧ (box.axis axes.r).Contains point.y

/-- Project the original ambient coordinates onto the patch's two transverse coordinates. -/
@[expose] public def project (_patch : Patch equation box normal) (point : Fin 3 → Rational) : Point Rational :=
  let axes := graphAxes normal
  ⟨point axes.t, point axes.r⟩

/-- Every original in-box point projects to the retained base. -/
public theorem project_inside (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) : patch.Contains (patch.project point) :=
  ⟨inside (graphAxes normal).t, inside (graphAxes normal).r⟩

/-- Form the original coordinate fiber over a retained transverse point. -/
public abbrev fiber (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) : Fiber box where
  direction := normal
  base := fun coordinate => if coordinate = (graphAxes normal).t then point.x else point.y
  base_inside := by
    intro coordinate transverse
    rcases graphAxes_complete normal coordinate with first | last | excluded
    · subst coordinate
      rewrite [ite_eq_left rfl]
      exact inside.1
    · subst coordinate
      rewrite [ite_eq_right (Ne.symm (graphAxes_distinct normal).1)]
      exact inside.2
    · exact (transverse excluded).elim

/-- The original fiber over a projected point reads back every original ambient coordinate. -/
public theorem fiber_project_point (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) (coordinate : Fin 3) :
    (patch.fiber (patch.project point) (patch.project_inside inside)).point (point normal) coordinate =
      point coordinate := by
  let fiber := patch.fiber (patch.project point) (patch.project_inside inside)
  rcases graphAxes_complete normal coordinate with first | last | dependent
  · subst coordinate
    rewrite [fiber.point_transverse _ _ (graphAxes_distinct normal).2.1]
    change (if (graphAxes normal).t = (graphAxes normal).t then _ else _) = _
    rewrite [ite_eq_left rfl]
    rfl
  · subst coordinate
    rewrite [fiber.point_transverse _ _ (graphAxes_distinct normal).2.2]
    change (if (graphAxes normal).r = (graphAxes normal).t then _ else _) = _
    rewrite [ite_eq_right (Ne.symm (graphAxes_distinct normal).1)]
    rfl
  · subst coordinate
    exact fiber.point_direction _

/-- The original endpoint on a fiber belongs to the entire original opposing face. -/
private theorem fiber_on_face (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) (upper : Bool) :
    (box.face normal upper).Contains ((patch.fiber point inside).point (box.endpoint normal upper)) := by
  let fiber := patch.fiber point inside
  exact (box.face_contains_iff normal upper _).mpr
    ⟨fiber.point_inside (box.endpoint_contains normal upper), fiber.point_direction _⟩

/-- Read the oriented lower sign of the original equation at any retained transverse point. -/
public theorem lower_negative (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) :
    (patch.tests.secants normal).orientedEval (fiber := patch.fiber point inside) patch.orientation
      (box.axis normal).lower < 0 := by
  have contained := patch.tests.lower.contains (patch.fiber_on_face point inside false)
  rewrite [Box.endpoint_lower] at contained
  have signed := patch.lowerSign
  generalize selected : patch.orientation = orientation at signed ⊢
  cases orientation with
  | positive positive =>
    rewrite [AxisSecants.orientedEval_positive (fiber := patch.fiber point inside)]
    exact contained.2.trans_lt signed
  | negative negative =>
    rewrite [AxisSecants.orientedEval_negative (fiber := patch.fiber point inside)]
    have strict := Arithmetic.neg_lt_neg_direct (signed.trans_le contained.1)
    rewrite [neg_zero] at strict
    exact strict

/-- Read the oriented upper sign of the same original fiber and upper face. -/
public theorem upper_positive (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) :
    0 < (patch.tests.secants normal).orientedEval (fiber := patch.fiber point inside) patch.orientation
      (box.axis normal).upper := by
  have contained := patch.tests.upper.contains (patch.fiber_on_face point inside true)
  rewrite [Box.endpoint_upper] at contained
  have signed := patch.upperSign
  generalize selected : patch.orientation = orientation at signed ⊢
  cases orientation with
  | positive positive =>
    rewrite [AxisSecants.orientedEval_positive (fiber := patch.fiber point inside)]
    exact signed.trans_le contained.1
  | negative negative =>
    rewrite [AxisSecants.orientedEval_negative (fiber := patch.fiber point inside)]
    have strict := Arithmetic.neg_lt_neg_direct (contained.2.trans_lt signed)
    rewrite [neg_zero] at strict
    exact strict

/-- Initialize the exact original axis bracket above any point of the transverse base. -/
public def bracket (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) :
    Bracket ((patch.tests.secants normal).orientedEval (fiber := patch.fiber point inside) patch.orientation) 0 :=
  (patch.tests.secants normal).bracket (fiber := patch.fiber point inside) patch.orientation
    (patch.lower_negative point inside).le (patch.upper_positive point inside).le

/-- The initial bracket retains the whole original normal interval. -/
public theorem bracket_interval (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) :
    (patch.bracket point inside).interval = box.axis normal :=
  AxisSecants.bracket_interval _ _ _ _

/-- Every refined bracket stays in the original normal interval. -/
public theorem refine_nested (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) (depth : Nat) :
    (Bracket.latest ((patch.bracket point inside).refine depth)).interval.Refines (box.axis normal) := by
  have nested := (patch.bracket point inside).refine_latest_refines depth
  rewrite [patch.bracket_interval point inside] at nested
  exact nested

/-- Every original zero is covered by its projected fiber and each retained refined bracket.

The projected fiber reads all the original coordinates at the original
height. The exact normal coordinate lies in the selected bracket.
-/
public theorem cover (patch : Patch equation box normal) {point : Fin 3 → Rational}
    (inside : box.Contains point) (zero : equation.eval point = 0) (depth : Nat) :
    let base := patch.project point
    let baseInside := patch.project_inside inside
    let refined := Bracket.latest ((patch.bracket base baseInside).refine depth)
    refined.interval.Contains (point normal) ∧
      ∀ coordinate, (patch.fiber base baseInside).point (point normal) coordinate = point coordinate := by
  dsimp only
  let base := patch.project point
  let baseInside := patch.project_inside inside
  let fiber := patch.fiber base baseInside
  have original := patch.fiber_project_point inside
  have sourceZero : equation.eval (fiber.point (point normal)) = 0 :=
    (equation.eval_congr _ _ original).trans zero
  exact ⟨(patch.tests.secants normal).zero_inside (fiber := fiber) patch.orientation _
    (patch.refine_nested base baseInside depth) (inside normal) sourceZero, original⟩

/-- The retained lower clock gives an in-box point on the actual original fiber. -/
public theorem sample_inside (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) (depth : Nat) :
    let refined := Bracket.latest ((patch.bracket point inside).refine depth)
    box.Contains ((patch.fiber point inside).point refined.interval.lower) := by
  let fiber := patch.fiber point inside
  let refined := Bracket.latest ((patch.bracket point inside).refine depth)
  have nested : refined.interval.Refines (box.axis normal) := patch.refine_nested point inside depth
  exact fiber.point_inside (parameter := refined.interval.lower) ⟨nested.1, refined.interval.valid.trans nested.2⟩

/-- The original residual is bounded by the same secant range times the retained parameter width. -/
public theorem sample_residual (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) (depth : Nat) :
    let refined := Bracket.latest ((patch.bracket point inside).refine depth)
    let sample := (patch.fiber point inside).point refined.interval.lower
    Fraction.abs (equation.eval sample) ≤
      max (-(patch.tests.secants normal).range.lower) (patch.tests.secants normal).range.upper *
        refined.interval.width := by
  let fiber := patch.fiber point inside
  let refined := Bracket.latest ((patch.bracket point inside).refine depth)
  let secants := patch.tests.secants normal
  have nested : refined.interval.Refines (box.axis normal) := patch.refine_nested point inside depth
  exact (secants.lower_residual_le (fiber := fiber) patch.orientation refined).trans
      (secants.image_width_le (fiber := fiber) patch.orientation refined nested)

/-- The same retained clock bracket has exact squared height-width decay. -/
public theorem sample_width_sq (patch : Patch equation box normal) (point : Point Rational)
    (inside : patch.Contains point) (depth : Nat) :
    (Bracket.latest ((patch.bracket point inside).refine depth)).interval.width ^ 2 =
      quarterRadius ((box.axis normal).width ^ 2) depth := by
  have retainedWidth := (patch.bracket point inside).refine_latest_width_sq depth
  rewrite [patch.bracket_interval point inside] at retainedWidth
  exact retainedWidth

/-- The finite graph prediction uses both original bracket samples and the accepted normal secant margin.

The affine remainder comes from the sample hull, while the residual
allowances are the exact image widths of the same original brackets.
-/
public theorem predictionError_le (patch : Patch equation box normal) (derivatives : DerivativeRanges equation box)
    (first last : Point Rational) (firstInside : patch.Contains first) (lastInside : patch.Contains last)
    (firstDepth lastDepth : Nat) :
    let firstBracket := Bracket.latest ((patch.bracket first firstInside).refine firstDepth)
    let lastBracket := Bracket.latest ((patch.bracket last lastInside).refine lastDepth)
    let firstPoint := (patch.fiber first firstInside).point firstBracket.interval.lower
    let lastPoint := (patch.fiber last lastInside).point lastBracket.interval.lower
    let localSecants := SecantRanges.ofEquation equation (Box.between firstPoint lastPoint)
    Fraction.abs (sampleError derivatives normal firstPoint lastPoint) ≤
      (lastBracket.image.width + firstBracket.image.width +
        SecantRanges.coordinatePairing (fun coordinate => Fraction.abs (lastPoint coordinate - firstPoint coordinate))
          (fun coordinate => (localSecants coordinate).range.width)) / patch.orientation.margin := by
  dsimp only
  let firstBracket := Bracket.latest ((patch.bracket first firstInside).refine firstDepth)
  let lastBracket := Bracket.latest ((patch.bracket last lastInside).refine lastDepth)
  let firstFiber := patch.fiber first firstInside
  let lastFiber := patch.fiber last lastInside
  let secants := patch.tests.secants normal
  let firstPoint := firstFiber.point firstBracket.interval.lower
  let lastPoint := lastFiber.point lastBracket.interval.lower
  have pivot : patch.orientation.margin ≤ Fraction.abs (PolynomialJet.gradient derivatives normal firstPoint).s := by
    rewrite [PolynomialJet.gradient_pivot]
    apply patch.orientation.margin_le_abs
    rewrite [(patch.tests.secants normal).range_eq]
    exact equation.derivative_mem_encloseSecant box.axis normal firstPoint
      (patch.sample_inside first firstInside firstDepth)
  exact abs_sampleError_le derivatives normal _ (Box.between_contains_first firstPoint lastPoint)
    (Box.between_contains_last firstPoint lastPoint) patch.orientation.margin_pos pivot
    (secants.lower_residual_le (fiber := firstFiber) patch.orientation firstBracket)
    (secants.lower_residual_le (fiber := lastFiber) patch.orientation lastBracket)

end Patch

end Purelib.Geometry.Surfaces.Implicit.Graph
