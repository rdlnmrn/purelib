module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch
import Purelib.Data.Rat.Interval.Bisection.Bracket.Intersection
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-! # Uniform brackets over transverse regions of an implicit graph -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval (Bounds)
open Interval.Bisection (Bracket)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {equation : Sparse Rational 3} {box region : Box} {normal : Fin 3}

namespace UniformBracket

set_option genInjectivity false in
/-- Test both original equation faces of a proposed region within its parent chart. -/
public structure Tests (equation : Sparse Rational 3) (box region : Box) (normal : Fin 3) where
  /-- The proposed region lies in the original chart. -/
  refines : region.Refines box
  /-- The actual original equation range on the lower normal face. -/
  lower : ValueRange equation (region.face normal false)
  /-- The actual original equation range on the upper normal face. -/
  upper : ValueRange equation (region.face normal true)

/-- Select a cached face observation by its original side. -/
public def Tests.face (tests : Tests equation box region normal) (upper : Bool) :
    ValueRange equation (region.face normal upper) :=
  match upper with
  | false => tests.lower
  | true => tests.upper

/-- Read both complete side ranges once for the proposed region. -/
public def Tests.ofRegion (equation : Sparse Rational 3) {box region : Box} (normal : Fin 3)
    (refines : region.Refines box) : Tests equation box region normal :=
  ⟨refines, ValueRange.ofEquation equation (region.face normal false),
    ValueRange.ofEquation equation (region.face normal true)⟩

end UniformBracket

set_option genInjectivity false in
/-- One normal interval brackets the original equation over the entire projected region.

The two complete face observations are retained. The orientation is the
parent chart's checked secant sign, so every bracket uses the original map.
-/
public structure UniformBracket (patch : Patch equation box normal) (region : Box) where
  /-- The retained region and the actual two equation ranges. -/
  tests : UniformBracket.Tests equation box region normal
  /-- Each side has the strict sign required by the original bracket orientation. -/
  signed (upper : Bool) : PatchTests.FaceSign patch.orientation upper (tests.face upper).range

namespace UniformBracket

variable {patch : Patch equation box normal}

set_option genInjectivity false in
/-- A region check keeps its two original face readings, including an inconclusive sign check. -/
public inductive Outcome (patch : Patch equation box normal) (tests : Tests equation box region normal) where
  /-- Both faces bracket the original graph throughout the proposed region. -/
  | ready (saved : patch.UniformBracket region) (original : saved.tests = tests)
  /-- The checked face endpoint failed the strict sign test. -/
  | unresolved (upper : Bool) (unpaid : ¬ PatchTests.FaceSign patch.orientation upper (tests.face upper).range)

/-- Check the exact original lower and upper readings in that order. -/
public def Tests.check (tests : Tests equation box region normal) (patch : Patch equation box normal) :
    Outcome patch tests :=
  if lower : PatchTests.FaceSign patch.orientation false (tests.face false).range then
    if upper : PatchTests.FaceSign patch.orientation true (tests.face true).range then
      .ready ⟨tests, fun side => match side with
        | false => lower
        | true => upper⟩ rfl
    else .unresolved true upper
  else .unresolved false lower

/-- Any coordinate on the projected original fiber is in the region if its normal clock is retained. -/
private theorem fiber_inside (saved : patch.UniformBracket region) {anchor : Fin 3 → Rational}
    (inside : region.Contains anchor) {time : Rational} (retained : (region.axis normal).Contains time) :
    let here := saved.tests.refines.contains inside
    region.Contains ((patch.fiber (patch.project anchor) (patch.project_inside here)).point time) := by
  let here := saved.tests.refines.contains inside
  let fiber := patch.fiber (patch.project anchor) (patch.project_inside here)
  dsimp only
  intro coordinate
  by_cases same : coordinate = normal
  · subst coordinate
    rewrite [fiber.point_direction time]
    exact retained
  · have fixed := patch.fiber_project_point here coordinate
    rewrite [fiber.point_transverse (anchor normal) coordinate same] at fixed
    rewrite [fiber.point_transverse time coordinate same, fixed]
    exact inside coordinate

/-- Both endpoints have the required sign on the same original fiber map. -/
private theorem endpointSign (saved : patch.UniformBracket region) {anchor : Fin 3 → Rational}
    (inside : region.Contains anchor) (upper : Bool) :
    let here := saved.tests.refines.contains inside
    let fiber := patch.fiber (patch.project anchor) (patch.project_inside here)
    let observe := (patch.tests.secants normal).orientedEval (fiber := fiber) patch.orientation
    match upper with
    | false => observe (region.endpoint normal upper) < 0
    | true => 0 < observe (region.endpoint normal upper) := by
  let here := saved.tests.refines.contains inside
  let fiber := patch.fiber (patch.project anchor) (patch.project_inside here)
  have onFace := (region.face_contains_iff normal upper (fiber.point (region.endpoint normal upper))).mpr
    ⟨saved.fiber_inside inside (region.endpoint_contains normal upper), fiber.point_direction _⟩
  have enclosed := (saved.tests.face upper).contains onFace
  have sign := saved.signed upper
  dsimp only
  generalize orientation_eq : patch.orientation = orientation at sign ⊢
  cases orientation <;> cases upper
  · rewrite [AxisSecants.orientedEval_positive (fiber := fiber)]
    exact enclosed.2.trans_lt sign
  · rewrite [AxisSecants.orientedEval_positive (fiber := fiber)]
    exact sign.trans_le enclosed.1
  · rewrite [AxisSecants.orientedEval_negative (fiber := fiber)]
    have negative := Arithmetic.neg_lt_neg_direct (sign.trans_le enclosed.1)
    rewrite [neg_zero] at negative
    exact negative
  · rewrite [AxisSecants.orientedEval_negative (fiber := fiber)]
    have positive := Arithmetic.neg_lt_neg_direct (enclosed.2.trans_lt sign)
    rewrite [neg_zero] at positive
    exact positive

/-- Use the interval to initialize the exact original chart map at a contained base.

Only the normal coordinate changes. Its starting interval comes from
the checked region and the map, target and orientation come from the
parent patch.
-/
public def bracketAt (saved : patch.UniformBracket region) {anchor : Fin 3 → Rational}
    (inside : region.Contains anchor) :
    let here := saved.tests.refines.contains inside
    let fiber := patch.fiber (patch.project anchor) (patch.project_inside here)
    Bracket ((patch.tests.secants normal).orientedEval (fiber := fiber) patch.orientation) 0 := by
  have lower := saved.endpointSign inside false
  have upper := saved.endpointSign inside true
  rewrite [Box.endpoint_lower] at lower
  rewrite [Box.endpoint_upper] at upper
  exact Bracket.ofInterval _ 0 (region.axis normal) lower.le upper.le

/-- The initial shared bracket's endpoints are the same actual region endpoints. -/
public theorem bracketAt_interval (saved : patch.UniformBracket region) {anchor : Fin 3 → Rational}
    (inside : region.Contains anchor) : (saved.bracketAt inside).interval = region.axis normal :=
  (rfl)

/-- Keep a common bracket of the regional range and the actual original finite chart attempt.

Both interval endpoints retain observations of the same original map.
The intersection is valid even when the original zero is irrational.
-/
public def sharedBracketAt (saved : patch.UniformBracket region) {anchor : Fin 3 → Rational}
    (inside : region.Contains anchor) (depth : Nat) :
    let here := saved.tests.refines.contains inside
    let base := patch.project anchor
    let baseInside := patch.project_inside here
    let original := Bracket.latest ((patch.bracket base baseInside).refine depth)
    {shared : Bracket ((patch.tests.secants normal).orientedEval
      (fiber := patch.fiber base baseInside) patch.orientation) 0 //
      shared.interval.Refines original.interval ∧ shared.interval.Refines (region.axis normal)} := by
  let here := saved.tests.refines.contains inside
  let base := patch.project anchor
  let baseInside := patch.project_inside here
  let fiber := patch.fiber base baseInside
  let original := Bracket.latest ((patch.bracket base baseInside).refine depth)
  let regional := saved.bracketAt inside
  have nested : regional.interval.Refines (box.axis normal) := by
    rewrite [saved.bracketAt_interval inside]
    exact saved.tests.refines normal
  have overlap := original.overlaps regional (box.axis normal) (patch.refine_nested base baseInside depth) nested
    (fun _ => rfl) (fun a b step =>
      (patch.tests.secants normal).orientedEval_lt (fiber := fiber) patch.orientation a b step)
  refine ⟨original.intersection regional (fun _ => rfl) overlap, ?_⟩
  have refines := original.intersection_refines regional (fun _ => rfl) overlap
  exact ⟨refines.1, (saved.bracketAt_interval inside) ▸ refines.2⟩

/-- A value range on the checked region encloses the original reading at each common retained clock. -/
public theorem sharedBracketAt_contains (saved : patch.UniformBracket region)
    {trim : Sparse Rational 3} (range : ValueRange trim region) {anchor : Fin 3 → Rational}
    (inside : region.Contains anchor) (depth : Nat) {time : Rational}
    (retained : (saved.sharedBracketAt inside depth).val.interval.Contains time) :
    let here := saved.tests.refines.contains inside
    let fiber := patch.fiber (patch.project anchor) (patch.project_inside here)
    range.range.Contains (trim.eval (fiber.point time)) := by
  have bounds := (saved.sharedBracketAt inside depth).property.2
  exact range.contains (saved.fiber_inside inside ⟨bounds.1.trans retained.1, retained.2.trans bounds.2⟩)

end UniformBracket

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
