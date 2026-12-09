module
import Purelib.Data.Fin.Cases
public import Purelib.Geometry.Plane.Sector.Splitting
import Purelib.Tactic.Ring
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Dense.Derivative
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Vector.Basic
import Purelib.Geometry.Rational.Box.Basic
public import Purelib.Data.Rat.List.Minimum
public import Purelib.Polynomial.Dense.Rational.Bounds.Quotient

public import Purelib.Geometry.Plane.Point.RationalMap
public import Purelib.Geometry.Plane.Point.RationalMap.Curve

/-!
# Original chart domains and rational overlap maps

A chart certificate relates supplied forward and inverse functions on their
actual parameter and physical regions. All functions, predicates and overlap
maps remain original indices. These finite domain laws derive point recovery
and overlap cocycles; differential and integral identities require their
separate coefficient certificates.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)

universe u

set_option genInjectivity false in
/-- Original forward and inverse coordinates identify their two stated regions.

The regions may be closed pieces. Each inclusion and inverse law concerns
the supplied functions themselves, with no replacement chart or point owner.
This certificate asserts neither an open-chart condition nor a differential
or integration law.
-/
structure Chart {Ambient : Type u} (position : Point Rational → Ambient)
    (coordinates : Ambient → Point Rational) (domain : Point Rational → Prop)
    (region : Ambient → Prop) : Prop where
  /-- Every admitted parameter maps into its original physical region. -/
  image_mem : ∀ point, domain point → region (position point)
  /-- The original inverse of every physical region member is admitted. -/
  coordinates_mem : ∀ point, region point → domain (coordinates point)
  /-- The original inverse recovers each admitted parameter. -/
  coordinates_position : ∀ point, domain point → coordinates (position point) = point
  /-- The original forward chart recovers each physical region member. -/
  position_coordinates : ∀ point, region point → position (coordinates point) = point

namespace Chart

variable {Ambient : Type u} {position : Point Rational → Ambient}
  {coordinates : Ambient → Point Rational} {domain : Point Rational → Prop} {region : Ambient → Prop}

/-- Equal original images identify admitted parameters by the same retained inverse. -/
theorem coordinates_unique (chart : Chart position coordinates domain region)
    {first last : Point Rational} (firstInside : domain first) (lastInside : domain last)
    (same : position first = position last) : first = last :=
  (chart.coordinates_position first firstInside).symm.trans
    ((congrArg coordinates same).trans (chart.coordinates_position last lastInside))

/-- Equal original inverse coordinates identify points in the same physical region. -/
theorem position_unique (chart : Chart position coordinates domain region)
    {first last : Ambient} (firstInside : region first) (lastInside : region last)
    (same : coordinates first = coordinates last) : first = last :=
  (chart.position_coordinates first firstInside).symm.trans
    ((congrArg position same).trans (chart.position_coordinates last lastInside))

end Chart

/-- An original rational overlap map is defined and reads the actual target inverse coordinates.

Both original domain conditions remain explicit. The certificate keeps the
actual rational map, including its denominator domains, rather than replacing
it by the extensionally equal composition of coordinate functions.
-/
@[expose] def Transition {Ambient : Type u} (position : Point Rational → Ambient)
    (coordinates : Ambient → Point Rational) (domain : Point Rational → Prop)
    (region : Ambient → Prop) (map : RationalMap) : Prop :=
  ∀ point, domain point → region (position point) →
    map.Defined point ∧ map.eval point = coordinates (position point)

namespace Transition

variable {Ambient : Type u}
  {source target final : Point Rational → Ambient}
  {sourceCoordinates targetCoordinates finalCoordinates : Ambient → Point Rational}
  {sourceDomain targetDomain finalDomain : Point Rational → Prop}
  {sourceRegion targetRegion finalRegion : Ambient → Prop}
  {forward backward next direct : RationalMap}

/-- The retained overlap certificate excludes both actual coordinate denominators. -/
theorem defined (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (point : Point Rational) (inside : sourceDomain point) (overlap : targetRegion (source point)) :
    forward.Defined point := (transition point inside overlap).1

/-- The retained overlap map reads the original target inverse at the same physical point. -/
theorem coordinates (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (point : Point Rational) (inside : sourceDomain point) (overlap : targetRegion (source point)) :
    forward.eval point = targetCoordinates (source point) := (transition point inside overlap).2

/-- The original overlap map reads a meeting point in the target chart.

Admitted source and target parameters represent the same physical point.
The target inverse identifies the original target parameter and the
transition supplies its own denominator domain at the source.
-/
theorem at_meeting (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (chart : Chart target targetCoordinates targetDomain targetRegion)
    {first last : Point Rational} (firstInside : sourceDomain first) (lastInside : targetDomain last)
    (meeting : source first = target last) : forward.Defined first ∧ forward.eval first = last := by
  have overlap : targetRegion (source first) := meeting.symm ▸ chart.image_mem last lastInside
  obtain ⟨defined, image⟩ := transition first firstInside overlap
  exact ⟨defined, image.trans ((congrArg targetCoordinates meeting).trans (chart.coordinates_position last lastInside))⟩

/-- The actual overlap image belongs to the original target parameter domain. -/
theorem target_mem (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (chart : Chart target targetCoordinates targetDomain targetRegion)
    (point : Point Rational) (inside : sourceDomain point) (overlap : targetRegion (source point)) :
    targetDomain (forward.eval point) := by
  rewrite [transition.coordinates point inside overlap]
  exact chart.coordinates_mem (source point) overlap

/-- The actual target chart of the retained overlap image recovers the original source image. -/
theorem position (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (chart : Chart target targetCoordinates targetDomain targetRegion)
    (point : Point Rational) (inside : sourceDomain point) (overlap : targetRegion (source point)) :
    target (forward.eval point) = source point :=
  (congrArg target (transition.coordinates point inside overlap)).trans
    (chart.position_coordinates (source point) overlap)

/-- Oppositely directed original overlap maps recover the admitted original parameter.

The forward image's target-domain certificate and unchanged physical point
derive the reverse map's actual domain obligations. Both supplied maps and
their original denominator conditions remain retained.
-/
theorem inverse (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (reverse : Transition target sourceCoordinates targetDomain sourceRegion backward)
    (sourceChart : Chart source sourceCoordinates sourceDomain sourceRegion)
    (targetChart : Chart target targetCoordinates targetDomain targetRegion)
    (point : Point Rational) (inside : sourceDomain point) (overlap : targetRegion (source point)) :
    backward.eval (forward.eval point) = point := by
  have targetInside := transition.target_mem targetChart point inside overlap
  have physical := transition.position targetChart point inside overlap
  have sourceInside : sourceRegion (target (forward.eval point)) :=
    physical.symm ▸ sourceChart.image_mem point inside
  have actual := reverse.coordinates (forward.eval point) targetInside sourceInside
  rewrite [physical] at actual
  exact actual.trans (sourceChart.coordinates_position point inside)

/-- Three retained overlap maps obey their pointwise cocycle on the actual triple intersection.

The intermediate parameter domain follows from its original chart inverse.
The original physical image transports the last region condition, so no
extra overlap, inverse-map or cocycle equality is supplied.
-/
theorem cocycle (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (continuation : Transition target finalCoordinates targetDomain finalRegion next)
    (whole : Transition source finalCoordinates sourceDomain finalRegion direct)
    (targetChart : Chart target targetCoordinates targetDomain targetRegion)
    (point : Point Rational) (inside : sourceDomain point)
    (middle : targetRegion (source point)) (last : finalRegion (source point)) :
    next.eval (forward.eval point) = direct.eval point := by
  have targetInside := transition.target_mem targetChart point inside middle
  have physical := transition.position targetChart point inside middle
  have finalInside : finalRegion (target (forward.eval point)) := physical.symm ▸ last
  have actual := continuation.coordinates (forward.eval point) targetInside finalInside
  rewrite [physical] at actual
  exact actual.trans (whole.coordinates point inside last).symm

/-- Two original overlap realizations agree at every point of their same admitted overlap. -/
theorem unique (first : Transition source targetCoordinates sourceDomain targetRegion forward)
    (last : Transition source targetCoordinates sourceDomain targetRegion direct)
    (point : Point Rational) (inside : sourceDomain point) (overlap : targetRegion (source point)) :
    forward.eval point = direct.eval point :=
  (first.coordinates point inside overlap).trans (last.coordinates point inside overlap).symm

end Transition

end Purelib.Geometry.Surfaces.Atlas

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Data.Rat.List
open Purelib.Data.List
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

/-- A negative first jet and nonnegative quadratic error budget determine a finite sign-preserving radius. -/
private def signRadius (slope error : Rational) : Rational := min 1 (slope ^ 2 / (error + 1))

/-- The radius of a genuinely negative first jet is positive. -/
private theorem signRadius_positive {slope error : Rational} (negative : slope < 0) (nonnegative : 0 ≤ error) :
    0 < signRadius slope error := by
  have positive : 0 < error + 1 := nonnegative.trans_lt (by
    have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) error
    exact (show error = error + 0 by ring1).trans_lt translated)
  exact Basic.lt_min (by decide)
    (Field.div_pos_direct (Arithmetic.exact_rational_sq_pos negative.ne) positive)

/-- An actual squared Taylor remainder preserves the negative sign at every strictly smaller positive step. -/
private theorem negative_of_remainder {slope error time value : Rational}
    (negative : slope < 0) (nonnegative : 0 ≤ error) (positive : 0 < time)
    (small : time < signRadius slope error) (remainder : (value - slope * time) ^ 2 ≤ error * time ^ 4) :
    value < 0 := by
  have errorPositive : 0 < error + 1 := nonnegative.trans_lt (by
    have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) error
    exact (show error = error + 0 by ring1).trans_lt translated)
  have belowOne : time < 1 := small.trans_le (Basic.min_le_left _ _)
  have below : time < slope ^ 2 / (error + 1) := small.trans_le (Basic.min_le_right _ _)
  have paid : time * (error + 1) < slope ^ 2 := (Field.lt_div_iff_pos errorPositive).mp below
  have timeSquare : time ^ 2 ≤ time :=
    (show time ^ 2 = time * time by ring1).trans_le
      ((Arithmetic.mul_le_mul_of_nonneg_right_direct belowOne.le positive.le).trans_eq (by ring1))
  have errorStep : error * time ^ 2 < slope ^ 2 := by
    have addOne : error < error + 1 := by
      have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) error
      exact (show error = error + 0 by ring1).trans_lt translated
    calc
      error * time ^ 2 ≤ error * time := Arithmetic.mul_le_mul_of_nonneg_left_direct timeSquare nonnegative
      _ < (error + 1) * time := Arithmetic.mul_lt_mul_of_pos_right_direct addOne positive
      _ = time * (error + 1) := by ring1
      _ < slope ^ 2 := paid
  apply Arithmetic.lt_of_not_ge_direct
  intro valueNonnegative
  have lower : -slope * time ≤ value - slope * time :=
    (show -slope * time = 0 - slope * time by ring1).trans_le
      (Arithmetic.sub_le_sub_right_direct valueNonnegative (slope * time))
  have negativeSlope : 0 < -slope :=
    (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct negative)
  have lowerNonnegative := (Arithmetic.mul_pos_direct negativeSlope positive).le
  have squares := Arithmetic.pow_le_pow_direct lowerNonnegative lower 2
  have strict := Arithmetic.mul_lt_mul_of_pos_right_direct errorStep
    (Arithmetic.pow_pos_direct positive 2)
  have actual : error * time ^ 4 < (-slope * time) ^ 2 :=
    (show error * time ^ 4 = (error * time ^ 2) * time ^ 2 by ring1).trans_lt
      (strict.trans_eq (by ring1))
  exact (actual.trans_le (squares.trans remainder)).false

/-- Two original signed gate jets and their squared remainder ceilings determine one retained local radius.

A failing first jet selects its own gate. If the first is nonnegative,
the second is tested; an already admitted pair keeps radius one.
-/
def gateRadius (first last firstError lastError : Rational) : Rational :=
  if first < 0 then signRadius first firstError
  else if last < 0 then signRadius last lastError else 1

/-- Nonnegative original remainder ceilings make every computed gate radius positive. -/
theorem gateRadius_positive (first last firstError lastError : Rational)
    (firstNonnegative : 0 ≤ firstError) (lastNonnegative : 0 ≤ lastError) :
    0 < gateRadius first last firstError lastError := by
  dsimp only [gateRadius]
  split
  · rename_i negative
    exact signRadius_positive negative firstNonnegative
  · split
    · rename_i negative
      exact signRadius_positive negative lastNonnegative
    · decide

/-- Two nonnegative actual gate readings inside the retained radius force both original first jets to be nonnegative. -/
theorem gateRadius_sound (first last firstError lastError time firstValue lastValue : Rational)
    (firstNonnegative : 0 ≤ firstError) (lastNonnegative : 0 ≤ lastError)
    (positive : 0 < time) (small : time < gateRadius first last firstError lastError)
    (firstRemainder : (firstValue - first * time) ^ 2 ≤ firstError * time ^ 4)
    (lastRemainder : (lastValue - last * time) ^ 2 ≤ lastError * time ^ 4)
    (firstAdmitted : 0 ≤ firstValue) (lastAdmitted : 0 ≤ lastValue) : 0 ≤ first ∧ 0 ≤ last := by
  by_cases firstNegative : first < 0
  · have same : gateRadius first last firstError lastError = signRadius first firstError := by
      dsimp only [gateRadius]
      rewrite [ite_eq_left firstNegative]
      rfl
    have actual := negative_of_remainder firstNegative firstNonnegative positive
      (small.trans_eq same) firstRemainder
    exact (actual.2 firstAdmitted).elim
  · by_cases lastNegative : last < 0
    · have same : gateRadius first last firstError lastError = signRadius last lastError := by
        dsimp only [gateRadius]
        rewrite [ite_eq_right firstNegative, ite_eq_left lastNegative]
        rfl
      have actual := negative_of_remainder lastNegative lastNonnegative positive
        (small.trans_eq same) lastRemainder
      exact (actual.2 lastAdmitted).elim
    · exact ⟨Arithmetic.le_of_not_gt_direct firstNegative, Arithmetic.le_of_not_gt_direct lastNegative⟩

/-- Materialize the finite gate-radius bank once in its original occurrence order. -/
def radii {count : Nat} (slopes errors : Fin count → Fin 2 → Rational) : VectorData Rational count :=
  vectorOfFn fun index => gateRadius (slopes index 0) (slopes index 1) (errors index 0) (errors index 1)

/-- The complete retained bank has its exact original finite factory equation. -/
theorem radii_factory {count : Nat} (slopes errors : Fin count → Fin 2 → Rational) :
    radii slopes errors =
      vectorOfFn (fun index => gateRadius (slopes index 0) (slopes index 1) (errors index 0) (errors index 1)) := by rfl

/-- Reading one materialized radius recovers the same two original jets and budgets. -/
theorem radii_original {count : Nat} (slopes errors : Fin count → Fin 2 → Rational) (index : Fin count) :
    (radii slopes errors).get index =
      gateRadius (slopes index 0) (slopes index 1) (errors index 0) (errors index 1) :=
  vectorOfFn_apply _ index

/-- The original occurrence bank gives positive radii from its actual nonnegative error ceilings. -/
theorem radii_positive {count : Nat} (slopes errors : Fin count → Fin 2 → Rational)
    (nonnegative : ∀ index side, 0 ≤ errors index side) (index : Fin count) :
    0 < (radii slopes errors).get index := by
  rewrite [radii_original]
  exact gateRadius_positive _ _ _ _ (nonnegative index 0) (nonnegative index 1)

/-- Half the original finite positive minimum selects one step inside all occurrence and extension radii. -/
def step {count : Nat} (radius : Rational) (saved : VectorData Rational count) : Rational :=
  Minimum.positiveMinimum (radius :: List.ofFn fun index => saved.get index) / 2

/-- The selected common step retains the same ordered radius list and original minimum operation. -/
theorem step_factory {count : Nat} (radius : Rational) (saved : VectorData Rational count) :
    step radius saved = Minimum.positiveMinimum (radius :: List.ofFn (fun index => saved.get index)) / 2 := by rfl

/-- Positive original radii give a positive common step strictly within the extension and every saved gate radius. -/
theorem step_bounds {count : Nat} (radius : Rational) (saved : VectorData Rational count)
    (radiusPositive : 0 < radius) (positive : ∀ index, 0 < saved.get index) :
    0 < step radius saved ∧ step radius saved < radius ∧ ∀ index, step radius saved < saved.get index := by
  have entries : ∀ value ∈ (radius :: List.ofFn (fun index => saved.get index)), 0 < value := by
    intro value member
    cases member with
    | head => exact radiusPositive
    | tail _ member =>
      rcases OfFn.Basic.mem_ofFn.mp member with ⟨index, same⟩
      exact (positive index).trans_eq same
  have minimumPositive := Minimum.positiveMinimum_pos _ entries
  have stepPositive : 0 < step radius saved := Field.div_pos_direct minimumPositive (by decide)
  have below : step radius saved < Minimum.positiveMinimum (radius :: List.ofFn (fun index => saved.get index)) := by
    apply (Field.div_lt_iff_pos (by decide : (0 : Rational) < 2)).mpr
    have strict := Arithmetic.add_lt_add_left_direct minimumPositive
      (Minimum.positiveMinimum (radius :: List.ofFn (fun index => saved.get index)))
    exact (show Minimum.positiveMinimum (radius :: List.ofFn (fun index => saved.get index)) =
      Minimum.positiveMinimum (radius :: List.ofFn (fun index => saved.get index)) + 0 by ring1).trans_lt
      (strict.trans_eq (by ring1))
  refine ⟨stepPositive, below.trans_le (Minimum.positiveMinimum_le_of_mem (List.Mem.head _)), ?_⟩
  intro index
  have member : saved.get index ∈ List.ofFn (fun index => saved.get index) :=
    OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩
  exact below.trans_le (Minimum.positiveMinimum_le_of_mem (List.Mem.tail radius member))

set_option genInjectivity false in
/-- Radius-bank, ray-step and physical-membership laws for a tangent-coverage query. -/
structure TangentCoverageStepLaws {Ambient : Type u} {count : Nat}
    (position : Point Rational → Ambient) (region : Ambient → Prop)
    (ray : Rational → Point Rational) (base : Point Rational)
    (slopes errors : Fin count → Fin 2 → Rational) (radius : Rational)
    (radii : VectorData Rational count) (time : Rational) : Prop where
  /-- The full radius bank is the original finite signed-jet factory value. -/
  radii_original : radii = Chart.radii slopes errors
  /-- The original chart admits the base of the same actual affine-ray germ. -/
  base_mem : region (position base)
  /-- The retained step uses the original radius bank and original finite minimum. -/
  time_original : time = step radius radii
  /-- The retained physical query occurs strictly inside its explicit positive extension interval. -/
  time_bounds : 0 < time ∧ time < radius
  /-- The original chart's own physical region contains the retained query point. -/
  physical_mem : region (position (ray time))

set_option genInjectivity false in
/-- Coverage-cache provenance, region-membership and gate-sign laws for a tangent-coverage query. -/
structure TangentCoverageSelectionLaws {Ambient : Type u} {count : Nat}
    (region : Ambient → Prop) (regions : Fin count → Ambient → Prop)
    (slopes : Fin count → Fin 2 → Rational)
    (Covered : Ambient → Type v) (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count)
    (point : Ambient) (physical_mem : region point) (cached : Covered point) : Prop where
  /-- The complete selected cache is the original physical coverage operation at that same point and evidence. -/
  cached_original : cached = coverage point physical_mem
  /-- The returned original occurrence contains its same original physical query point. -/
  selected_mem : regions (selected point cached) point
  /-- Both original signed gate first jets are nonnegative at the returned original occurrence. -/
  closed_gates : 0 ≤ slopes (selected point cached) 0 ∧ 0 ≤ slopes (selected point cached) 1

set_option genInjectivity false in
/-- A retained finite radius bank and common ray step keep the original physical coverage cache and both gate-jet signs.

The selected occurrence belongs to the original physical region at that
same ray step. Each field retains its original chart, region, ray, slope
and error owners; no sector partition or lifted charge is part of this view.
-/
structure TangentCoverage {Ambient : Type u} {count : Nat}
    (position : Point Rational → Ambient) (region : Ambient → Prop) (regions : Fin count → Ambient → Prop)
    (ray : Rational → Point Rational) (base : Point Rational)
    (slopes errors : Fin count → Fin 2 → Rational) (radius : Rational)
    (Covered : Ambient → Type v) (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count) where
  /-- The already materialized occurrence-radius bank. -/
  radii : VectorData Rational count
  /-- The same retained common rational step. -/
  time : Rational
  /-- The complete original physical coverage cache at that same retained step. -/
  cached : Covered (position (ray time))
  /-- Radius-bank, ray-step and physical-membership laws. -/
  stepLaws : TangentCoverageStepLaws position region ray base slopes errors radius radii time
  /-- Coverage-cache provenance, region-membership and gate-sign laws. -/
  selectionLaws : TangentCoverageSelectionLaws region regions slopes Covered coverage selected
    (position (ray time)) stepLaws.physical_mem cached

namespace TangentCoverage

section

variable {Ambient : Type u} {count : Nat}
  {position : Point Rational → Ambient} {region : Ambient → Prop} {regions : Fin count → Ambient → Prop}
  {ray : Rational → Point Rational} {base : Point Rational}
  {slopes errors : Fin count → Fin 2 → Rational} {radius : Rational}
  {Covered : Ambient → Type v} {coverage : ∀ point, region point → Covered point}
  {selected : ∀ point, Covered point → Fin count}

/-- The full radius bank is the original finite signed-jet factory value. -/
theorem radii_original
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    value.radii = Chart.radii slopes errors :=
  value.stepLaws.radii_original

/-- The original chart admits the base of the same actual affine-ray germ. -/
theorem base_mem
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    region (position base) :=
  value.stepLaws.base_mem

/-- The retained step uses the original radius bank and original finite minimum. -/
theorem time_original
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    value.time = step radius value.radii :=
  value.stepLaws.time_original

/-- The retained physical query occurs strictly inside its explicit positive extension interval. -/
theorem time_bounds
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    0 < value.time ∧ value.time < radius :=
  value.stepLaws.time_bounds

/-- The original chart's own physical region contains the retained query point. -/
theorem physical_mem
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    region (position (ray value.time)) :=
  value.stepLaws.physical_mem

/-- The complete selected cache is the original physical coverage operation at that same point and evidence. -/
theorem cached_original
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    value.cached = coverage (position (ray value.time)) value.physical_mem :=
  value.selectionLaws.cached_original

/-- The returned original occurrence contains its same original physical query point. -/
theorem selected_mem
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    regions (selected _ value.cached) (position (ray value.time)) :=
  value.selectionLaws.selected_mem

/-- Both original signed gate first jets are nonnegative at the returned original occurrence. -/
theorem closed_gates
    (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected) :
    0 ≤ slopes (selected _ value.cached) 0 ∧ 0 ≤ slopes (selected _ value.cached) 1 :=
  value.selectionLaws.closed_gates

end

end TangentCoverage

/-- Original local domain evidence and genuine gate remainders certify the coverage query at one finite ray step. -/
private def tangentCoverCore {Ambient : Type u} {count : Nat}
    {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
    {domain : Point Rational → Prop} {region : Ambient → Prop}
    (chart : Chart position coordinates domain region)
    (box : Box) (boxInside : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ → domain point)
    (base direction : Point Rational) (centerInterior : box.StrictContains ⟨base.x, base.y⟩)
    (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (radius : Rational) (radiusPositive : 0 < radius)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ radius →
      box.Contains ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (regions : Fin count → Ambient → Prop) (Covered : Ambient → Type v)
    (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count)
    (coveredInside : ∀ point covered, regions (selected point covered) point)
    (gates : Fin count → Fin 2 → Rational → Rational) (slopes errors : Fin count → Fin 2 → Rational)
    (nonnegative : ∀ index side, 0 ≤ errors index side)
    (remainder : ∀ index side time, 0 < time → time < radius →
      (gates index side time - slopes index side * time) ^ 2 ≤ errors index side * time ^ 4)
    (gateInside : ∀ index time, 0 < time → time < radius → regions index (position (ray time)) →
      0 ≤ gates index 0 time ∧ 0 ≤ gates index 1 time) :
    TangentCoverage position region regions ray base slopes errors radius Covered coverage selected := by
  have baseMember := chart.image_mem base (boxInside base centerInterior.contains)
  let saved := radii slopes errors
  have savedPositive := radii_positive slopes errors nonnegative
  have bounds := step_bounds radius saved radiusPositive savedPositive
  let time := step radius saved
  have same := congrArg (fun point : Point Rational => box.Contains ⟨point.x, point.y⟩) (rayOriginal time)
  have member := Eq.mp same.symm (inside time bounds.1.le bounds.2.1.le)
  have domainMember := boxInside (ray time) member
  have physicalMember := chart.image_mem (ray time) domainMember
  let covered := coverage (position (ray time)) physicalMember
  let index := selected (position (ray time)) covered
  have coveredMember := coveredInside (position (ray time)) covered
  have admitted := gateInside index time bounds.1 bounds.2.1 coveredMember
  have small := bounds.2.2 index
  rewrite [radii_original] at small
  have actual := gateRadius_sound (slopes index 0) (slopes index 1)
    (errors index 0) (errors index 1) time (gates index 0 time) (gates index 1 time)
    (nonnegative index 0) (nonnegative index 1) bounds.1 small
    (remainder index 0 time bounds.1 bounds.2.1) (remainder index 1 time bounds.1 bounds.2.1)
    admitted.1 admitted.2
  exact ⟨saved, time, covered,
    ⟨rfl, baseMember, rfl, ⟨bounds.1, bounds.2.1⟩, physicalMember⟩,
    ⟨rfl, coveredMember, actual⟩⟩

/-- Original polynomial gate restrictions and retained quotient bounds construct a closed tangent-cone coverage witness.

The finite neighborhood is an explicit parameter-box extension of the
original chart, including boundary vertices of closed chart pieces. Each
physical occurrence supplies its two actual signed gate restrictions, zero
center values, formal derivative tables, retained Horner/Taylor objects
and genuine denominator floors. Their finite quotient remainder forces the
original physical coverage query to select an occurrence with two
nonnegative derivative gates. No tangent coverage or turn is assumed.
-/
def tangentCover {Ambient : Type u} {count : Nat}
    {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
    {domain : Point Rational → Prop} {region : Ambient → Prop}
    (chart : Chart position coordinates domain region)
    (box : Box) (boxInside : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ → domain point)
    (base direction : Point Rational) (centerInterior : box.StrictContains ⟨base.x, base.y⟩)
    (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (radius : Rational) (radiusPositive : 0 < radius)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ radius →
      box.Contains ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (regions : Fin count → Ambient → Prop) (Covered : Ambient → Type v)
    (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count)
    (coveredInside : ∀ point covered, regions (selected point covered) point)
    (numerator denominator numeratorDerivative denominatorDerivative : Fin count → Fin 2 → CoordinatePolynomial)
    (interval : Interval.Bounds) (centerInside : interval.Contains 0)
    (intervalInside : ∀ time : Rational, 0 ≤ time → time ≤ radius → interval.Contains time)
    (numeratorOriginal : ∀ index side, numeratorDerivative index side = Derivative.derivative (numerator index side))
    (denominatorOriginal : ∀ index side,
      denominatorDerivative index side = Derivative.derivative (denominator index side))
    (bounds : ∀ index side, Quotient.Values (numerator index side) (denominator index side)
      (numeratorDerivative index side) (denominatorDerivative index side) interval)
    (floors : Fin count → Fin 2 → Rational) (floorPositive : ∀ index side, 0 < floors index side)
    (lower : ∀ index side time, interval.Contains time → floors index side ≤ (denominator index side).eval time ^ 2)
    (slopes errors : Fin count → Fin 2 → Rational)
    (slopesOriginal : ∀ index side, slopes index side =
      ((numeratorDerivative index side).eval 0 * (denominator index side).eval 0 -
        (numerator index side).eval 0 * (denominatorDerivative index side).eval 0) /
          (denominator index side).eval 0 ^ 2)
    (errorsOriginal : ∀ index side, errors index side =
      Quotient.remainderBound (bounds index side).numeratorBounds (bounds index side).denominatorBounds
        (bounds index side).numeratorDerivativeBounds (bounds index side).denominatorDerivativeBounds
        (bounds index side).numeratorTaylor (bounds index side).denominatorTaylor (floors index side))
    (zero : ∀ index side, (numerator index side).eval 0 = 0)
    (gateInside : ∀ index time, 0 < time → time < radius → regions index (position (ray time)) →
      0 ≤ (numerator index 0).eval time / (denominator index 0).eval time ∧
        0 ≤ (numerator index 1).eval time / (denominator index 1).eval time) :
    TangentCoverage position region regions ray base slopes errors radius Covered coverage selected := by
  have nonnegative (index : Fin count) (side : Fin 2) : 0 ≤ errors index side := by
    let saved := bounds index side
    have first := Lipschitz.denseHornerSqBounds_nonneg (numerator index side) interval
    have last := Lipschitz.denseHornerSqBounds_nonneg (denominator index side) interval
    have firstJet := Lipschitz.denseHornerSqBounds_nonneg (numeratorDerivative index side) interval
    have lastJet := Lipschitz.denseHornerSqBounds_nonneg (denominatorDerivative index side) interval
    have firstValue : 0 ≤ saved.numeratorBounds.value := by
      rewrite [saved.numeratorBounds_original]
      exact first.1
    have lastValue : 0 ≤ saved.denominatorBounds.value := by
      rewrite [saved.denominatorBounds_original]
      exact last.1
    have lastSlope : 0 ≤ saved.denominatorBounds.slope := by
      rewrite [saved.denominatorBounds_original]
      exact last.2
    have firstJetValue : 0 ≤ saved.numeratorDerivativeBounds.value := by
      rewrite [saved.numeratorDerivativeBounds_original]
      exact firstJet.1
    have lastJetValue : 0 ≤ saved.denominatorDerivativeBounds.value := by
      rewrite [saved.denominatorDerivativeBounds_original]
      exact lastJet.1
    have firstTaylor : 0 ≤ saved.numeratorTaylor := by
      rewrite [saved.numeratorTaylor_original]
      exact (Taylor.taylorRemainderBound_pos _ _).le
    have lastTaylor : 0 ≤ saved.denominatorTaylor := by
      rewrite [saved.denominatorTaylor_original]
      exact (Taylor.taylorRemainderBound_pos _ _).le
    rewrite [errorsOriginal index side]
    exact Quotient.remainderBound_nonnegative _ _ _ _ _ _ _ (floorPositive index side)
      firstValue lastValue lastSlope firstJetValue lastJetValue firstTaylor lastTaylor
  have remainder (index : Fin count) (side : Fin 2) (time : Rational)
      (positive : 0 < time) (small : time < radius) :
      ((numerator index side).eval time / (denominator index side).eval time - slopes index side * time) ^ 2 ≤
        errors index side * time ^ 4 := by
    let saved := bounds index side
    have actual := Quotient.remainder_sq_le (numerator index side) (denominator index side)
      (numeratorDerivative index side) (denominatorDerivative index side) interval
      (numeratorOriginal index side) (denominatorOriginal index side)
      saved.numeratorBounds saved.denominatorBounds saved.numeratorDerivativeBounds saved.denominatorDerivativeBounds
      saved.numeratorBounds_original saved.denominatorBounds_original
      saved.numeratorDerivativeBounds_original saved.denominatorDerivativeBounds_original
      saved.numeratorTaylor saved.denominatorTaylor saved.numeratorTaylor_original saved.denominatorTaylor_original
      (floors index side) (floorPositive index side) (lower index side)
      (intervalInside time positive.le small.le) centerInside
    have slope := slopesOriginal index side
    have first := congrArg (fun polynomial : CoordinatePolynomial => polynomial.eval 0)
      (numeratorOriginal index side)
    have last := congrArg (fun polynomial : CoordinatePolynomial => polynomial.eval 0)
      (denominatorOriginal index side)
    rewrite [first, last] at slope
    rewrite [← slope, zero index side, Fraction.Field.zero_div_direct, ← errorsOriginal index side] at actual
    exact (show ((numerator index side).eval time / (denominator index side).eval time -
      slopes index side * time) ^ 2 =
      ((numerator index side).eval time / (denominator index side).eval time - 0 -
        slopes index side * (time - 0)) ^ 2 by ring1).trans_le
      (actual.trans_eq (by ring1))
  exact tangentCoverCore chart box boxInside base direction centerInterior ray rayOriginal
    radius radiusPositive inside
    regions Covered coverage selected coveredInside
    (fun index side time => (numerator index side).eval time / (denominator index side).eval time)
    slopes errors nonnegative remainder gateInside

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

section

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A genuine positive first jet and squared remainder preserve the actual gate's positive sign.

The original public gateRadius is evaluated on the negated single gate.
Negating its actual value and remainder reuses the existing signed gate
soundness theorem; neither a second sign algorithm nor new bound cache is
introduced. The true positive step and nonnegative error remain explicit.
-/
theorem positive_of_remainder {slope error time value : Rational}
    (slopePositive : 0 < slope) (nonnegative : 0 ≤ error) (positive : 0 < time)
    (small : time < gateRadius (-slope) 0 error 0)
    (remainder : (value - slope * time) ^ 2 ≤ error * time ^ 4) : 0 < value := by
  apply Arithmetic.lt_of_not_ge_direct
  intro valueNonpositive
  have valueNonnegative := Arithmetic.neg_le_neg_direct valueNonpositive
  rewrite [neg_zero] at valueNonnegative
  have reversed : (-value - -slope * time) ^ 2 ≤ error * time ^ 4 :=
    (show (-value - -slope * time) ^ 2 = (value - slope * time) ^ 2 by ring1).trans_le remainder
  have zero : ((0 : Rational) - 0 * time) ^ 2 ≤ (0 : Rational) * time ^ 4 := by
    rewrite [show ((0 : Rational) - 0 * time) ^ 2 = 0 by ring1, zero_mul]
    exact Basic.le_refl 0
  have actual := gateRadius_sound (-slope) 0 error 0 time (-value) 0 nonnegative (by decide)
    positive small reversed zero valueNonnegative (by decide)
  have negative := Arithmetic.neg_lt_neg_direct slopePositive
  rewrite [neg_zero] at negative
  exact negative.not_ge actual.1

end

section

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

/-- Materialize one radius protecting both positive gates at each original occurrence.

Each row is the minimum of the two original single-gate radii applied to
negated jets. Both positive gates are protected, including when their
original slopes or the other rows vanish.
-/
def interiorRadii {count : Nat} (slopes errors : Fin count → Fin 2 → Rational) : VectorData Rational count :=
  vectorOfFn fun index => min (gateRadius (-slopes index 0) 0 (errors index 0) 0)
    (gateRadius (-slopes index 1) 0 (errors index 1) 0)

/-- The complete occurrence-radius bank retains its exact two-gate factory. -/
theorem interiorRadii_factory {count : Nat} (slopes errors : Fin count → Fin 2 → Rational) :
    interiorRadii slopes errors = vectorOfFn (fun index =>
      min (gateRadius (-slopes index 0) 0 (errors index 0) 0)
        (gateRadius (-slopes index 1) 0 (errors index 1) 0)) := by rfl

/-- Read both single-gate radii at the same original occurrence. -/
theorem interiorRadii_original {count : Nat} (slopes errors : Fin count → Fin 2 → Rational)
    (index : Fin count) :
    (interiorRadii slopes errors).get index = min (gateRadius (-slopes index 0) 0 (errors index 0) 0)
      (gateRadius (-slopes index 1) 0 (errors index 1) 0) := by
  change (vectorOfFn _).get index = _
  rewrite [vectorOfFn_apply]
  rfl

/-- Every retained two-gate radius is positive when the original errors are nonnegative. -/
theorem interiorRadii_positive {count : Nat} (slopes errors : Fin count → Fin 2 → Rational)
    (nonnegative : ∀ index side, 0 ≤ errors index side) (index : Fin count) :
    0 < (interiorRadii slopes errors).get index := by
  rewrite [interiorRadii_original]
  exact Basic.lt_min
    (gateRadius_positive _ _ _ _ (nonnegative index 0) (by decide))
    (gateRadius_positive _ _ _ _ (nonnegative index 1) (by decide))

section

universe u

variable {Ambient : Type u} {count : Nat}
  {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
  {domain : Point Rational → Prop} {region : Ambient → Prop}
  (chart : Chart position coordinates domain region)
  (ray : Rational → Point Rational) (radius : Rational) (radiusPositive : 0 < radius)
  (rayDomain : ∀ time, 0 < time → time < radius → domain (ray time))
  (numerator denominator numeratorDerivative denominatorDerivative : Fin count → Fin 2 → CoordinatePolynomial)
  (interval : Interval.Bounds) (centerInside : interval.Contains 0)
  (intervalInside : ∀ time, 0 < time → time < radius → interval.Contains time)
  (numeratorOriginal : ∀ index side,
    numeratorDerivative index side = Derivative.derivative (numerator index side))
  (denominatorOriginal : ∀ index side,
    denominatorDerivative index side = Derivative.derivative (denominator index side))
  (bounds : ∀ index side, Quotient.Values (numerator index side) (denominator index side)
    (numeratorDerivative index side) (denominatorDerivative index side) interval)
  (floors : Fin count → Fin 2 → Rational) (floorPositive : ∀ index side, 0 < floors index side)
  (lower : ∀ index side time, interval.Contains time → floors index side ≤ (denominator index side).eval time ^ 2)
  (slopes errors : Fin count → Fin 2 → Rational)
  (slopesOriginal : ∀ index side, slopes index side =
    ((numeratorDerivative index side).eval 0 * (denominator index side).eval 0 -
      (numerator index side).eval 0 * (denominatorDerivative index side).eval 0) /
        (denominator index side).eval 0 ^ 2)
  (errorsOriginal : ∀ index side, errors index side =
    Quotient.remainderBound (bounds index side).numeratorBounds (bounds index side).denominatorBounds
      (bounds index side).numeratorDerivativeBounds (bounds index side).denominatorDerivativeBounds
      (bounds index side).numeratorTaylor (bounds index side).denominatorTaylor (floors index side))
  (zero : ∀ index side, (numerator index side).eval 0 = 0)
  (saved : VectorData Rational count) (savedOriginal : saved = interiorRadii slopes errors)
  (interiors : Fin count → Ambient → Prop)
  (gateInside : ∀ index time, 0 < time → time < radius →
    0 < (numerator index 0).eval time / (denominator index 0).eval time →
    0 < (numerator index 1).eval time / (denominator index 1).eval time →
    interiors index (position (ray time)))
  (first last : Fin count)

include chart radiusPositive rayDomain numeratorOriginal denominatorOriginal bounds centerInside intervalInside
  floorPositive lower slopesOriginal errorsOriginal zero savedOriginal gateInside

/-- Strict jets in two original occurrences yield both physical interiors at one retained finite ray step.

The same saved radius bank and six-cache quotient bounds determine the
common step. Original formal derivatives, interval points and squared
floors yield the actual positive gates. Ray-domain evidence is separate
from the physical-interior implications; neither extension coverage nor
a symmetric surface neighborhood is required.
-/
theorem interiors_at_step
    (firstStrict : 0 < slopes first 0 ∧ 0 < slopes first 1)
    (lastStrict : 0 < slopes last 0 ∧ 0 < slopes last 1) :
    0 < step radius saved ∧ step radius saved < radius ∧ domain (ray (step radius saved)) ∧
      region (position (ray (step radius saved))) ∧
      interiors first (position (ray (step radius saved))) ∧
      interiors last (position (ray (step radius saved))) := by
  have nonnegative (index : Fin count) (side : Fin 2) : 0 ≤ errors index side := by
    rewrite [errorsOriginal index side]
    exact (bounds index side).remainder_nonnegative _ (floorPositive index side)
  have savedPositive (index : Fin count) : 0 < saved.get index := by
    rewrite [savedOriginal]
    exact interiorRadii_positive slopes errors nonnegative index
  have small := step_bounds radius saved radiusPositive savedPositive
  have gates (index : Fin count) (strict : 0 < slopes index 0 ∧ 0 < slopes index 1) :
      0 < (numerator index 0).eval (step radius saved) / (denominator index 0).eval (step radius saved) ∧
      0 < (numerator index 1).eval (step radius saved) / (denominator index 1).eval (step radius saved) := by
    have rowOriginal := (congrArg (fun values : VectorData Rational count => values.get index) savedOriginal).trans
      (interiorRadii_original slopes errors index)
    have row := (small.2.2 index).trans_eq rowOriginal
    have remainder (side : Fin 2) :
        ((numerator index side).eval (step radius saved) / (denominator index side).eval (step radius saved) -
          slopes index side * step radius saved) ^ 2 ≤ errors index side * step radius saved ^ 4 := by
      rewrite [slopesOriginal index side, errorsOriginal index side]
      exact (bounds index side).remainder_sq_le_zero (numeratorOriginal index side)
        (denominatorOriginal index side) _ (floorPositive index side) (lower index side)
        centerInside (zero index side) _ (intervalInside _ small.1 small.2.1)
    exact ⟨positive_of_remainder strict.1 (nonnegative index 0) small.1
        (row.trans_le (Basic.min_le_left _ _)) (remainder 0),
      positive_of_remainder strict.2 (nonnegative index 1) small.1
        (row.trans_le (Basic.min_le_right _ _)) (remainder 1)⟩
  have firstGates := gates first firstStrict
  have lastGates := gates last lastStrict
  have admitted := rayDomain _ small.1 small.2.1
  exact ⟨small.1, small.2.1, admitted, chart.image_mem _ admitted,
    gateInside first _ small.1 small.2.1 firstGates.1 firstGates.2,
    gateInside last _ small.1 small.2.1 lastGates.1 lastGates.2⟩

/-- Independent physical-interior separation excludes overlapping strict tangent gates.

The contradiction uses the same explicitly computed chart-ray point in
both original physical interiors. Separation is a genuine geometric input;
no sector count, winding or full-turn assertion is assumed.
-/
theorem strict_gates_disjoint
    (separated : ∀ point, ¬ (interiors first point ∧ interiors last point)) :
    ¬ ((0 < slopes first 0 ∧ 0 < slopes first 1) ∧ (0 < slopes last 0 ∧ 0 < slopes last 1)) := by
  intro overlap
  have actual := interiors_at_step chart ray radius radiusPositive rayDomain
    numerator denominator numeratorDerivative denominatorDerivative interval centerInside intervalInside
    numeratorOriginal denominatorOriginal bounds floors floorPositive lower slopes errors slopesOriginal errorsOriginal
    zero saved savedOriginal interiors gateInside first last overlap.1 overlap.2
  exact separated _ actual.2.2.2.2

end

end

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage

open Purelib.Geometry.Plane
open Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Fin

universe u v w

variable {Ambient : Type u} {count : Nat} {position : Point Rational → Ambient} {region : Ambient → Prop}
  {regions : Fin count → Ambient → Prop} {ray : Rational → Point Rational} {base : Point Rational}
  {slopes errors : Fin count → Fin 2 → Rational} {radius : Rational} {Covered : Ambient → Type v}
  {coverage : ∀ point, region point → Covered point} {selected : ∀ point, Covered point → Fin count}
  (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected)

/-- An already retained selector index of the same original physical coverage payload. -/
abbrev SelectedIndex : Type := { index : Fin count // index = selected _ value.cached }

/-- The actual selected row's two genuine gate jets give its proper original sector's closed determinant gates.

Only the same saved query index and this incident occurrence's rays and
covectors are required. Other coverage rows need no sector or orientation.
Own-boundary annihilation and strict inward values retain the actual gate
representations; neither incidence localization nor physical separation is
inferred from point coverage.
-/
theorem selected_sector_gates (chosen : value.SelectedIndex)
    (initial terminal : Point Rational) (firstSide lastSide : Fin 2)
    (coefficients : Fin 2 → Point Rational) (velocity : Point Rational)
    (slopesOriginal : ∀ side, slopes chosen.val side =
      (coefficients side).x * velocity.x + (coefficients side).y * velocity.y)
    (orientation : 0 < positionDeterminant initial terminal)
    (firstZero : (coefficients firstSide).x * initial.x + (coefficients firstSide).y * initial.y = 0)
    (firstInward : 0 < (coefficients firstSide).x * terminal.x + (coefficients firstSide).y * terminal.y)
    (lastZero : (coefficients lastSide).x * terminal.x + (coefficients lastSide).y * terminal.y = 0)
    (lastInward : 0 < (coefficients lastSide).x * initial.x + (coefficients lastSide).y * initial.y) :
    0 ≤ positionDeterminant initial velocity ∧ 0 ≤ positionDeterminant velocity terminal := by
  have closed : 0 ≤ slopes chosen.val 0 ∧ 0 ≤ slopes chosen.val 1 :=
    Eq.mp (congrArg (fun index => 0 ≤ slopes index 0 ∧ 0 ≤ slopes index 1) chosen.property.symm)
      value.closed_gates
  have gate (side : Fin 2) : 0 ≤ slopes chosen.val side := by
    rcases Cases.bBackwardSampleFinTwoCases side with zero | one
    · rewrite [zero]
      exact closed.1
    · rewrite [one]
      exact closed.2
  have first := Sector.initial_gate_signs initial terminal (coefficients firstSide) velocity
    orientation firstZero firstInward
  have last := Sector.terminal_gate_signs initial terminal (coefficients lastSide) velocity
    orientation lastZero lastInward
  exact ⟨first.1.mpr ((gate firstSide).trans_eq (slopesOriginal firstSide)),
    last.1.mpr ((gate lastSide).trans_eq (slopesOriginal lastSide))⟩

variable (chosen : value.SelectedIndex)
  {Index : Type w} (occurrences : Fin count → Index) (first last : Index → Point Rational)
  (firstSide lastSide : Fin count → Fin 2) (coefficients : Fin count → Fin 2 → Point Rational)
  (velocity : Point Rational)
  (slopesOriginal : ∀ index side, slopes index side =
    (coefficients index side).x * velocity.x + (coefficients index side).y * velocity.y)
  (orientations : ∀ index, 0 < positionDeterminant (first (occurrences index)) (last (occurrences index)))
  (firstZero : ∀ index, (coefficients index (firstSide index)).x * (first (occurrences index)).x +
    (coefficients index (firstSide index)).y * (first (occurrences index)).y = 0)
  (firstInward : ∀ index, 0 < (coefficients index (firstSide index)).x * (last (occurrences index)).x +
    (coefficients index (firstSide index)).y * (last (occurrences index)).y)
  (lastZero : ∀ index, (coefficients index (lastSide index)).x * (last (occurrences index)).x +
    (coefficients index (lastSide index)).y * (last (occurrences index)).y = 0)
  (lastInward : ∀ index, 0 < (coefficients index (lastSide index)).x * (first (occurrences index)).x +
    (coefficients index (lastSide index)).y * (first (occurrences index)).y)

include slopesOriginal orientations firstZero firstInward lastZero lastInward in
/-- Actual gate covectors give both closed determinant gates of the same saved physical occurrence.

The original ray velocity contracts with the retained formal gate first
jets. Proper original boundary rays, own-boundary annihilation and strict
inward values give the positive determinant factors. Only the completed
coverage certificate is read; no physical query or radius is reconstructed.
-/
theorem sector_gates :
    0 ≤ positionDeterminant (first (occurrences chosen.val)) velocity ∧
      0 ≤ positionDeterminant velocity (last (occurrences chosen.val)) := by
  exact value.selected_sector_gates chosen (first (occurrences chosen.val)) (last (occurrences chosen.val))
    (firstSide chosen.val) (lastSide chosen.val) (coefficients chosen.val) velocity (slopesOriginal chosen.val)
    (orientations chosen.val) (firstZero chosen.val) (firstInward chosen.val) (lastZero chosen.val)
    (lastInward chosen.val)

/-- Adopt the original physical coverage selection as its same owned closed-sector occurrence.

The occurrence map and all ray, gate and chart operands retain their
original owners. The supplied index is adopted without executing its original selector.
The full coverage payload, selected point, domain proof,
finite radius bank and step remain those of the supplied certificate.
-/
def sectorSelection : Sector.ClosedSelection first last velocity :=
  ⟨occurrences chosen.val,
    value.sector_gates chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
      orientations firstZero firstInward lastZero lastInward⟩

/-- The complete adopter retains the actual saved query index and its genuine covector-derived gates. -/
theorem sectorSelection_factory :
    value.sectorSelection chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
      orientations firstZero firstInward lastZero lastInward =
      ⟨occurrences chosen.val,
        value.sector_gates chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
          orientations firstZero firstInward lastZero lastInward⟩ := by rfl

/-- The adopted occurrence is exactly the same retained index followed by its original occurrence map. -/
theorem sectorSelection_index :
    (value.sectorSelection chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
      orientations firstZero firstInward lastZero lastInward).val = occurrences chosen.val := by rfl

/-- The original selector equation identifies the same occurrence without evaluating the selector or chart again. -/
theorem sectorSelection_selected :
    (value.sectorSelection chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
      orientations firstZero firstInward lastZero lastInward).val = occurrences (selected _ value.cached) :=
  (value.sectorSelection_index chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
    orientations firstZero firstInward lastZero lastInward).trans (congrArg occurrences chosen.property)

end Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order

/-- A genuine negative center and squared secant estimate preserve the sign within the original gate radius.

The same finite gateRadius budget is used inclusively. The positive
padding in its denominator also handles zero variation and zero time;
no derivative, Taylor cache or new radius operation is introduced.
-/
theorem negative_of_secant {center variation time value : Rational}
    (negative : center < 0) (nonnegative : 0 ≤ variation) (timeNonnegative : 0 ≤ time)
    (small : time ≤ gateRadius center 0 variation 0)
    (secant : (value - center) ^ 2 ≤ variation * time ^ 2) : value < 0 := by
  let budget := gateRadius center 0 variation 0
  have budgetOriginal : budget = min 1 (center ^ 2 / (variation + 1)) := by
    dsimp only [budget, gateRadius]
    rewrite [ite_eq_left negative]
    rfl
  have budgetPositive : 0 < budget := gateRadius_positive _ _ _ _ nonnegative (by decide)
  have belowOne : budget ≤ 1 := budgetOriginal.trans_le (Basic.min_le_left _ _)
  have below : budget ≤ center ^ 2 / (variation + 1) :=
    budgetOriginal.trans_le (Basic.min_le_right _ _)
  have divisorPositive : 0 < variation + 1 := nonnegative.trans_lt (by
    have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) variation
    exact (show variation = variation + 0 by ring1).trans_lt translated)
  have paid : budget * (variation + 1) ≤ center ^ 2 := (Field.le_div_iff_pos divisorPositive).mp below
  have timeSquare : time ^ 2 ≤ budget := by
    have first := Arithmetic.pow_le_pow_direct timeNonnegative small 2
    have second : budget ^ 2 ≤ budget :=
      (show budget ^ 2 = budget * budget by ring1).trans_le
        ((Arithmetic.mul_le_mul_of_nonneg_right_direct belowOne budgetPositive.le).trans_eq (by ring1))
    exact first.trans second
  have addOne : variation < variation + 1 := by
    have translated := Arithmetic.add_lt_add_left_direct (by decide : (0 : Rational) < 1) variation
    exact (show variation = variation + 0 by ring1).trans_lt translated
  have strict : variation * time ^ 2 < center ^ 2 := by
    calc
      variation * time ^ 2 ≤ variation * budget :=
        Arithmetic.mul_le_mul_of_nonneg_left_direct timeSquare nonnegative
      _ < (variation + 1) * budget := Arithmetic.mul_lt_mul_of_pos_right_direct addOne budgetPositive
      _ = budget * (variation + 1) := by ring1
      _ ≤ center ^ 2 := paid
  apply Arithmetic.lt_of_not_ge_direct
  intro valueNonnegative
  have lower : -center ≤ value - center :=
    (show -center = 0 - center by ring1).trans_le (Arithmetic.sub_le_sub_right_direct valueNonnegative center)
  have negativeCenter : 0 < -center :=
    (show (0 : Rational) = -0 by ring1).trans_lt (Arithmetic.neg_lt_neg_direct negative)
  have squares := Arithmetic.pow_le_pow_direct negativeCenter.le lower 2
  have actual : variation * time ^ 2 < (-center) ^ 2 := strict.trans_eq (by ring1)
  exact (actual.trans_le (squares.trans secant)).false

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

universe u v

/-- Original negative separating margins localize a supplied physical coverage payload at its actual query time.

The original quotient caches and positive denominator floors pay each
separating gate's squared secant. The retained payload supplies its own
selected cell and physical membership. Its actual time lies in the same
interval and inside every nonincident margin budget. The conclusion
identifies that same selected cell using the original incidence predicate.
-/
theorem selected_incident_of_time_bounds
    {Ambient : Type u} {count : Nat} {position : Point Rational → Ambient}
    {regions : Fin count → Ambient → Prop} {ray : Rational → Point Rational} {base : Point Rational}
    {Covered : Ambient → Type v} {selected : ∀ point, Covered point → Fin count}
    (time : Rational) (timeNonnegative : 0 ≤ time) (cached : Covered (position (ray time)))
    (selectedMember : regions (selected _ cached) (position (ray time)))
    (incident : Fin count → Bool) (gates : Fin count → Ambient → Rational)
    (numerators denominators numeratorDerivatives denominatorDerivatives : Fin count → CoordinatePolynomial)
    (interval : Interval.Bounds) (centerInside : interval.Contains 0) (queryInside : interval.Contains time)
    (values : ∀ index, Quotient.Values (numerators index) (denominators index)
      (numeratorDerivatives index) (denominatorDerivatives index) interval)
    (floors : Fin count → Rational) :
    (∀ index, 0 < floors index) →
    (∀ index time, interval.Contains time → floors index ≤ (denominators index).eval time ^ 2) →
    ray 0 = base →
    (∀ index time, interval.Contains time →
      gates index (position (ray time)) = (numerators index).eval time / (denominators index).eval time) →
    ∀ (centers variations : Fin count → Rational),
    (∀ index, centers index = gates index (position base)) →
    (∀ index, variations index =
      Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds (floors index)) →
    (∀ index, incident index = false → centers index < 0) →
    (∀ index, incident index = false →
      time ≤ gateRadius (centers index) 0 (variations index) 0) →
    (∀ index point, regions index point → 0 ≤ gates index point) →
    incident (selected _ cached) = true := by
  intro floorPositive lower rayBase restrictions centers variations centersOriginal variationsOriginal
    margins timeBounds cellGates
  let index := selected _ cached
  cases original : incident index with
  | true => rfl
  | false =>
    have numeratorBounds := Lipschitz.denseHornerSqBounds_nonneg (numerators index) interval
    have denominatorBounds := Lipschitz.denseHornerSqBounds_nonneg (denominators index) interval
    have numeratorValue : 0 ≤ (values index).numeratorBounds.value := by
      rewrite [(values index).numeratorBounds_original]
      exact numeratorBounds.1
    have numeratorSlope : 0 ≤ (values index).numeratorBounds.slope := by
      rewrite [(values index).numeratorBounds_original]
      exact numeratorBounds.2
    have denominatorValue : 0 ≤ (values index).denominatorBounds.value := by
      rewrite [(values index).denominatorBounds_original]
      exact denominatorBounds.1
    have denominatorSlope : 0 ≤ (values index).denominatorBounds.slope := by
      rewrite [(values index).denominatorBounds_original]
      exact denominatorBounds.2
    have variationNonnegative : 0 ≤ variations index := by
      rewrite [variationsOriginal index]
      exact Quotient.differenceBound_nonnegative _ _ _ (floorPositive index)
        numeratorValue numeratorSlope denominatorValue denominatorSlope
    have centerReading : (numerators index).eval 0 / (denominators index).eval 0 = centers index :=
      (restrictions index 0 centerInside).symm.trans
        ((congrArg (fun native : Point Rational => gates index (position native)) rayBase).trans
          (centersOriginal index).symm)
    have paid := Quotient.difference_sq_le (numerators index) (denominators index) interval
      (values index).numeratorBounds (values index).denominatorBounds
      (values index).numeratorBounds_original (values index).denominatorBounds_original
      (floors index) (floorPositive index) (lower index) queryInside centerInside
    have sameScale : Quotient.differenceBound (values index).numeratorBounds
        (values index).denominatorBounds (floors index) * (time - 0) ^ 2 =
        variations index * time ^ 2 := by
      rewrite [variationsOriginal index]
      ring1
    have secant : ((numerators index).eval time / (denominators index).eval time -
        centers index) ^ 2 ≤ variations index * time ^ 2 :=
      ((congrArg (fun center : Rational =>
        ((numerators index).eval time / (denominators index).eval time - center) ^ 2)
          centerReading).symm).trans_le (paid.trans_eq sameScale)
    have negative := negative_of_secant (margins index original) variationNonnegative
      timeNonnegative (timeBounds index original) secant
    have nonnegative := (cellGates index _ selectedMember).trans_eq (restrictions index _ queryInside)
    exact False.elim (negative.2 nonnegative)

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage

open Purelib.Geometry.Surfaces.Atlas
open Purelib.Geometry.Plane (Point)
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds
open Purelib.Data.Rat.Fraction.Order

universe u v

variable {count : Nat} {Ambient : Type u} {position : Point Rational → Ambient} {region : Ambient → Prop}
  {regions : Fin count → Ambient → Prop} {ray : Rational → Point Rational} {base : Point Rational}
  {slopes errors : Fin count → Fin 2 → Rational} {Covered : Ambient → Type v}
  {coverage : ∀ point, region point → Covered point} {selected : ∀ point, Covered point → Fin count}

/-- A scalar column supplies the first original gate slot and retains zero in the other slot. -/
private def firstColumn (values : Fin count → Rational) (index : Fin count) (side : Fin 2) : Rational :=
  if side.val = 0 then values index else 0

/-- A saved margin budget bank is an exact certified view of the original radius factory. -/
abbrev MarginRadii (centers variations : Fin count → Rational) :=
  { saved : VectorData Rational count // saved = Chart.radii
      (fun index side => if side.val = 0 then centers index else 0)
      (fun index side => if side.val = 0 then variations index else 0) }

/-- A saved calibrated extension retains the same original finite step factory and margin bank. -/
abbrev Calibration (extension : Rational) {centers variations : Fin count → Rational}
    (margins : MarginRadii centers variations) :=
  { value : Rational // value = Chart.step extension margins.val }

/-- The actual original tangent-coverage certificate keeps its complete radius-indexed owner. -/
abbrev AtRadius (radius : Rational) :=
  TangentCoverage position region regions ray base slopes errors radius Covered coverage selected

set_option genInjectivity false in
/-- Original margin, extension and complete coverage caches form one dependent supplied request record. -/
structure Calibrated (extension : Rational) (centers variations : Fin count → Rational) where
  /-- The retained margin radius bank. -/
  margins : MarginRadii centers variations
  /-- The retained calibrated extension bound for those margins. -/
  calibrated : Calibration extension margins
  /-- The same complete original tangent-coverage query retained in a calibrated request. -/
  query : AtRadius (position := position) (region := region) (regions := regions) (ray := ray) (base := base)
    (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage) (selected := selected)
    calibrated.val

/-- Nonnegative original secant scales make the unchanged margin factory's rows positive. -/
private theorem margin_positive (centers variations : Fin count → Rational)
    (nonnegative : ∀ index, 0 ≤ variations index) (margins : MarginRadii centers variations) (index : Fin count) :
    0 < margins.val.get index := by
  rewrite [margins.property]
  apply Chart.radii_positive
  intro entry side
  split
  · exact nonnegative entry
  · decide

/-- The original finite minimum gives the cached calibrated extension its genuine bounds. -/
theorem calibration_bounds (extension : Rational) (extensionPositive : 0 < extension)
    (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
    (margins : MarginRadii centers variations) (calibrated : Calibration extension margins) :
    0 < calibrated.val ∧ calibrated.val < extension ∧ ∀ index, calibrated.val < margins.val.get index := by
  have bounds := Chart.step_bounds extension margins.val extensionPositive
    (margin_positive centers variations nonnegative margins)
  exact ⟨bounds.1.trans_eq calibrated.property.symm, calibrated.property.trans_lt bounds.2.1,
    fun index => calibrated.property.trans_lt (bounds.2.2 index)⟩

/-- Every completed query remains inside each actual margin budget through its original extension and cached step. -/
theorem calibrated_time_bounds (extension : Rational) (extensionPositive : 0 < extension)
    (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
    (request : Calibrated (position := position) (region := region) (regions := regions) (ray := ray) (base := base)
      (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage) (selected := selected)
      extension centers variations) (index : Fin count) :
    request.query.time ≤ Chart.gateRadius (centers index) 0 (variations index) 0 := by
  have extensionBound := (calibration_bounds extension extensionPositive centers variations nonnegative
    request.margins request.calibrated).2.2 index
  have row : request.margins.val.get index = Chart.gateRadius (centers index) 0 (variations index) 0 :=
    (congrArg (fun saved : VectorData Rational count => saved.get index) request.margins.property).trans
      (Chart.radii_original (firstColumn centers) (firstColumn variations) index)
  exact ((request.query.time_bounds.2.trans extensionBound).le).trans_eq row

/-- Calibrate the original extension and construct one fresh query only when its complete cache is missing.

A whole Some request returns before all field callbacks and projections.
Individual saved margin, extension and query caches are adopted verbatim.
Only absent work uses the original radii, step and tangentCover factories;
the actual chart, row, gate, bound and physical coverage owners are retained.
-/
def ofCalibratedBounds {Ambient : Type u} {count : Nat}
    {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
    {domain : Point Rational → Prop} {region : Ambient → Prop}
    (chart : Chart position coordinates domain region)
    (box : Box) (boxInside : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ → domain point)
    (base direction : Point Rational) (centerInterior : box.StrictContains ⟨base.x, base.y⟩)
    (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (extension : Rational) (extensionPositive : 0 < extension)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ extension →
      box.Contains ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (regions : Fin count → Ambient → Prop) (Covered : Ambient → Type v)
    (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count)
    (coveredInside : ∀ point covered, regions (selected point covered) point)
    (numerator denominator numeratorDerivative denominatorDerivative : Fin count → Fin 2 → CoordinatePolynomial)
    (interval : Interval.Bounds) (centerInside : interval.Contains 0)
    (intervalInside : ∀ time : Rational, 0 ≤ time → time ≤ extension → interval.Contains time)
    (numeratorOriginal : ∀ index side, numeratorDerivative index side = Derivative.derivative (numerator index side))
    (denominatorOriginal : ∀ index side,
      denominatorDerivative index side = Derivative.derivative (denominator index side))
    (bounds : ∀ index side, Quotient.Values (numerator index side) (denominator index side)
      (numeratorDerivative index side) (denominatorDerivative index side) interval)
    (floors : Fin count → Fin 2 → Rational) (floorPositive : ∀ index side, 0 < floors index side)
    (lower : ∀ index side time, interval.Contains time → floors index side ≤ (denominator index side).eval time ^ 2)
    (slopes errors : Fin count → Fin 2 → Rational)
    (slopesOriginal : ∀ index side, slopes index side =
      ((numeratorDerivative index side).eval 0 * (denominator index side).eval 0 -
        (numerator index side).eval 0 * (denominatorDerivative index side).eval 0) /
          (denominator index side).eval 0 ^ 2)
    (errorsOriginal : ∀ index side, errors index side =
      Quotient.remainderBound (bounds index side).numeratorBounds (bounds index side).denominatorBounds
        (bounds index side).numeratorDerivativeBounds (bounds index side).denominatorDerivativeBounds
        (bounds index side).numeratorTaylor (bounds index side).denominatorTaylor (floors index side))
    (zero : ∀ index side, (numerator index side).eval 0 = 0)
    (gateInside : ∀ index time, 0 < time → time < extension → regions index (position (ray time)) →
      0 ≤ (numerator index 0).eval time / (denominator index 0).eval time ∧
        0 ≤ (numerator index 1).eval time / (denominator index 1).eval time)
    (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
    (saved : Option (Calibrated (position := position) (region := region) (regions := regions) (ray := ray)
      (base := base) (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage)
      (selected := selected) extension centers variations))
    (savedMargins : Unit → Option (MarginRadii centers variations))
    (savedCalibration : (margins : MarginRadii centers variations) → Option (Calibration extension margins))
    (savedQuery : (margins : MarginRadii centers variations) → (calibrated : Calibration extension margins) →
      Option (AtRadius (position := position) (region := region) (regions := regions) (ray := ray) (base := base)
        (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage)
        (selected := selected) calibrated.val)) :
    Calibrated (position := position) (region := region) (regions := regions) (ray := ray) (base := base)
      (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage) (selected := selected)
      extension centers variations :=
  match saved with
  | some retained => retained
  | none =>
    let margins := match savedMargins () with
      | some retained => retained
      | none => ⟨Chart.radii (firstColumn centers) (firstColumn variations), rfl⟩
    let calibrated := match savedCalibration margins with
      | some retained => retained
      | none => ⟨Chart.step extension margins.val, rfl⟩
    let query := match savedQuery margins calibrated with
      | some retained => retained
      | none =>
        let calibratedBounds := calibration_bounds extension extensionPositive centers variations nonnegative
          margins calibrated
        Chart.tangentCover chart box boxInside base direction centerInterior ray rayOriginal
          calibrated.val calibratedBounds.1
          (fun time lower upper => inside time lower (upper.trans calibratedBounds.2.1.le))
          regions Covered coverage selected coveredInside numerator denominator
          numeratorDerivative denominatorDerivative
          interval centerInside
          (fun time lower upper => intervalInside time lower (upper.trans calibratedBounds.2.1.le))
          numeratorOriginal denominatorOriginal bounds floors floorPositive lower
          slopes errors slopesOriginal errorsOriginal
          zero (fun index time positive small member =>
            gateInside index time positive (small.trans_le calibratedBounds.2.1.le) member)
    ⟨margins, calibrated, query⟩

/-- The complete factory retains the same Some/None order and exact original tangentCover invocation. -/
theorem ofCalibratedBounds_factory {Ambient : Type u} {count : Nat}
    {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
    {domain : Point Rational → Prop} {region : Ambient → Prop}
    (chart : Chart position coordinates domain region)
    (box : Box) (boxInside : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ → domain point)
    (base direction : Point Rational) (centerInterior : box.StrictContains ⟨base.x, base.y⟩)
    (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (extension : Rational) (extensionPositive : 0 < extension)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ extension →
      box.Contains ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (regions : Fin count → Ambient → Prop) (Covered : Ambient → Type v)
    (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count)
    (coveredInside : ∀ point covered, regions (selected point covered) point)
    (numerator denominator numeratorDerivative denominatorDerivative : Fin count → Fin 2 → CoordinatePolynomial)
    (interval : Interval.Bounds) (centerInside : interval.Contains 0)
    (intervalInside : ∀ time : Rational, 0 ≤ time → time ≤ extension → interval.Contains time)
    (numeratorOriginal : ∀ index side, numeratorDerivative index side = Derivative.derivative (numerator index side))
    (denominatorOriginal : ∀ index side,
      denominatorDerivative index side = Derivative.derivative (denominator index side))
    (bounds : ∀ index side, Quotient.Values (numerator index side) (denominator index side)
      (numeratorDerivative index side) (denominatorDerivative index side) interval)
    (floors : Fin count → Fin 2 → Rational) (floorPositive : ∀ index side, 0 < floors index side)
    (lower : ∀ index side time, interval.Contains time → floors index side ≤ (denominator index side).eval time ^ 2)
    (slopes errors : Fin count → Fin 2 → Rational)
    (slopesOriginal : ∀ index side, slopes index side =
      ((numeratorDerivative index side).eval 0 * (denominator index side).eval 0 -
        (numerator index side).eval 0 * (denominatorDerivative index side).eval 0) /
          (denominator index side).eval 0 ^ 2)
    (errorsOriginal : ∀ index side, errors index side =
      Quotient.remainderBound (bounds index side).numeratorBounds (bounds index side).denominatorBounds
        (bounds index side).numeratorDerivativeBounds (bounds index side).denominatorDerivativeBounds
        (bounds index side).numeratorTaylor (bounds index side).denominatorTaylor (floors index side))
    (zero : ∀ index side, (numerator index side).eval 0 = 0)
    (gateInside : ∀ index time, 0 < time → time < extension → regions index (position (ray time)) →
      0 ≤ (numerator index 0).eval time / (denominator index 0).eval time ∧
        0 ≤ (numerator index 1).eval time / (denominator index 1).eval time)
    (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
    (saved : Option (Calibrated (position := position) (region := region) (regions := regions) (ray := ray)
      (base := base) (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage)
      (selected := selected) extension centers variations))
    (savedMargins : Unit → Option (MarginRadii centers variations))
    (savedCalibration : (margins : MarginRadii centers variations) → Option (Calibration extension margins))
    (savedQuery : (margins : MarginRadii centers variations) → (calibrated : Calibration extension margins) →
      Option (AtRadius (position := position) (region := region) (regions := regions) (ray := ray) (base := base)
        (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage)
        (selected := selected) calibrated.val)) :
    ofCalibratedBounds chart box boxInside base direction centerInterior ray rayOriginal
      extension extensionPositive inside
      regions Covered coverage selected coveredInside numerator denominator
          numeratorDerivative denominatorDerivative
      interval centerInside intervalInside numeratorOriginal denominatorOriginal bounds floors floorPositive lower
      slopes errors slopesOriginal errorsOriginal zero gateInside centers variations nonnegative saved savedMargins
      savedCalibration savedQuery =
  match saved with
  | some retained => retained
  | none =>
    let margins := match savedMargins () with
      | some retained => retained
      | none => ⟨Chart.radii
          (fun index side => if side.val = 0 then centers index else 0)
          (fun index side => if side.val = 0 then variations index else 0), rfl⟩
    let calibrated := match savedCalibration margins with
      | some retained => retained
      | none => ⟨Chart.step extension margins.val, rfl⟩
    let query := match savedQuery margins calibrated with
      | some retained => retained
      | none =>
        let calibratedBounds := calibration_bounds extension extensionPositive centers variations nonnegative
          margins calibrated
        Chart.tangentCover chart box boxInside base direction centerInterior ray rayOriginal
          calibrated.val calibratedBounds.1
          (fun time lower upper => inside time lower (upper.trans calibratedBounds.2.1.le))
          regions Covered coverage selected coveredInside numerator denominator
          numeratorDerivative denominatorDerivative
          interval centerInside
          (fun time lower upper => intervalInside time lower (upper.trans calibratedBounds.2.1.le))
          numeratorOriginal denominatorOriginal bounds floors floorPositive lower
          slopes errors slopesOriginal errorsOriginal
          zero (fun index time positive small member =>
            gateInside index time positive (small.trans_le calibratedBounds.2.1.le) member)
    ⟨margins, calibrated, query⟩
 := by rfl

/-- A complete cached request returns exactly the original tuple before any missing work. -/
theorem ofCalibratedBounds_some {Ambient : Type u} {count : Nat}
    {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
    {domain : Point Rational → Prop} {region : Ambient → Prop}
    (chart : Chart position coordinates domain region)
    (box : Box) (boxInside : ∀ point : Point Rational, box.Contains ⟨point.x, point.y⟩ → domain point)
    (base direction : Point Rational) (centerInterior : box.StrictContains ⟨base.x, base.y⟩)
    (ray : Rational → Point Rational)
    (rayOriginal : ∀ time, ray time = ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (extension : Rational) (extensionPositive : 0 < extension)
    (inside : ∀ time : Rational, 0 ≤ time → time ≤ extension →
      box.Contains ⟨base.x + time * direction.x, base.y + time * direction.y⟩)
    (regions : Fin count → Ambient → Prop) (Covered : Ambient → Type v)
    (coverage : ∀ point, region point → Covered point)
    (selected : ∀ point, Covered point → Fin count)
    (coveredInside : ∀ point covered, regions (selected point covered) point)
    (numerator denominator numeratorDerivative denominatorDerivative : Fin count → Fin 2 → CoordinatePolynomial)
    (interval : Interval.Bounds) (centerInside : interval.Contains 0)
    (intervalInside : ∀ time : Rational, 0 ≤ time → time ≤ extension → interval.Contains time)
    (numeratorOriginal : ∀ index side, numeratorDerivative index side = Derivative.derivative (numerator index side))
    (denominatorOriginal : ∀ index side,
      denominatorDerivative index side = Derivative.derivative (denominator index side))
    (bounds : ∀ index side, Quotient.Values (numerator index side) (denominator index side)
      (numeratorDerivative index side) (denominatorDerivative index side) interval)
    (floors : Fin count → Fin 2 → Rational) (floorPositive : ∀ index side, 0 < floors index side)
    (lower : ∀ index side time, interval.Contains time → floors index side ≤ (denominator index side).eval time ^ 2)
    (slopes errors : Fin count → Fin 2 → Rational)
    (slopesOriginal : ∀ index side, slopes index side =
      ((numeratorDerivative index side).eval 0 * (denominator index side).eval 0 -
        (numerator index side).eval 0 * (denominatorDerivative index side).eval 0) /
          (denominator index side).eval 0 ^ 2)
    (errorsOriginal : ∀ index side, errors index side =
      Quotient.remainderBound (bounds index side).numeratorBounds (bounds index side).denominatorBounds
        (bounds index side).numeratorDerivativeBounds (bounds index side).denominatorDerivativeBounds
        (bounds index side).numeratorTaylor (bounds index side).denominatorTaylor (floors index side))
    (zero : ∀ index side, (numerator index side).eval 0 = 0)
    (gateInside : ∀ index time, 0 < time → time < extension → regions index (position (ray time)) →
      0 ≤ (numerator index 0).eval time / (denominator index 0).eval time ∧
        0 ≤ (numerator index 1).eval time / (denominator index 1).eval time)
    (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
    (retained : Calibrated (position := position) (region := region) (regions := regions) (ray := ray)
      (base := base) (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage)
      (selected := selected) extension centers variations)
    (savedMargins : Unit → Option (MarginRadii centers variations))
    (savedCalibration : (margins : MarginRadii centers variations) → Option (Calibration extension margins))
    (savedQuery : (margins : MarginRadii centers variations) → (calibrated : Calibration extension margins) →
      Option (AtRadius (position := position) (region := region) (regions := regions) (ray := ray) (base := base)
        (slopes := slopes) (errors := errors) (Covered := Covered) (coverage := coverage)
        (selected := selected) calibrated.val)) :
    ofCalibratedBounds chart box boxInside base direction centerInterior ray rayOriginal
      extension extensionPositive inside
      regions Covered coverage selected coveredInside numerator denominator
          numeratorDerivative denominatorDerivative
      interval centerInside intervalInside numeratorOriginal denominatorOriginal bounds floors floorPositive lower
      slopes errors slopesOriginal errorsOriginal zero gateInside centers variations nonnegative
      (some retained) savedMargins
      savedCalibration savedQuery = retained := by rfl

end Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open TangentCoverage (MarginRadii Calibration calibration_bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

universe u v

variable {Ambient : Type u} {count : Nat} {position : Point Rational → Ambient}
  {coordinates : Ambient → Point Rational} {domain : Point Rational → Prop} {region : Ambient → Prop}
  {regions : Fin count → Ambient → Prop} {ray : Rational → Point Rational} {base : Point Rational}
  {Covered : Ambient → Type v} {selected : ∀ point, Covered point → Fin count}
  (chart : Chart position coordinates domain region)
  (extension : Rational) (extensionPositive : 0 < extension)
  (rayDomain : ∀ time : Rational, 0 ≤ time → time ≤ extension → domain (ray time))
  (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
  (margins : MarginRadii centers variations) (calibrated : Calibration extension margins)

include chart extensionPositive rayDomain nonnegative in
/-- The retained calibration places the original admitted ray in the same actual chart region. -/
private theorem coverage_region : region (position (ray calibrated.val)) := by
  have bounds := calibration_bounds extension extensionPositive centers variations nonnegative margins calibrated
  exact chart.image_mem _ (rayDomain calibrated.val bounds.1.le bounds.2.1.le)

variable (coverage : ∀ point, region point → Covered point)
  (coveredInside : ∀ point covered, regions (selected point covered) point)
  (incident : Fin count → Bool) (gates : Fin count → Ambient → Rational)
  (numerators denominators numeratorDerivatives denominatorDerivatives : Fin count → CoordinatePolynomial)
  (interval : Interval.Bounds) (centerInside : interval.Contains 0)
  (queryInside : interval.Contains calibrated.val)
  (values : ∀ index, Quotient.Values (numerators index) (denominators index)
    (numeratorDerivatives index) (denominatorDerivatives index) interval)
  (floors : Fin count → Rational) (floorPositive : ∀ index, 0 < floors index)
  (lower : ∀ index time, interval.Contains time → floors index ≤ (denominators index).eval time ^ 2)
  (rayBase : ray 0 = base)
  (restrictions : ∀ index time, interval.Contains time →
    gates index (position (ray time)) = (numerators index).eval time / (denominators index).eval time)
  (centersOriginal : ∀ index, centers index = gates index (position base))
  (variationsOriginal : ∀ index, variations index =
    Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds (floors index))
  (negative : ∀ index, incident index = false → centers index < 0)
  (cellGates : ∀ index point, regions index point → 0 ≤ gates index point)

include chart extensionPositive rayDomain nonnegative coveredInside
  centerInside queryInside values floorPositive lower rayBase restrictions centersOriginal variationsOriginal negative
  cellGates in
/-- Localize the original global coverage cache before constructing any tangent-cone view.

The retained margin bank determines the same calibrated ray point. A
supplied complete coverage payload is adopted; otherwise its original
coverage function runs once at that admitted point. Genuine nonincident
gate margins certify the selected original cell without paired tangent
gates or zero-center hypotheses.
-/
def localize (saved : Option (Covered (position (ray calibrated.val)))) :
    { cached : Covered (position (ray calibrated.val)) // incident (selected _ cached) = true } := by
  have bounds := calibration_bounds extension extensionPositive centers variations nonnegative margins calibrated
  have admitted := coverage_region chart extension extensionPositive rayDomain centers variations nonnegative
    margins calibrated
  let cached := match saved with
    | some retained => retained
    | none => coverage _ admitted
  refine ⟨cached, selected_incident_of_time_bounds calibrated.val bounds.1.le cached
    (coveredInside _ cached) incident gates numerators denominators numeratorDerivatives denominatorDerivatives
    interval centerInside queryInside values floors floorPositive lower rayBase restrictions centers variations
    centersOriginal variationsOriginal negative ?_ cellGates⟩
  intro index _
  have original : margins.val.get index = gateRadius (centers index) 0 (variations index) 0 :=
    (congrArg (fun saved => saved.get index) margins.property).trans
      (radii_original
        (fun entry side => if side.val = 0 then centers entry else 0)
        (fun entry side => if side.val = 0 then variations entry else 0) index)
  exact (bounds.2.2 index).le.trans_eq original

include chart extensionPositive rayDomain nonnegative coveredInside
  centerInside queryInside values floorPositive lower rayBase restrictions centersOriginal variationsOriginal negative
  cellGates in
/-- The localizing adopter retains the entire supplied original coverage payload. -/
theorem localize_some (retained : Covered (position (ray calibrated.val))) :
    (localize (chart := chart) (extension := extension)
      (extensionPositive := extensionPositive) (rayDomain := rayDomain) (centers := centers) (variations := variations)
      (nonnegative := nonnegative) (margins := margins) (calibrated := calibrated) (coverage := coverage)
      (coveredInside := coveredInside) (incident := incident) (gates := gates) (numerators := numerators)
      (denominators := denominators) (numeratorDerivatives := numeratorDerivatives)
      (denominatorDerivatives := denominatorDerivatives) (interval := interval) (centerInside := centerInside)
      (queryInside := queryInside) (values := values) (floors := floors) (floorPositive := floorPositive)
      (lower := lower) (rayBase := rayBase) (restrictions := restrictions) (centersOriginal := centersOriginal)
      (variationsOriginal := variationsOriginal) (negative := negative) (cellGates := cellGates)
      (some retained)).val = retained := by rfl

include chart extensionPositive rayDomain nonnegative coveredInside
  centerInside queryInside values floorPositive lower rayBase restrictions centersOriginal variationsOriginal negative
  cellGates in
/-- A missing payload runs the original coverage function at the same admitted calibrated point. -/
theorem localize_none (admitted : region (position (ray calibrated.val))) :
    (localize (chart := chart) (extension := extension)
      (extensionPositive := extensionPositive) (rayDomain := rayDomain) (centers := centers) (variations := variations)
      (nonnegative := nonnegative) (margins := margins) (calibrated := calibrated) (coverage := coverage)
      (coveredInside := coveredInside) (incident := incident) (gates := gates) (numerators := numerators)
      (denominators := denominators) (numeratorDerivatives := numeratorDerivatives)
      (denominatorDerivatives := denominatorDerivatives) (interval := interval) (centerInside := centerInside)
      (queryInside := queryInside) (values := values) (floors := floors) (floorPositive := floorPositive)
      (lower := lower) (rayBase := rayBase) (restrictions := restrictions) (centersOriginal := centersOriginal)
      (variationsOriginal := variationsOriginal) (negative := negative) (cellGates := cellGates)
      none).val = coverage _ admitted := by rfl

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage

open Purelib.Geometry.Plane
open Point.Determinant (positionDeterminant)
open Purelib.Data.Rat.Fraction (Rational)

universe u v w

variable {Ambient : Type u} {count : Nat} {position : Point Rational → Ambient} {region : Ambient → Prop}
  {regions : Fin count → Ambient → Prop} {ray : Rational → Point Rational} {base : Point Rational}
  {slopes errors : Fin count → Fin 2 → Rational} {radius : Rational} {Covered : Ambient → Type v}
  {coverage : ∀ point, region point → Covered point} {selected : ∀ point, Covered point → Fin count}
  (value : TangentCoverage position region regions ray base slopes errors radius Covered coverage selected)

section SelectedSector

variable (chosen : value.SelectedIndex) {Index : Type w} (occurrence : Index)
  (first last : Index → Point Rational) (firstSide lastSide : Fin 2)
  (coefficients : Fin 2 → Point Rational) (velocity : Point Rational)
  (slopesOriginal : ∀ side, slopes chosen.val side =
    (coefficients side).x * velocity.x + (coefficients side).y * velocity.y)
  (orientation : 0 < positionDeterminant (first occurrence) (last occurrence))
  (firstZero : (coefficients firstSide).x * (first occurrence).x +
    (coefficients firstSide).y * (first occurrence).y = 0)
  (firstInward : 0 < (coefficients firstSide).x * (last occurrence).x +
    (coefficients firstSide).y * (last occurrence).y)
  (lastZero : (coefficients lastSide).x * (last occurrence).x +
    (coefficients lastSide).y * (last occurrence).y = 0)
  (lastInward : 0 < (coefficients lastSide).x * (first occurrence).x +
    (coefficients lastSide).y * (first occurrence).y)

/-- Adopt one actual original incident occurrence using only its same selected query row and genuine gate jets.

The supplied occurrence family and its two proper rays remain original.
The constructor retains that occurrence without executing a selector or
requiring sectors for nonincident rows. Localization to this original
corner and physical interior separation remain independent geometry.
-/
def sectorSelectionOfGates : Sector.ClosedSelection first last velocity :=
  ⟨occurrence, value.selected_sector_gates chosen (first occurrence) (last occurrence)
    firstSide lastSide coefficients velocity slopesOriginal orientation firstZero firstInward lastZero lastInward⟩

/-- The complete selected-row factory retains the same occurrence and its actual covector-derived closed gates. -/
theorem sectorSelectionOfGates_factory :
    value.sectorSelectionOfGates chosen occurrence first last firstSide lastSide coefficients velocity
      slopesOriginal orientation firstZero firstInward lastZero lastInward =
      ⟨occurrence, value.selected_sector_gates chosen (first occurrence) (last occurrence)
        firstSide lastSide coefficients velocity slopesOriginal orientation firstZero firstInward
        lastZero lastInward⟩ :=
  by rfl

/-- The adopted sector is exactly the supplied original occurrence, with no lookup or query execution. -/
theorem sectorSelectionOfGates_index :
    (value.sectorSelectionOfGates chosen occurrence first last firstSide lastSide coefficients velocity
      slopesOriginal orientation firstZero firstInward lastZero lastInward).val = occurrence := by rfl

end SelectedSector

variable (chosen : value.SelectedIndex)
  {Index : Type w} (occurrences : Fin count → Index) (first last : Index → Point Rational)
  (firstSide lastSide : Fin count → Fin 2) (coefficients : Fin count → Fin 2 → Point Rational)
  (velocity : Point Rational)
  (slopesOriginal : ∀ index side, slopes index side =
    (coefficients index side).x * velocity.x + (coefficients index side).y * velocity.y)
  (orientations : ∀ index, 0 < positionDeterminant (first (occurrences index)) (last (occurrences index)))
  (firstZero : ∀ index, (coefficients index (firstSide index)).x * (first (occurrences index)).x +
    (coefficients index (firstSide index)).y * (first (occurrences index)).y = 0)
  (firstInward : ∀ index, 0 < (coefficients index (firstSide index)).x * (last (occurrences index)).x +
    (coefficients index (firstSide index)).y * (last (occurrences index)).y)
  (lastZero : ∀ index, (coefficients index (lastSide index)).x * (last (occurrences index)).x +
    (coefficients index (lastSide index)).y * (last (occurrences index)).y = 0)
  (lastInward : ∀ index, 0 < (coefficients index (lastSide index)).x * (first (occurrences index)).x +
    (coefficients index (lastSide index)).y * (first (occurrences index)).y)

/-- The original total-family adopter equals the selected-row factory at its same saved incident occurrence.

Both complete values retain the original selected index followed by the
same occurrence map. Their covector proofs refer to the same query and
original rows; no selection, gate, radius or physical cache is rebuilt.
-/
theorem sectorSelection_of_gates :
    value.sectorSelection chosen occurrences first last firstSide lastSide coefficients velocity slopesOriginal
      orientations firstZero firstInward lastZero lastInward =
    value.sectorSelectionOfGates chosen (occurrences chosen.val) first last (firstSide chosen.val)
      (lastSide chosen.val) (coefficients chosen.val) velocity (slopesOriginal chosen.val) (orientations chosen.val)
      (firstZero chosen.val) (firstInward chosen.val) (lastZero chosen.val) (lastInward chosen.val) := by rfl

end Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Transition

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.RationalFunctions.Multivariate.RationalFunction.Composition (Source)

/-- A retained horizontal composite lies in the actual target chart at the same physical point.

The original map realization supplies the whole coordinate composition and
its denominator domain. The source parameter and physical overlap witnesses
then give the original target domain and physical position, without a new
curve, clearing, derivative or chart certificate.
-/
theorem horizontal_image {Ambient : Type u}
    {source target : Point Rational → Ambient}
    {targetCoordinates : Ambient → Point Rational}
    {sourceDomain targetDomain : Point Rational → Prop}
    {targetRegion : Ambient → Prop}
    {forward inner result : RationalMap} {ordinate : Rational}
    {clearing : Source (Point.environment inner)}
    (transition : Transition source targetCoordinates sourceDomain targetRegion forward)
    (chart : Chart target targetCoordinates targetDomain targetRegion)
    (actual : RationalMap.Composition.Realization forward inner clearing result)
    (mapped : RationalMap.Horizontal result ordinate) (time : Rational)
    (defined : inner.Defined (⟨time, ordinate⟩ : Point Rational))
    (inside : sourceDomain (inner.eval (⟨time, ordinate⟩ : Point Rational)))
    (overlap : targetRegion (source (inner.eval (⟨time, ordinate⟩ : Point Rational)))) :
    mapped.curve.denominatorAt time ≠ 0 ∧
      targetDomain (⟨(mapped.curve.point time).re, (mapped.curve.point time).im⟩ : Point Rational) ∧
      target (⟨(mapped.curve.point time).re, (mapped.curve.point time).im⟩ : Point Rational) =
        source (inner.eval (⟨time, ordinate⟩ : Point Rational)) := by
  have outerDefined := transition.defined _ inside overlap
  have resultDefined := actual.defined _ defined outerDefined
  have point := (congrArg
    (fun value => (⟨value.re, value.im⟩ : Point Rational)) (mapped.point time resultDefined)).trans
      (actual.eval _ defined outerDefined)
  refine ⟨mapped.defined time resultDefined, ?_, ?_⟩
  · exact Eq.mpr (congrArg targetDomain point) (transition.target_mem chart _ inside overlap)
  · exact (congrArg target point).trans (transition.position chart _ inside overlap)

end Purelib.Geometry.Surfaces.Atlas.Transition

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Data.Rat.Fraction (Rational)

/-- The same saved physical query and its selected row's remainder certificates give both closed tangent gates.

Only the retained selected occurrence needs zero-centered gate remainders.
Its actual cell membership supplies the two nonnegative gate readings at
the same positive time. The original row radius, slopes and error bounds
remain operands; other cells need no zero-center or tangent-sector data.
-/
theorem selected_closed_gates {Ambient : Type u} {count : Nat}
    {regions : Fin count → Ambient → Prop} {Covered : Ambient → Type v}
    {selected : ∀ point, Covered point → Fin count}
    (point : Ambient) (cached : Covered point) (member : regions (selected point cached) point)
    (values slopes errors : Fin count → Fin 2 → Rational) (time : Rational) (positive : 0 < time)
    (small : time < gateRadius (slopes (selected point cached) 0) (slopes (selected point cached) 1)
      (errors (selected point cached) 0) (errors (selected point cached) 1))
    (nonnegative : ∀ side, 0 ≤ errors (selected point cached) side)
    (remainders : ∀ side, (values (selected point cached) side -
      slopes (selected point cached) side * time) ^ 2 ≤ errors (selected point cached) side * time ^ 4)
    (gateInside : regions (selected point cached) point →
      0 ≤ values (selected point cached) 0 ∧ 0 ≤ values (selected point cached) 1) :
    0 ≤ slopes (selected point cached) 0 ∧ 0 ≤ slopes (selected point cached) 1 := by
  have admitted := gateInside member
  exact gateRadius_sound _ _ _ _ time _ _ (nonnegative 0) (nonnegative 1) positive small
    (remainders 0) (remainders 1) admitted.1 admitted.2

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Surfaces.Atlas (Chart)
open Purelib.Geometry.Surfaces.Atlas.Chart
open Purelib.Geometry.Surfaces.Atlas.Chart.TangentCoverage (MarginRadii Calibration calibration_bounds)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data renaming Vector → VectorData
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational.Bounds

universe u v

variable {Ambient : Type u} {count : Nat} {position : Point Rational → Ambient}
  {coordinates : Ambient → Point Rational} {domain : Point Rational → Prop} {region : Ambient → Prop}
  {regions : Fin count → Ambient → Prop} {ray : Rational → Point Rational} {base : Point Rational}
  {Covered : Ambient → Type v} {selected : ∀ point, Covered point → Fin count}
  (chart : Chart position coordinates domain region)
  (extension : Rational) (extensionPositive : 0 < extension)
  (rayDomain : ∀ time : Rational, 0 ≤ time → time ≤ extension → domain (ray time))
  (centers variations : Fin count → Rational) (nonnegative : ∀ index, 0 ≤ variations index)
  (margins : MarginRadii centers variations) (calibrated : Calibration extension margins)

variable (coverage : ∀ point, region point → Covered point)
  (coveredInside : ∀ point covered, regions (selected point covered) point)
  (incident : Fin count → Bool) (gates : Fin count → Ambient → Rational)
  (numerators denominators numeratorDerivatives denominatorDerivatives : Fin count → CoordinatePolynomial)
  (interval : Interval.Bounds) (centerInside : interval.Contains 0)
  (queryInside : interval.Contains calibrated.val)
  (values : ∀ index, Quotient.Values (numerators index) (denominators index)
    (numeratorDerivatives index) (denominatorDerivatives index) interval)
  (floors : Fin count → Rational) (floorPositive : ∀ index, 0 < floors index)
  (lower : ∀ index time, interval.Contains time → floors index ≤ (denominators index).eval time ^ 2)
  (rayBase : ray 0 = base)
  (restrictions : ∀ index time, interval.Contains time →
    gates index (position (ray time)) = (numerators index).eval time / (denominators index).eval time)
  (centersOriginal : ∀ index, centers index = gates index (position base))
  (variationsOriginal : ∀ index, variations index =
    Quotient.differenceBound (values index).numeratorBounds (values index).denominatorBounds (floors index))
  (negative : ∀ index, incident index = false → centers index < 0)
  (cellGates : ∀ index point, regions index point → 0 ≤ gates index point)

variable (rowNumerators rowDenominators rowNumeratorDerivatives rowDenominatorDerivatives :
    Fin count → Fin 2 → CoordinatePolynomial)
  (rowBounds : ∀ index side, Quotient.Values (rowNumerators index side) (rowDenominators index side)
    (rowNumeratorDerivatives index side) (rowDenominatorDerivatives index side) interval)
  (rowNumeratorOriginal : ∀ index side, rowNumeratorDerivatives index side =
    Derivative.derivative (rowNumerators index side))
  (rowDenominatorOriginal : ∀ index side, rowDenominatorDerivatives index side =
    Derivative.derivative (rowDenominators index side))
  (rowFloors : Fin count → Fin 2 → Rational) (rowFloorPositive : ∀ index side, 0 < rowFloors index side)
  (rowLower : ∀ index side time, interval.Contains time →
    rowFloors index side ≤ (rowDenominators index side).eval time ^ 2)
  (slopes errors : Fin count → Fin 2 → Rational)
  (slopesOriginal : ∀ index side, slopes index side =
    ((rowNumeratorDerivatives index side).eval 0 * (rowDenominators index side).eval 0 -
      (rowNumerators index side).eval 0 * (rowDenominatorDerivatives index side).eval 0) /
        (rowDenominators index side).eval 0 ^ 2)
  (errorsOriginal : ∀ index side, errors index side =
    Quotient.remainderBound (rowBounds index side).numeratorBounds (rowBounds index side).denominatorBounds
      (rowBounds index side).numeratorDerivativeBounds (rowBounds index side).denominatorDerivativeBounds
      (rowBounds index side).numeratorTaylor (rowBounds index side).denominatorTaylor (rowFloors index side))
  (rowZero : ∀ index, incident index = true → ∀ side, (rowNumerators index side).eval 0 = 0)
  (rowGateInside : ∀ index, incident index = true → regions index (position (ray calibrated.val)) →
    0 ≤ (rowNumerators index 0).eval calibrated.val / (rowDenominators index 0).eval calibrated.val ∧
      0 ≤ (rowNumerators index 1).eval calibrated.val / (rowDenominators index 1).eval calibrated.val)
  (savedRadii : VectorData Rational count) (savedRadiiOriginal : savedRadii = radii slopes errors)
  (domainRadius : Rational) (domainRadiusPositive : 0 < domainRadius)
  (extensionOriginal : extension = step domainRadius savedRadii)

include chart extensionPositive rayDomain nonnegative coveredInside centerInside queryInside values
  floorPositive lower rayBase restrictions centersOriginal variationsOriginal negative cellGates
  rowNumeratorOriginal rowDenominatorOriginal rowFloorPositive rowLower slopesOriginal errorsOriginal
  rowZero rowGateInside savedRadiiOriginal domainRadiusPositive extensionOriginal in
/-- The original localized global query yields closed tangent gates only for its actual incident row.

The same retained row-radius bank bounds the pre-query extension, and the
original margin calibration chooses the query time inside it. All six
quotient caches are read at the selected row. Zero-center data is required
only after genuine negative-margin localization, including supplied-query
adoption; no other face is assigned an artificial zero gate or sector.
-/
theorem localized_closed_gates
    (saved : Option (Covered (position (ray calibrated.val)))) :
    let actual := Chart.localize (chart := chart) (extension := extension)
      (extensionPositive := extensionPositive) (rayDomain := rayDomain) (centers := centers) (variations := variations)
      (nonnegative := nonnegative) (margins := margins) (calibrated := calibrated) (coverage := coverage)
      (coveredInside := coveredInside) (incident := incident) (gates := gates) (numerators := numerators)
      (denominators := denominators) (numeratorDerivatives := numeratorDerivatives)
      (denominatorDerivatives := denominatorDerivatives) (interval := interval) (centerInside := centerInside)
      (queryInside := queryInside) (values := values) (floors := floors) (floorPositive := floorPositive)
      (lower := lower) (rayBase := rayBase) (restrictions := restrictions) (centersOriginal := centersOriginal)
      (variationsOriginal := variationsOriginal) (negative := negative) (cellGates := cellGates)
      saved
    0 ≤ slopes (selected _ actual.val) 0 ∧ 0 ≤ slopes (selected _ actual.val) 1 := by
  let actual := Chart.localize (chart := chart) (extension := extension)
    (extensionPositive := extensionPositive) (rayDomain := rayDomain) (centers := centers) (variations := variations)
    (nonnegative := nonnegative) (margins := margins) (calibrated := calibrated) (coverage := coverage)
    (coveredInside := coveredInside) (incident := incident) (gates := gates) (numerators := numerators)
    (denominators := denominators) (numeratorDerivatives := numeratorDerivatives)
    (denominatorDerivatives := denominatorDerivatives) (interval := interval) (centerInside := centerInside)
    (queryInside := queryInside) (values := values) (floors := floors) (floorPositive := floorPositive)
    (lower := lower) (rayBase := rayBase) (restrictions := restrictions) (centersOriginal := centersOriginal)
    (variationsOriginal := variationsOriginal) (negative := negative) (cellGates := cellGates) saved
  let index := selected _ actual.val
  have rowNonnegative (entry : Fin count) (side : Fin 2) : 0 ≤ errors entry side :=
    ((rowBounds entry side).remainder_nonnegative (rowFloors entry side) (rowFloorPositive entry side)).trans_eq
      (errorsOriginal entry side).symm
  have radiiPositive (entry : Fin count) : 0 < savedRadii.get entry := by
    rewrite [savedRadiiOriginal]
    exact radii_positive slopes errors rowNonnegative entry
  have rowStep := step_bounds domainRadius savedRadii domainRadiusPositive radiiPositive
  have actualStep := calibration_bounds extension extensionPositive centers variations nonnegative margins calibrated
  have radiusOriginal : savedRadii.get index =
      gateRadius (slopes index 0) (slopes index 1) (errors index 0) (errors index 1) :=
    (congrArg (fun values => values.get index) savedRadiiOriginal).trans (radii_original slopes errors index)
  have small : calibrated.val < gateRadius (slopes index 0) (slopes index 1)
      (errors index 0) (errors index 1) :=
    actualStep.2.1.trans ((extensionOriginal.trans_lt (rowStep.2.2 index)).trans_eq radiusOriginal)
  have remainders (side : Fin 2) :
      ((rowNumerators index side).eval calibrated.val / (rowDenominators index side).eval calibrated.val -
        slopes index side * calibrated.val) ^ 2 ≤ errors index side * calibrated.val ^ 4 := by
    rewrite [slopesOriginal index side, errorsOriginal index side]
    exact (rowBounds index side).remainder_sq_le_zero
      (rowNumeratorOriginal index side) (rowDenominatorOriginal index side)
      (rowFloors index side) (rowFloorPositive index side) (rowLower index side)
      centerInside (rowZero index actual.property side) calibrated.val queryInside
  exact Chart.selected_closed_gates (position (ray calibrated.val)) actual.val (coveredInside _ actual.val)
    (fun entry side => (rowNumerators entry side).eval calibrated.val /
      (rowDenominators entry side).eval calibrated.val)
    slopes errors calibrated.val actualStep.1 small (rowNonnegative index) remainders
    (fun member => rowGateInside index actual.property member)

end Purelib.Geometry.Surfaces.Atlas.Chart

end

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)

universe u

/-- Compose the original physical chart with a chart onto its same parameter domain.

The inner chart's physical region is exactly the original outer parameter
region. The actual composed forward and inverse functions retain the
original physical region; no new coverage or open-domain claim is added.
-/
theorem compose {Ambient : Type u}
    {position : Point Rational → Ambient} {coordinates : Ambient → Point Rational}
    {domain reference : Point Rational → Prop} {region : Ambient → Prop}
    {forward inverse : Point Rational → Point Rational}
    (outer : Chart position coordinates domain region)
    (inner : Chart forward inverse reference domain) :
    Chart (fun point => position (forward point))
      (fun point => inverse (coordinates point)) reference region := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro point inside
    exact outer.image_mem (forward point) (inner.image_mem point inside)
  · intro point inside
    exact inner.coordinates_mem (coordinates point) (outer.coordinates_mem point inside)
  · intro point inside
    exact (congrArg inverse
      (outer.coordinates_position (forward point) (inner.image_mem point inside))).trans
        (inner.coordinates_position point inside)
  · intro point inside
    exact (congrArg position
      (inner.position_coordinates (coordinates point) (outer.coordinates_mem point inside))).trans
        (outer.position_coordinates point inside)

end Purelib.Geometry.Surfaces.Atlas.Chart

end
