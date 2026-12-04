module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Truncation
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Data.Rat.Interval.Bisection.Bracket.OrderedMap
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Bounds
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask.Signed
-- These readbacks reduce the original graph trim, the actual inner box, and the original signed density mask.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The original finite disk truncation uses the same signed area observation -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Interval.Bisection (Bracket)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- A tag removed by an exact finite disk truncation is covered by the original height-trim boundary boxes. -/
public theorem truncation_omitted_covered (verticalDepth : Nat) (point : Canonical) (inside : Box.unit.Contains point)
    (level : fiber point.im point.re ≤ 1 / 2) (omitted : ¬ point.re ≤ saved.lower.interval.lower) :
    ∃ box ∈ saved.enclosures verticalDepth, box.Contains point := by
  have trimmed := (trimmed_position ⟨point.re, point.im⟩).mpr ⟨inside, level⟩
  apply saved.missed_covered verticalDepth point ⟨inside.2.2.1, inside.2.2.2⟩ trimmed
  rintro ⟨entry, _, retained⟩
  let base := initial unit.lower ⟨le_rfl, unit.valid⟩
  let top := initial entry.1.upper ⟨entry.2.within.1.trans entry.1.valid, entry.2.within.2⟩
  have monotone := base.refine_lower_of_le top rfl
    (fun x => fiber_le_of_y_le x (entry.2.within.1.trans entry.1.valid)) depth
  have before : point.re ≤ entry.2.upper.interval.lower := retained.2.1
  have paid : entry.2.upper.interval.lower ≤ saved.lower.interval.lower := by
    rw [entry.2.upper_eq, saved.lower_eq]
    exact monotone
  exact omitted (before.trans paid)

/-- Read the original normalized curvature only at tags accepted by the actual finite disk mask. -/
@[expose] public def truncationCurvature (grid : Quadrature) (point : Canonical) : Rational :=
  if point.re ≤ saved.lower.interval.lower then maskedCurvature grid point else 0

/-- Retain the original cut-tree observation, with the exact finite disk mask at its cached tags. -/
@[expose] public def truncationAreaObservation (grid : Quadrature) (verticalDepth : Nat) (extra : Rational) :
    Observation (coverMesh Box.unit (saved.enclosures verticalDepth) extra) (saved.truncationCurvature grid) :=
  (saved.maskedAreaObservation grid verticalDepth extra).mask (fun point => point.re ≤ saved.lower.interval.lower)

/-- The exact physical disk truncation masks the already cached original full-trim observations.

The original sample word and original signed coefficients are unchanged.
Only tags after this stage's original inside marker are set to zero.
-/
@[expose] public def truncationAreaReading (grid : Quadrature) (verticalDepth : Nat) (extra : Rational) : Rational :=
  (saved.truncationAreaObservation grid verticalDepth extra).total

/-- The signed area reading uses the exact retained capped observation. -/
public theorem truncationAreaReading_eq (grid : Quadrature) (verticalDepth : Nat) (extra : Rational) :
    saved.truncationAreaReading grid verticalDepth extra =
      (saved.truncationAreaObservation grid verticalDepth extra).total :=
  (rfl)

/-- The original cover pays the difference between the truncated and full signed area observations.

Both regions use the same mesh and the original curvature at its actual
tags. Truncation removes only original active tags lying in the original
boundary enclosure, so its payment uses the same original area allowance.
-/
private theorem truncationArea_sub_bounds_of_bound (grid : Quadrature) (verticalDepth : Nat) {extra : Rational}
    (positive : 0 < extra) (ceiling : Rational) (nonnegative : 0 ≤ ceiling)
    (bounds : ∀ point, Box.unit.Contains point →
      -ceiling ≤ curvatureSource grid point ∧ curvatureSource grid point ≤ ceiling) :
    let difference := saved.truncationAreaReading grid verticalDepth extra -
      (saved.maskedAreaObservation grid verticalDepth extra).total;
    let error := ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ verticalDepth + extra) * ceiling;
    -error ≤ difference ∧ difference ≤ error := by
  let cover := saved.enclosures verticalDepth
  let mesh := coverMesh Box.unit cover extra
  let density := curvatureSource grid
  let original := mesh.observe density
  let full (point : Canonical) := fiber point.im point.re ≤ 1 / 2
  let clipped (point : Canonical) := full point ∧ point.re ≤ saved.lower.interval.lower
  let active : Fin 1 → Canonical → Prop := fun _ => clipped
  have fullRead : (original.mask full).total = (saved.maskedAreaObservation grid verticalDepth extra).total := by
    rw [Observation.total_reading, Observation.total_reading]
    rfl
  have clippedRead : (original.mask clipped).total = saved.truncationAreaReading grid verticalDepth extra := by
    unfold truncationAreaReading
    rw [Observation.total_reading, Observation.total_reading]
    apply mesh.reading_congr
    intro tag _
    change (if clipped tag then density tag else 0) =
      (if tag.re ≤ saved.lower.interval.lower then (if full tag then density tag else 0) else 0)
    by_cases keep : tag.re ≤ saved.lower.interval.lower
    · rw [ite_eq_left keep]
      by_cases inside : full tag
      · rw [ite_eq_left (show clipped tag from ⟨inside, keep⟩), ite_eq_left inside]
      · rw [ite_eq_right (fun found : clipped tag => inside found.1), ite_eq_right inside]
    · rw [ite_eq_right keep, ite_eq_right (fun found : clipped tag => keep found.2)]
  have activeRead (tag : Canonical) :
      signedMembership active (fun _ => 1) tag = if clipped tag then 1 else 0 := by
    by_cases found : clipped tag
    · rw [ite_eq_left found]
      exact signedMembership_single _ _ _ 0
        (fun cell => ⟨fun _ => Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ cell.isLt)), fun _ => found⟩)
    · rw [ite_eq_right found]
      exact signedMembership_empty _ _ _ (fun _ => found)
  have root (sample : Sample density) (member : sample ∈ original.samples) : Box.unit.Contains sample.tag.point :=
    mesh.samples_tag_inside density sample (original.samples_eq ▸ member)
  have agreement (sample : Sample density) (member : sample ∈ original.samples)
      (apart : meetsCover sample.box cover = false) :
      signedMembership active (fun _ => 1) sample.tag.point = if full sample.tag.point then 1 else 0 := by
    rw [activeRead]
    by_cases here : full sample.tag.point
    · have retain : sample.tag.point.re ≤ saved.lower.interval.lower := by
        apply Arithmetic.le_of_not_gt_direct
        intro beyond
        have omitted := saved.truncation_omitted_covered verticalDepth sample.tag.point (root sample member)
          here (fun inside => beyond.not_ge inside)
        obtain ⟨box, chosen, covers⟩ := omitted
        have separated := separated_of_meetsCover_false sample.box apart chosen
        have inside := sample.tag.inside
        rcases separated with left | right | below | above
        · exact left.not_ge (covers.1.trans inside.2.1)
        · exact right.not_ge (inside.1.trans covers.2.1)
        · exact below.not_ge (covers.2.2.1.trans inside.2.2.2)
        · exact above.not_ge (inside.2.2.1.trans covers.2.2.2)
      rw [ite_eq_left (show clipped sample.tag.point from ⟨here, retain⟩), ite_eq_left here]
    · rw [ite_eq_right (fun found : clipped sample.tag.point => here found.1), ite_eq_right here]
  have bounded (sample : Sample density) (member : sample ∈ original.samples) :
      let value := (signedMembership active (fun _ => 1) sample.tag.point -
        (if full sample.tag.point then 1 else 0)) * sample.value;
      -ceiling ≤ value ∧ value ≤ ceiling := by
    dsimp only
    rw [activeRead]
    have zeroBound : -ceiling ≤ 0 ∧ (0 : Rational) ≤ ceiling :=
      ⟨(Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by decide +kernel), nonnegative⟩
    by_cases here : full sample.tag.point
    · rw [ite_eq_left here]
      by_cases keep : clipped sample.tag.point
      · rw [ite_eq_left keep, show (1 : Rational) - 1 = 0 by decide +kernel, Fraction.Field.zero_mul_direct]
        exact zeroBound
      · rw [ite_eq_right keep, show (0 : Rational) - 1 = -1 by decide +kernel, sample.value_eq,
          show ∀ value : Rational, (-1 : Rational) * value = -value from fun value => by ring1]
        have actual := bounds sample.tag.point (root sample member)
        exact ⟨Arithmetic.neg_le_neg_direct actual.2,
          (Arithmetic.neg_le_neg_direct actual.1).trans_eq (neg_neg _)⟩
    · rw [ite_eq_right here, ite_eq_right (fun keep : clipped sample.tag.point => here keep.1),
        show (0 : Rational) - 0 = 0 by decide +kernel, Fraction.Field.zero_mul_direct]
      exact zeroBound
  have checked := original.signedMasks_reference_bounds active (fun _ => 1) full cover
    (coverMargin_positive cover positive).le nonnegative (coverMesh_fine Box.unit cover positive)
    agreement (fun sample member _ => bounded sample member)
  dsimp only at checked
  have onlyOne : sumFin (fun cell => (fun _ : Fin 1 => (1 : Rational)) cell *
      (original.mask (active cell)).total) = (original.mask clipped).total := by
    rw [sumFin_succ]
    change 1 * (original.mask clipped).total + 0 = (original.mask clipped).total
    ring1
  rw [onlyOne, clippedRead, fullRead] at checked
  have coverWidth := saved.enclosures_area verticalDepth
  rw [show unit.width = 1 by decide +kernel, mul_one, mul_one] at coverWidth
  have weight := (coverMargin_enlarged_content_le cover positive).trans
    (Arithmetic.add_le_add_right_direct coverWidth extra)
  have allowance := Arithmetic.mul_le_mul_of_nonneg_right_direct weight nonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct allowance).trans checked.1, checked.2.trans allowance⟩

/-- The original cover pays the same signed omitted area with its retained grid-specific ceiling. -/
public theorem truncationArea_sub_bounds (grid : Quadrature) (verticalDepth : Nat) {extra : Rational}
    (positive : 0 < extra) :
    let difference := saved.truncationAreaReading grid verticalDepth extra -
      (saved.maskedAreaObservation grid verticalDepth extra).total;
    let error := maskedAreaAllowance depth grid verticalDepth extra;
    -error ≤ difference ∧ difference ≤ error := by
  let ceiling := curvatureCeiling grid
  unfold maskedAreaAllowance
  exact saved.truncationArea_sub_bounds_of_bound grid verticalDepth positive ceiling.val
    ceiling.property.1 ceiling.property.2

/-- The same original omitted area has a uniform payment for every original period grid. -/
public theorem truncationArea_sub_uniform (grid : Quadrature) (verticalDepth : Nat) {extra : Rational}
    (positive : 0 < extra) :
    let difference := saved.truncationAreaReading grid verticalDepth extra -
      (saved.maskedAreaObservation grid verticalDepth extra).total;
    let error := ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ verticalDepth + extra) * 2;
    -error ≤ difference ∧ difference ≤ error :=
  saved.truncationArea_sub_bounds_of_bound grid verticalDepth positive 2 (by decide +kernel)
    (fun point inside =>
      let signed := curvatureSource_uniform grid point inside
      ⟨signed.1, signed.2.trans (by decide +kernel)⟩)

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
