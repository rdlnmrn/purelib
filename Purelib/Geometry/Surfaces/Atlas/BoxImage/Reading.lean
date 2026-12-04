module

meta import Purelib.Elab.ConstructiveInjectivity

public import Purelib.Geometry.Surfaces.Atlas.BoxImage
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mask
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Algebra.FiniteSum.Rational.Squares
import Purelib.Data.List.Filter
import Purelib.Tactic.Ring

/-!
# Original physical tag and leaf readings

A finite tag check retains its actual inverse coordinates and exact source
membership or its original denominator failure. A clear boundary tube gives
a whole-leaf source test. A covered leaf keeps its original tag result and
its selection in the boundary payment.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left)
open Purelib.Algebra.FiniteSum.Rational.Squares (coordinateSum coordinateSum_eq_sum coordinateSum_map_eq_sumFin)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

set_option genInjectivity false in
/-- The exact inverse and source-box decision at the original physical tag. -/
structure TagReading (inverse : RationalMap) (source : Box) (tag : Canonical) where
  /-- Read the original inverse once. -/
  parameter : Point Rational
  /-- The parameter is the actual original inverse value. -/
  parameter_eq : parameter = inverse.eval (coordinatePoint tag)
  /-- The supplied inverse is defined at this original physical tag. -/
  defined : inverse.Defined (coordinatePoint tag)
  /-- Retain the exact source-box membership decision of this parameter. -/
  member : Decidable (source.Contains (coordinate parameter))

set_option genInjectivity false in
/-- Distinguish a valid tag reading from a proved denominator failure at that tag. -/
inductive TagOutcome (inverse : RationalMap) (source : Box) (tag : Canonical) where
  /-- The original supplied inverse is undefined at the same actual tag. -/
  | invalid (denominator : ¬ inverse.Defined (coordinatePoint tag))
  /-- The original inverse reading, with its source membership decision. -/
  | read (reading : TagReading inverse source tag)

constructive_injectivity TagOutcome

/-- Check the actual tag denominators before evaluating the original inverse once. -/
def readTag (inverse : RationalMap) (source : Box) (tag : Canonical) : TagOutcome inverse source tag :=
  if valid : inverse.Defined (coordinatePoint tag) then
    let parameter := inverse.eval (coordinatePoint tag)
    .read ⟨parameter, rfl, valid, inferInstance⟩
  else .invalid valid

/-- A defined original inverse returns the exact cached preimage and its membership decision. -/
theorem readTag_of_defined (inverse : RationalMap) (source : Box) (tag : Canonical)
    (valid : inverse.Defined (coordinatePoint tag)) :
    readTag inverse source tag =
      .read ⟨inverse.eval (coordinatePoint tag), rfl, valid, inferInstance⟩ := by
  unfold readTag
  exact dite_eq_left valid

/-- An actual original inverse denominator failure returns its typed invalid result. -/
theorem readTag_of_undefined (inverse : RationalMap) (source : Box) (tag : Canonical)
    (invalid : ¬ inverse.Defined (coordinatePoint tag)) :
    readTag inverse source tag = .invalid invalid := by
  unfold readTag
  exact dite_eq_right invalid

/-- The recorded source membership at the retained inverse is the original tag test. -/
theorem TagReading.member_iff {inverse : RationalMap} {source : Box} {tag : Canonical}
    (reading : TagReading inverse source tag) :
    source.Contains (coordinate reading.parameter) ↔ inverseMem inverse.eval source tag := by
  rewrite [reading.parameter_eq]
  exact Iff.rfl

/-- Read the exact zero or one from the same retained inverse decision. -/
def TagReading.indicator {inverse : RationalMap} {source : Box} {tag : Canonical}
    (reading : TagReading inverse source tag) : Rational :=
  match reading.member with
  | .isTrue _ => 1
  | .isFalse _ => 0

/-- The stored indicator is the exact original finite inverse test, including closed boundary tags. -/
theorem TagReading.indicator_original {inverse : RationalMap} {source : Box} {tag : Canonical}
    (reading : TagReading inverse source tag) :
    reading.indicator = (if inverseMem inverse.eval source tag then 1 else 0) := by
  unfold TagReading.indicator
  cases reading.member with
  | isTrue member =>
      rewrite [ite_eq_left (reading.member_iff.mp member)]
      rfl
  | isFalse outside =>
      rewrite [ite_eq_right (fun member => outside (reading.member_iff.mpr member))]
      rfl

/-- Read a cached indicator, reserving a zero coefficient for an unresolved denominator failure.

The zero coefficient omits the unresolved tag from the signed sum. The
typed outcome still retains its original denominator failure.
-/
@[expose] def TagOutcome.indicator {inverse : RationalMap} {source : Box} {tag : Canonical} :
    TagOutcome inverse source tag → Rational
  | .invalid _ => 0
  | .read reading => reading.indicator

/-- The cached coefficient tests source membership only after the original inverse is defined. -/
theorem TagOutcome.indicator_original {inverse : RationalMap} {source : Box} {tag : Canonical}
    (outcome : TagOutcome inverse source tag) :
    outcome.indicator = (if inverse.Defined (coordinatePoint tag) ∧ inverseMem inverse.eval source tag then 1 else 0) :=
  by
    cases outcome with
    | invalid failure =>
      exact (ite_eq_right (fun accepted => failure accepted.1)).symm
    | read reading =>
      change reading.indicator = _
      rw [reading.indicator_original]
      by_cases accepted : inverseMem inverse.eval source tag
      · rw [ite_eq_left accepted, ite_eq_left ⟨reading.defined, accepted⟩]
      · rw [ite_eq_right accepted, ite_eq_right (fun both => accepted both.2)]

/-- The actual physical tag reading tests exact image membership on the declared chart region. -/
theorem TagReading.image_member_iff {forward inverse : RationalMap} {source : Box} {tag : Canonical}
    {domain region : Point Rational → Prop} (chart : Chart forward.eval inverse.eval domain region)
    (reading : TagReading inverse source tag) (admitted : region (coordinatePoint tag))
    (sourceDomain : ∀ parameter, source.Contains (coordinate parameter) → domain parameter)
    (sourceDefined : ∀ parameter, source.Contains (coordinate parameter) → forward.Defined parameter) :
    source.Contains (coordinate reading.parameter) ↔ ∃ parameter,
      source.Contains (coordinate parameter) ∧ forward.Defined parameter ∧
        coordinate (forward.eval parameter) = tag := by
  have original := chart.inverseMem_iff_image source sourceDomain tag admitted
  constructor
  · intro member
    obtain ⟨parameter, inside, exactImage⟩ := original.mp (reading.member_iff.mp member)
    exact ⟨parameter, inside, sourceDefined parameter inside, exactImage⟩
  · rintro ⟨parameter, inside, _defined, exactImage⟩
    exact reading.member_iff.mpr (original.mpr ⟨parameter, inside, exactImage⟩)

set_option genInjectivity false in
/-- The original tag and tube test give a typed result for the whole physical leaf. -/
inductive LeafOutcome (inverse : RationalMap) (source leaf : Box) (tag : Canonical) (tube : List Box) where
  /-- The supplied inverse fails at the actual tag. -/
  | invalid (denominator : ¬ inverse.Defined (coordinatePoint tag))
  /-- An undefined original tag on a covered leaf is included in the finite boundary payment. -/
  | paidBoundary (denominator : ¬ inverse.Defined (coordinatePoint tag))
    (overlap : Mesh.meetsCover leaf tube = true)
  /-- The actual box meets a stored tube occurrence, and the exact tag reading is retained. -/
  | inconclusive (reading : TagReading inverse source tag) (overlap : Mesh.meetsCover leaf tube = true)
  /-- Every point of the original leaf reads the strict interior of the original source box. -/
  | full (reading : TagReading inverse source tag)
    (strict : ∀ point, leaf.Contains point →
      source.StrictContains (coordinate (inverse.eval (coordinatePoint point))))
  /-- Every point of the original leaf is outside the closed original source box. -/
  | excluded (reading : TagReading inverse source tag)
    (outside : ∀ point, leaf.Contains point → ¬ inverseMem inverse.eval source point)

constructive_injectivity LeafOutcome

/-- Classify the actual retained leaf from its original tag and the genuine clear-tube law.

The original tag is always read once. Contact with the finite tube keeps
the tag's defined reading or charges its denominator failure to that tube.
Only a clear leaf requires whole-leaf admission and variation bounds.
The original chart laws then certify strict or excluded support.
-/
def readLeaf {forward inverse : RationalMap} {domain region : Point Rational → Prop}
    (chart : Chart forward.eval inverse.eval domain region) (source leaf : Box)
    (tag : Canonical) (tagInside : leaf.Contains tag)
    (tube : List Box) (radius : Rational) (positive : 0 < radius)
    (clearance : Mesh.meetsCover leaf tube = false → ¬ nearBoundary forward.eval source leaf radius)
    (leafRegion : Mesh.meetsCover leaf tube = false →
      ∀ point : Canonical, leaf.Contains point → region (coordinatePoint point))
    (forwardScale inverseScale : Rational)
    (forwardNonnegative : 0 ≤ forwardScale) (inverseNonnegative : 0 ≤ inverseScale)
    (forwardVariation : Mesh.meetsCover leaf tube = false → ∀ first last : Point Rational,
      source.Contains (coordinate first) → source.Contains (coordinate last) →
      normSq (coordinate (forward.eval first) - coordinate (forward.eval last)) ≤
        forwardScale * normSq (coordinate first - coordinate last))
    (inverseVariation : Mesh.meetsCover leaf tube = false → ∀ first last : Point Rational,
      leaf.Contains (coordinate first) → leaf.Contains (coordinate last) →
      normSq (coordinate (inverse.eval first) - coordinate (inverse.eval last)) ≤
        inverseScale * normSq (coordinate first - coordinate last)) :
    LeafOutcome inverse source leaf tag tube :=
  match readTag inverse source tag with
  | .invalid failure =>
      if overlap : Mesh.meetsCover leaf tube = true then .paidBoundary failure overlap else .invalid failure
  | .read reading => by
      cases overlap : Mesh.meetsCover leaf tube with
      | true => exact .inconclusive reading overlap
      | false =>
          have clear := clearance overlap
          have stable {point : Canonical} (inside : leaf.Contains point) :
              inverseMem inverse.eval source tag ↔ inverseMem inverse.eval source point :=
            chart.inverseMem_iff_of_clear source leaf (leafRegion overlap) forwardScale inverseScale
              forwardNonnegative inverseNonnegative (forwardVariation overlap) (inverseVariation overlap) positive clear
              tagInside inside
          cases reading.member with
          | isTrue member =>
              exact .full reading (fun point inside => chart.inverseMem_strict_of_clear clear inside
                (leafRegion overlap point inside) ((stable inside).mp (reading.member_iff.mp member)))
          | isFalse outside =>
              exact .excluded reading (fun _ inside member =>
                outside (reading.member_iff.mpr ((stable inside).mpr member)))

/-- The original inverse tag outcome retained by a whole-leaf classification. -/
@[expose] def LeafOutcome.tagOutcome {inverse : RationalMap} {source leaf : Box} {tag : Canonical} {tube : List Box} :
    LeafOutcome inverse source leaf tag tube → TagOutcome inverse source tag
  | .invalid failure => .invalid failure
  | .paidBoundary failure _ => .invalid failure
  | .inconclusive reading _ => .read reading
  | .full reading _ => .read reading
  | .excluded reading _ => .read reading

/-- An undefined original tag is paid exactly when its actual leaf meets the supplied cover. -/
theorem readLeaf_of_undefined {forward inverse : RationalMap} {domain region : Point Rational → Prop}
    (chart : Chart forward.eval inverse.eval domain region) (source leaf : Box)
    (tag : Canonical) (tagInside : leaf.Contains tag)
    (tube : List Box) (radius : Rational) (positive : 0 < radius)
    (clearance : Mesh.meetsCover leaf tube = false → ¬ nearBoundary forward.eval source leaf radius)
    (leafRegion : Mesh.meetsCover leaf tube = false →
      ∀ point : Canonical, leaf.Contains point → region (coordinatePoint point))
    (forwardScale inverseScale : Rational)
    (forwardNonnegative : 0 ≤ forwardScale) (inverseNonnegative : 0 ≤ inverseScale)
    (forwardVariation : Mesh.meetsCover leaf tube = false → ∀ first last : Point Rational,
      source.Contains (coordinate first) → source.Contains (coordinate last) →
      normSq (coordinate (forward.eval first) - coordinate (forward.eval last)) ≤
        forwardScale * normSq (coordinate first - coordinate last))
    (inverseVariation : Mesh.meetsCover leaf tube = false → ∀ first last : Point Rational,
      leaf.Contains (coordinate first) → leaf.Contains (coordinate last) →
      normSq (coordinate (inverse.eval first) - coordinate (inverse.eval last)) ≤
        inverseScale * normSq (coordinate first - coordinate last))
    (failure : ¬ inverse.Defined (coordinatePoint tag)) :
    readLeaf chart source leaf tag tagInside tube radius positive clearance leafRegion
      forwardScale inverseScale forwardNonnegative inverseNonnegative forwardVariation inverseVariation =
      if overlap : Mesh.meetsCover leaf tube = true then .paidBoundary failure overlap else .invalid failure := by
  unfold readLeaf
  rw [readTag_of_undefined inverse source tag failure]

/-- The independent physical observation masks its own original density at its own saved tags. -/
def imageObservation {reference : Box} {mesh : Mesh reference} {density : Canonical → Rational}
    (observation : Mesh.Observation mesh density) (inverse : RationalMap) (source : Box) :
    Mesh.Observation mesh (fun point => if inverseMem inverse.eval source point then density point else 0) :=
  observation.mask (inverseMem inverse.eval source)

/-- The physical signed total uses the original density and weights of the exact inverse-selected observations. -/
theorem imageObservation_total {reference : Box} {mesh : Mesh reference} {density : Canonical → Rational}
    (observation : Mesh.Observation mesh density) (inverse : RationalMap) (source : Box) :
    (imageObservation observation inverse source).total =
      ((observation.samples.filter fun sample => decide (inverseMem inverse.eval source sample.tag.point)).map
        Mesh.Sample.weighted).sum :=
  observation.mask_total (inverseMem inverse.eval source)

/-- Read the signed independent physical observation at its original bounded sample indices.

The inverse mask contributes either the retained target box weight or zero.
The unchanged cached density and the common orientation factor supply the
signed sum in the same original sample order.
-/
theorem imageObservation_signed_total {reference : Box} {mesh : Mesh reference}
    {density : Canonical → Rational} (observation : Mesh.Observation mesh density)
    (inverse : RationalMap) (source : Box) (orientation : Rational) :
    orientation * (imageObservation observation inverse source).total =
      sumFin (fun j : Fin observation.samples.length =>
        let sample := observation.samples[j.val]'j.isLt
        orientation * (if inverseMem inverse.eval source sample.tag.point then sample.weight else 0) *
          sample.value) := by
  let inside := fun sample : Mesh.Sample density => inverseMem inverse.eval source sample.tag.point
  let term := fun sample : Mesh.Sample density => if inside sample then sample.weighted else 0
  have filtered (samples : List (Mesh.Sample density)) :
      ((samples.filter fun sample => decide (inside sample)).map Mesh.Sample.weighted).sum =
        (samples.map term).sum := by
    induction samples with
    | nil => rfl
    | cons sample rest previous =>
      by_cases accepted : inside sample
      · have kept := Purelib.Data.List.Filter.filter_cons_of_pos
          (predicate := fun sample => decide (inside sample)) (head := sample) (tail := rest)
          (decide_eq_true accepted)
        change ((sample :: rest).filter _ |>.map Mesh.Sample.weighted).sum = _
        rewrite [kept]
        change sample.weighted + ((rest.filter fun sample => decide (inside sample)).map Mesh.Sample.weighted).sum =
          term sample + (rest.map term).sum
        change _ = (if inside sample then sample.weighted else 0) + (rest.map term).sum
        rewrite [ite_eq_left accepted, previous]
        rfl
      · have dropped := Purelib.Data.List.Filter.filter_cons_of_neg
          (predicate := fun sample => decide (inside sample)) (head := sample) (tail := rest)
          (fun kept => (Bool.noConfusion (kept.symm.trans (decide_eq_false accepted))))
        change ((sample :: rest).filter _ |>.map Mesh.Sample.weighted).sum = _
        rewrite [dropped]
        change _ = (if inside sample then sample.weighted else 0) + (rest.map term).sum
        rewrite [ite_eq_right accepted, previous]
        ring1
  have original := (imageObservation_total observation inverse source).trans (filtered observation.samples)
  have indexed :=
    (coordinateSum_eq_sum (observation.samples.map term)).symm.trans
      (coordinateSum_map_eq_sumFin observation.samples term)
  rewrite [original, indexed, ← sumFin_mul_left]
  exact sumFin_congr (fun j => by
    let sample := observation.samples[j.val]'j.isLt
    change orientation * (if inside sample then sample.value * sample.weight else 0) =
      orientation * (if inside sample then sample.weight else 0) * sample.value
    by_cases member : inside sample
    · rewrite [ite_eq_left member, ite_eq_left member]
      ring1
    · rewrite [ite_eq_right member, ite_eq_right member]
      ring1)

end Purelib.Geometry.Surfaces.Atlas.Chart
