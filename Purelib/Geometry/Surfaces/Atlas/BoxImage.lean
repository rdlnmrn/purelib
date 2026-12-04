module

public import Purelib.Geometry.Surfaces.Atlas
public import Purelib.Geometry.Rational.Box.Boundary.Projection
public import Purelib.Geometry.Polygons.SignedArea.CoordinateFan
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Geometry.Rational.Box.Bounds
import Purelib.Data.Rat.Interval.Bisection
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.List.Membership
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Tactic.Ring

open Purelib.Data.Rat.Geometric
/-!
# Exact membership of original chart-box images

The original inverse turns a physical point into its candidate parameter.
Oppositely classified physical points give arbitrarily tight finite brackets
on the same original affine segment. Projection of the actual inside
preimage reaches a genuine original box boundary point.
-/

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval (Bounds)
open Purelib.Data.Rat.Interval.Bisection
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_nonneg)
open Purelib.Data.List.Membership (mem_append)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Boundary (OnBoxBoundary)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)

/-- Read a physical coordinate point in the original plane point carrier. -/
@[expose] def coordinatePoint (point : Canonical) : Point Rational := ⟨point.re, point.im⟩

/-- Conversion to the plane point carrier retains both original rational coordinates. -/
theorem coordinate_coordinatePoint (point : Canonical) : coordinate (coordinatePoint point) = point := by
  cases point
  rfl

/-- Decide membership in the original source box after applying the original inverse. -/
@[expose] def inverseMem (inverse : Point Rational → Point Rational) (source : Box) (point : Canonical) : Prop :=
  source.Contains (coordinate (inverse (coordinatePoint point)))

/-- The original point membership uses the four exact endpoint comparisons of its original preimage. -/
instance inverseMemDecidable (inverse : Point Rational → Point Rational) (source : Box) (point : Canonical) :
    Decidable (inverseMem inverse source point) := by
  unfold inverseMem
  infer_instance

variable {forward inverse : Point Rational → Point Rational} {domain region : Point Rational → Prop}

/-- On the original physical region, the exact inverse test is the true original closed-box image membership. -/
theorem inverseMem_iff_image (chart : Chart forward inverse domain region) (source : Box)
    (sourceDomain : ∀ parameter, source.Contains (coordinate parameter) → domain parameter)
    (point : Canonical) (admitted : region (coordinatePoint point)) :
    inverseMem inverse source point ↔
      ∃ parameter, source.Contains (coordinate parameter) ∧ coordinate (forward parameter) = point := by
  constructor
  · intro member
    exact ⟨inverse (coordinatePoint point), member,
      (congrArg coordinate (chart.position_coordinates _ admitted)).trans (coordinate_coordinatePoint point)⟩
  · rintro ⟨parameter, member, image⟩
    have same : forward parameter = coordinatePoint point := by
      exact Point.ext (congrArg Canonical.re image) (congrArg Canonical.im image)
    change source.Contains (coordinate (inverse (coordinatePoint point)))
    rewrite [← same, chart.coordinates_position parameter (sourceDomain parameter member)]
    exact member

/-- Exact opposite endpoint decisions persist on a member of the same original finite dyadic partition. -/
private theorem opposite_part (test : Rational → Prop) [∀ time, Decidable (test time)] :
    ∀ (depth : Nat) (interval : Bounds), test interval.lower → ¬ test interval.upper →
      ∃ part ∈ parts depth interval, test part.lower ∧ ¬ test part.upper
  | 0, interval, inside, outside => ⟨interval, List.Mem.head _, inside, outside⟩
  | depth + 1, interval, inside, outside => by
      by_cases middle : test (midpoint interval)
      · obtain ⟨part, member, entered, excluded⟩ := opposite_part test depth (rightHalf interval) middle outside
        exact ⟨part, (parts_split depth interval).symm ▸ mem_append.mpr (Or.inr member), entered, excluded⟩
      · obtain ⟨part, member, entered, excluded⟩ := opposite_part test depth (leftHalf interval) inside middle
        exact ⟨part, (parts_split depth interval).symm ▸ mem_append.mpr (Or.inl member), entered, excluded⟩

/-- The square of the actual half-power width is the corresponding quarter power. -/
private theorem half_sq_pow (depth : Nat) :
    (((1 / 2 : Rational) ^ depth) ^ 2) = (1 / 4 : Rational) ^ depth := by
  calc
    _ = (1 / 2 : Rational) ^ (depth * 2) := (pow_mul _ _ _).symm
    _ = _ := by
      rewrite [Nat.mul_comm depth 2, pow_mul, show (1 / 2 : Rational) ^ 2 = 1 / 4 by decide]
      rfl

/-- Opposite original inverse tests force a genuine mapped boundary arbitrarily near the same physical leaf.

Use a finite dyadic bracket on the actual affine segment joining the two
supplied leaf points. The original inverse variation and side projection
lead to an actual original boundary parameter. Forward variation pays
the squared distance from its image back to a retained point of the leaf.
-/
theorem boundary_near_of_opposite (chart : Chart forward inverse domain region) (source leaf : Box)
    (leafRegion : ∀ point : Canonical, leaf.Contains point → region (coordinatePoint point))
    (forwardScale inverseScale : Rational)
    (forwardNonnegative : 0 ≤ forwardScale) (inverseNonnegative : 0 ≤ inverseScale)
    (forwardVariation : ∀ first last : Point Rational,
      source.Contains (coordinate first) → source.Contains (coordinate last) →
      normSq (coordinate (forward first) - coordinate (forward last)) ≤
        forwardScale * normSq (coordinate first - coordinate last))
    (inverseVariation : ∀ first last : Point Rational,
      leaf.Contains (coordinate first) → leaf.Contains (coordinate last) →
      normSq (coordinate (inverse first) - coordinate (inverse last)) ≤
        inverseScale * normSq (coordinate first - coordinate last))
    {first last : Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last)
    (entered : inverseMem inverse source first) (excluded : ¬ inverseMem inverse source last)
    (radius : Rational) (positive : 0 < radius) :
    ∃ point, leaf.Contains point ∧ ∃ parameter : Point Rational,
      OnBoxBoundary source (coordinate parameter) ∧
        normSq (point - coordinate (forward parameter)) ≤ radius ^ 2 := by
  let interval : Bounds := ⟨0, 1, by decide⟩
  let path := Affine.line first (last - first)
  let test (time : Rational) := inverseMem inverse source (path time)
  have lower : test interval.lower := by
    change inverseMem inverse source (path 0)
    unfold path
    rewrite [Affine.line_zero]
    exact entered
  have upper : ¬ test interval.upper := by
    change ¬ inverseMem inverse source (path 1)
    unfold path
    rewrite [Affine.line_one]
    exact excluded
  let scale := forwardScale * inverseScale * leaf.diagonalSq
  let depth := Depth.rateDepth (1 / 4) scale (radius ^ 2)
  have scaleNonnegative : 0 ≤ scale := Arithmetic.mul_nonneg_direct
    (Arithmetic.mul_nonneg_direct forwardNonnegative inverseNonnegative) leaf.diagonalSq_nonneg
  have paid := Depth.rateDepth_sufficient (by decide : (0 : Rational) ≤ 1 / 4) (by decide)
    scaleNonnegative (Arithmetic.pow_pos_direct positive 2)
  obtain ⟨part, partMember, fromInside, toOutside⟩ := opposite_part test depth interval lower upper
  let active := path part.lower
  let rejected := path part.upper
  have inActive : leaf.Contains active := Box.contains_line firstInside lastInside
    (parts_subset depth interval partMember ⟨le_rfl, part.valid⟩)
  have inRejected : leaf.Contains rejected := Box.contains_line firstInside lastInside
    (parts_subset depth interval partMember ⟨part.valid, le_rfl⟩)
  let original := inverse (coordinatePoint active)
  let other := inverse (coordinatePoint rejected)
  have originalInside : source.Contains (coordinate original) := fromInside
  let side := Box.outsideSide (show ¬ source.Contains (coordinate other) from toOutside)
  let boundary := coordinatePoint (side.projectInside (coordinate original))
  have boundaryOn : OnBoxBoundary source (coordinate boundary) := by
    exact (coordinate_coordinatePoint (side.projectInside (coordinate original))).symm ▸
      side.projectInside_boundary originalInside
  have preimageNear : normSq (coordinate original - coordinate boundary) ≤
      inverseScale * normSq (active - rejected) := by
    have projected : normSq (coordinate original - coordinate boundary) ≤
        normSq (coordinate original - coordinate other) := by
      rewrite [coordinate_coordinatePoint]
      exact side.projectInside_distance_sq_le originalInside
    have inverseBound := inverseVariation (coordinatePoint active) (coordinatePoint rejected)
      ((coordinate_coordinatePoint active).symm ▸ inActive)
      ((coordinate_coordinatePoint rejected).symm ▸ inRejected)
    rewrite [coordinate_coordinatePoint, coordinate_coordinatePoint] at inverseBound
    exact projected.trans inverseBound
  have activeRead : coordinate (forward original) = active :=
    (congrArg coordinate (chart.position_coordinates _ (leafRegion active inActive))).trans
      (coordinate_coordinatePoint _)
  have physicalNear : normSq (active - coordinate (forward boundary)) ≤
      forwardScale * (inverseScale * normSq (active - rejected)) := by
    have bound := forwardVariation original boundary originalInside boundaryOn.1
    rewrite [activeRead] at bound
    exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_left_direct preimageNear forwardNonnegative)
  have width : (part.lower - part.upper) ^ 2 = (1 / 4 : Rational) ^ depth := by
    calc
      _ = part.width ^ 2 := by unfold Bounds.width; ring1
      _ = ((1 / 2 : Rational) ^ depth) ^ 2 := by
        rewrite [parts_width depth interval partMember]
        have one : interval.width = 1 := by decide
        rewrite [one, Fraction.Field.one_mul]
        rfl
      _ = _ := half_sq_pow depth
  have distance : normSq (active - rejected) ≤ leaf.diagonalSq * (1 / 4 : Rational) ^ depth := by
    change normSq (path part.lower - path part.upper) ≤ _
    rewrite [Affine.normSq_line_sub, width]
    exact Arithmetic.mul_le_mul_of_nonneg_right_direct
      (leaf.normSq_sub_le_diagonalSq lastInside firstInside)
      (Arithmetic.pow_nonneg_direct (by decide : (0 : Rational) ≤ 1 / 4) depth)
  refine ⟨active, inActive, boundary, boundaryOn, physicalNear.trans ?_⟩
  calc
    _ ≤ forwardScale * (inverseScale * (leaf.diagonalSq * (1 / 4 : Rational) ^ depth)) :=
      Arithmetic.mul_le_mul_of_nonneg_left_direct
        (Arithmetic.mul_le_mul_of_nonneg_left_direct distance inverseNonnegative) forwardNonnegative
    _ = (1 / 4 : Rational) ^ depth * scale := by unfold scale; ring1
    _ ≤ _ := paid

/-- Closed box membership distinguishes the strict interior from an actual boundary endpoint equality. -/
theorem strict_or_boundary (box : Box) {point : Canonical} (inside : box.Contains point) :
    box.StrictContains point ∨ OnBoxBoundary box point := by
  have strict {a b : Rational} (order : a ≤ b) (unequal : a ≠ b) : a < b :=
    ⟨order, fun reverse => unequal (Basic.le_antisymm a b order reverse)⟩
  by_cases left : point.re = box.xLower
  · exact Or.inr ⟨inside, Or.inl left⟩
  by_cases right : point.re = box.xUpper
  · exact Or.inr ⟨inside, Or.inr (Or.inl right)⟩
  by_cases bottom : point.im = box.yLower
  · exact Or.inr ⟨inside, Or.inr (Or.inr (Or.inl bottom))⟩
  by_cases top : point.im = box.yUpper
  · exact Or.inr ⟨inside, Or.inr (Or.inr (Or.inr top))⟩
  exact Or.inl ⟨strict inside.1 (fun same => left same.symm), strict inside.2.1 right,
    strict inside.2.2.1 (fun same => bottom same.symm), strict inside.2.2.2 top⟩

/-- The physical leaf meets the stated positive-radius neighborhood of the genuine mapped box boundary. -/
@[expose] def nearBoundary (forward : Point Rational → Point Rational) (source leaf : Box)
    (radius : Rational) : Prop :=
  ∃ point, leaf.Contains point ∧ ∃ parameter : Point Rational,
    OnBoxBoundary source (coordinate parameter) ∧
      normSq (point - coordinate (forward parameter)) ≤ radius ^ 2

/-- Away from the actual mapped boundary, the original inverse test is constant on the whole leaf. -/
theorem inverseMem_iff_of_clear (chart : Chart forward inverse domain region) (source leaf : Box)
    (leafRegion : ∀ point : Canonical, leaf.Contains point → region (coordinatePoint point))
    (forwardScale inverseScale : Rational)
    (forwardNonnegative : 0 ≤ forwardScale) (inverseNonnegative : 0 ≤ inverseScale)
    (forwardVariation : ∀ first last : Point Rational,
      source.Contains (coordinate first) → source.Contains (coordinate last) →
      normSq (coordinate (forward first) - coordinate (forward last)) ≤
        forwardScale * normSq (coordinate first - coordinate last))
    (inverseVariation : ∀ first last : Point Rational,
      leaf.Contains (coordinate first) → leaf.Contains (coordinate last) →
      normSq (coordinate (inverse first) - coordinate (inverse last)) ≤
        inverseScale * normSq (coordinate first - coordinate last))
    {radius : Rational} (positive : 0 < radius) (clear : ¬ nearBoundary forward source leaf radius)
    {first last : Canonical} (firstInside : leaf.Contains first) (lastInside : leaf.Contains last) :
    inverseMem inverse source first ↔ inverseMem inverse source last := by
  have stable {a b : Canonical} (inA : leaf.Contains a) (inB : leaf.Contains b)
      (member : inverseMem inverse source a) : inverseMem inverse source b := by
    by_cases other : inverseMem inverse source b
    · exact other
    · exact (clear (boundary_near_of_opposite chart source leaf leafRegion forwardScale inverseScale
        forwardNonnegative inverseNonnegative forwardVariation inverseVariation inA inB member other
        radius positive)).elim
  exact ⟨stable firstInside lastInside, stable lastInside firstInside⟩

/-- A contained inverse preimage away from the boundary is in the strict original parameter box. -/
theorem inverseMem_strict_of_clear (chart : Chart forward inverse domain region) {source leaf : Box}
    {radius : Rational}
    (clear : ¬ nearBoundary forward source leaf radius) {point : Canonical} (inLeaf : leaf.Contains point)
    (admitted : region (coordinatePoint point)) (member : inverseMem inverse source point) :
    source.StrictContains (coordinate (inverse (coordinatePoint point))) := by
  rcases strict_or_boundary source member with strict | boundary
  · exact strict
  · have registered : coordinate (forward (inverse (coordinatePoint point))) = point :=
      (congrArg coordinate (chart.position_coordinates _ admitted)).trans (coordinate_coordinatePoint point)
    apply False.elim
    apply clear
    refine ⟨point, inLeaf, inverse (coordinatePoint point), boundary, ?_⟩
    rewrite [registered]
    have zero : normSq (point - point) = 0 := by
      change (point.re - point.re) ^ 2 + (point.im - point.im) ^ 2 = 0
      ring1
    exact zero.trans_le (Arithmetic.sq_nonneg_direct radius)

end Purelib.Geometry.Surfaces.Atlas.Chart
