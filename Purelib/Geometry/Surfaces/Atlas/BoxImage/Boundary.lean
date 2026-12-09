module

public import Purelib.Geometry.Surfaces.Atlas.BoxImage.Partition
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary.Signed
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed physical box-image readings with covered inverse poles -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.Chart

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_succ)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Polygons.SignedArea.CoordinateFan (coordinate)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.Boundary (OnBoxBoundary)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)

/-- Add the original signed weighted readings with coefficients from their cached inverse outcomes.

Every row uses its exact original physical sample and retained inverse
outcome. A denominator failure retains its diagnostics and contributes
zero to this partial reading.
-/
def retainedImageTotal {root : Box} {mesh : Mesh root} {density : Canonical → Rational}
    (original : Mesh.Observation mesh density) (inverse : RationalMap) (source : Box)
    (outcomes : ∀ index : Fin original.samples.length,
      TagOutcome inverse source (original.samples.get index).tag.point) : Rational :=
  sumFin (fun index => (outcomes index).indicator * (original.samples.get index).weighted)

/-- A finite sum on one original index is its only entry. -/
private theorem single_sum (values : Fin 1 → Rational) : sumFin values = values 0 := by
  rw [sumFin_succ]
  exact add_zero _

/-- The signed membership of a single box mask is its original guarded point test. -/
private theorem unit_signedMembership (inverse : RationalMap) (source root : Box) (tag : Canonical) :
    Mesh.signedMembership (fun _ : Fin 1 => enclosedInverseMem inverse source root) (fun _ => 1) tag =
      (if enclosedInverseMem inverse source root tag then 1 else 0) :=
  single_sum _

/-- Each original physical tag belongs to the original observed root. -/
private theorem observed_tag_inside {root : Box} {mesh : Mesh root} {density : Canonical → Rational}
    (original : Mesh.Observation mesh density) (entry : Mesh.Sample density)
    (member : entry ∈ original.samples) : root.Contains entry.tag.point :=
  mesh.samples_tag_inside density entry (original.samples_eq ▸ member)

/-- The cache-based signed total has the exact original guarded mask reading.

The comparison is on the same observation. Its proof only compares
coefficients and never evaluates a second inverse in the cache-based sum.
-/
theorem retainedImageTotal_eq_mask {root : Box} {mesh : Mesh root} {density : Canonical → Rational}
    (original : Mesh.Observation mesh density) (inverse : RationalMap) (source : Box)
    (outcomes : ∀ index : Fin original.samples.length,
      TagOutcome inverse source (original.samples.get index).tag.point) :
    retainedImageTotal original inverse source outcomes =
      (original.mask (enclosedInverseMem inverse source root)).total := by
  symm
  calc
    _ = sumFin (fun _ : Fin 1 => 1 * (original.mask (enclosedInverseMem inverse source root)).total) := by
      rw [single_sum, one_mul]
    _ = sumFin (fun index : Fin original.samples.length =>
      Mesh.signedMembership (fun _ : Fin 1 => enclosedInverseMem inverse source root) (fun _ => 1)
        (original.samples.get index).tag.point * (original.samples.get index).weighted) :=
      original.signedMasks_total (fun _ : Fin 1 => enclosedInverseMem inverse source root) (fun _ => 1)
    _ = _ := by
      apply sumFin_congr
      intro index
      let entry := original.samples.get index
      have inside := observed_tag_inside original entry (List.getElem_mem index.isLt)
      change Mesh.signedMembership (fun _ : Fin 1 => enclosedInverseMem inverse source root) (fun _ => 1)
          entry.tag.point * entry.weighted = (outcomes index).indicator * entry.weighted
      rw [unit_signedMembership, (outcomes index).indicator_original]
      by_cases accepted : inverse.Defined (coordinatePoint entry.tag.point) ∧
          inverseMem inverse.eval source entry.tag.point
      · rw [ite_eq_left (show enclosedInverseMem inverse source root entry.tag.point from ⟨inside, accepted⟩),
          ite_eq_left accepted]
      · rw [ite_eq_right (fun guarded : enclosedInverseMem inverse source root entry.tag.point => accepted guarded.2),
          ite_eq_right accepted]

/-- Off the certified cover, forward image membership needs chart admission only at strict parameters.

A closed source witness on any original edge would contradict the actual
clear leaf. The two original inverse laws therefore recover the independent
forward image test, including for a source with a collapsed edge.
-/
private theorem guarded_iff_image_off_cover {forward inverse : RationalMap}
    {domain region : Point Rational → Prop} (chart : Chart forward.eval inverse.eval domain region)
    (source root leaf : Box) (tag : Canonical) (tagInRoot : root.Contains tag) (tagInLeaf : leaf.Contains tag)
    (interior : ∀ point, source.StrictContains (coordinate point) → domain point)
    (defined : ∀ point, source.Contains (coordinate point) → forward.Defined point)
    (cover : List Box) (covers : ∀ point, OnBoxBoundary source (coordinate point) →
      ∃ candidate ∈ cover, candidate.Contains (coordinate (forward.eval point)))
    (clear : Mesh.meetsCover leaf cover = false)
    (regionTag : region (coordinatePoint tag)) (inverseTag : inverse.Defined (coordinatePoint tag)) :
    enclosedInverseMem inverse source root tag ↔
      ∃ point, source.Contains (coordinate point) ∧ forward.Defined point ∧ coordinate (forward.eval point) = tag := by
  constructor
  · intro accepted
    let parameter := inverse.eval (coordinatePoint tag)
    exact ⟨parameter, accepted.2.2, defined parameter accepted.2.2,
      (congrArg coordinate (chart.position_coordinates _ regionTag)).trans (coordinate_coordinatePoint tag)⟩
  · rintro ⟨parameter, member, _, originalImage⟩
    have strict : source.StrictContains (coordinate parameter) := by
      rcases (Box.Boundary.strict_or_boundary source _).mp member with strict | boundary
      · exact strict
      · obtain ⟨candidate, inCover, atCandidate⟩ := covers parameter boundary
        exact ((Mesh.separated_of_meetsCover_false leaf clear inCover).points_ne tagInLeaf atCandidate
          originalImage.symm).elim
    have exactPoint : forward.eval parameter = coordinatePoint tag :=
      Point.ext (congrArg Canonical.re originalImage) (congrArg Canonical.im originalImage)
    have readback : inverse.eval (coordinatePoint tag) = parameter :=
      (congrArg inverse.eval exactPoint.symm).trans (chart.coordinates_position parameter (interior parameter strict))
    refine ⟨tagInRoot, inverseTag, ?_⟩
    change source.Contains (coordinate (inverse.eval (coordinatePoint tag)))
    rw [readback]
    exact member

/-- The covered tag difference of two indicators only reads zero or a signed copy of the cached density. -/
private theorem indicator_discrepancy_bounds (first last : Prop) [Decidable first] [Decidable last]
    {value ceiling : Rational} (nonnegative : 0 ≤ ceiling) (bounded : -ceiling ≤ value ∧ value ≤ ceiling) :
    let discrepancy := ((if first then (1 : Rational) else 0) - (if last then 1 else 0)) * value;
    -ceiling ≤ discrepancy ∧ discrepancy ≤ ceiling := by
  dsimp only
  have zeroBounds : -ceiling ≤ (0 : Rational) ∧ (0 : Rational) ≤ ceiling :=
    ⟨(show -(0 : Rational) = 0 by ring1) ▸ Arithmetic.neg_le_neg_direct nonnegative, nonnegative⟩
  by_cases firstInside : first
  · rw [ite_eq_left firstInside]
    by_cases lastInside : last
    · rw [ite_eq_left lastInside, show ((1 : Rational) - 1) * value = 0 by ring1]
      exact zeroBounds
    · rw [ite_eq_right lastInside, show ((1 : Rational) - 0) * value = value by ring1]
      exact bounded
  · rw [ite_eq_right firstInside]
    by_cases lastInside : last
    · rw [ite_eq_left lastInside, show ((0 : Rational) - 1) * value = -value by ring1]
      exact ⟨Arithmetic.neg_le_neg_direct bounded.2,
        (Arithmetic.neg_le_neg_direct bounded.1).trans_eq (by ring1)⟩
    · rw [ite_eq_right lastInside, show ((0 : Rational) - 0) * value = 0 by ring1]
      exact zeroBounds

/-- Pay the cached signed physical image sum against the independent forward image mask.

Only clear physical leaves require an admitted, defined original inverse.
The certified mapped boundary cover excludes boundary preimages on those
leaves. On every other leaf, the discrepancy of the actual memberships is
bounded by the retained absolute density and the original cover payment.
-/
theorem retainedImageTotal_reference_bounds {forward inverse : RationalMap}
    {domain region : Point Rational → Prop} (chart : Chart forward.eval inverse.eval domain region)
    {root : Box} {mesh : Mesh root} {density : Canonical → Rational} (original : Mesh.Observation mesh density)
    (source : Box) (outcomes : ∀ index : Fin original.samples.length,
      TagOutcome inverse source (original.samples.get index).tag.point)
    (interior : ∀ point, source.StrictContains (coordinate point) → domain point)
    (defined : ∀ point, source.Contains (coordinate point) → forward.Defined point)
    (inside : Canonical → Prop) [∀ tag, Decidable (inside tag)]
    (originalImage : ∀ tag, inside tag ↔ ∃ point, source.Contains (coordinate point) ∧ forward.Defined point ∧
      coordinate (forward.eval point) = tag)
    (cover : List Box) (covers : ∀ point, OnBoxBoundary source (coordinate point) →
      ∃ candidate ∈ cover, candidate.Contains (coordinate (forward.eval point)))
    {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling)
    (fine : mesh.Fine (margin ^ 2))
    (clear : ∀ entry ∈ original.samples, Mesh.meetsCover entry.box cover = false →
      region (coordinatePoint entry.tag.point) ∧ inverse.Defined (coordinatePoint entry.tag.point))
    (bounded : ∀ entry ∈ original.samples, -ceiling ≤ entry.value ∧ entry.value ≤ ceiling) :
    let difference := retainedImageTotal original inverse source outcomes - (original.mask inside).total
    let allowance := (cover.map fun box => Box.Content.boxContent (box.enlarge margin marginNonnegative)).sum * ceiling;
    -allowance ≤ difference ∧ difference ≤ allowance := by
  let active := fun _ : Fin 1 => enclosedInverseMem inverse source root
  let orientation : Fin 1 → Rational := fun _ => 1
  have onClear (entry : Mesh.Sample density) (member : entry ∈ original.samples)
      (offCover : Mesh.meetsCover entry.box cover = false) :
      Mesh.signedMembership active orientation entry.tag.point = if inside entry.tag.point then 1 else 0 := by
    have admitted := clear entry member offCover
    have equivalence := (guarded_iff_image_off_cover chart source root entry.box entry.tag.point
      (observed_tag_inside original entry member) entry.tag.inside interior defined cover covers
      offCover admitted.1 admitted.2).trans (originalImage entry.tag.point).symm
    rw [unit_signedMembership]
    by_cases accepted : inside entry.tag.point
    · rw [ite_eq_left (equivalence.mpr accepted), ite_eq_left accepted]
    · rw [ite_eq_right (fun covered => accepted (equivalence.mp covered)), ite_eq_right accepted]
  have onCover (entry : Mesh.Sample density) (member : entry ∈ original.samples) :
      let discrepancy := (Mesh.signedMembership active orientation entry.tag.point -
        (if inside entry.tag.point then 1 else 0)) * entry.value;
      -ceiling ≤ discrepancy ∧ discrepancy ≤ ceiling := by
    dsimp only
    rw [unit_signedMembership]
    exact indicator_discrepancy_bounds _ _ ceilingNonnegative (bounded entry member)
  have paid := original.signedMasks_reference_bounds active orientation inside cover
    marginNonnegative ceilingNonnegative fine onClear (fun entry member _ => onCover entry member)
  have total : sumFin (fun cell => orientation cell * (original.mask (active cell)).total) =
      retainedImageTotal original inverse source outcomes := by
    rw [single_sum]
    change 1 * (original.mask (enclosedInverseMem inverse source root)).total = _
    rw [one_mul, retainedImageTotal_eq_mask]
  dsimp only at paid
  rw [total] at paid
  exact paid

end Purelib.Geometry.Surfaces.Atlas.Chart
