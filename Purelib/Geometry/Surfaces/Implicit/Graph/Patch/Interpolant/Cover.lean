module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant.AxisSlab
-- The original opposing wall selector determines the direction of the retained signed segment.
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.Fraction.Field
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Variation
import Purelib.Tactic.Ring

/-! # Recover every sampled affine zero on a covered original graph fiber -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch

open Purelib.Data.Rat
open Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Location)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (SegmentSlopes)
open SectionVolume

variable {outer chart : Box} {partition : outer.Partition} {equation : Sparse Rational 3} {normal : Fin 3}
  {patch : Patch equation chart normal} {base : Point Rational} {inside : patch.Contains base}

/-- A graph so admitted on a transverse point has strictly separated normal walls. -/
private theorem normal_proper (patch : Patch equation chart normal) (base : Point Rational)
    (inside : patch.Contains base) : (chart.axis normal).lower < (chart.axis normal).upper := by
  apply lt_of_le_of_ne (chart.axis normal).valid
  intro equal
  let value := (patch.tests.secants normal).orientedEval (fiber := patch.fiber base inside) patch.orientation
  have before : value (chart.axis normal).lower < 0 := patch.lower_negative base inside
  have after : 0 < value (chart.axis normal).upper := patch.upper_positive base inside
  have transported := after.trans_eq (congrArg value equal).symm
  exact (before.trans transported).2 (Basic.le_refl _)

/-- The original signed walls use opposite geometric sides. -/
private theorem signedSide_opposite (patch : Patch equation chart normal) :
    patch.signedSide true = !patch.signedSide false := by
  cases patch with
  | mk tests orientation negative positive => cases orientation <;> rfl

/-- At the chosen wall the original fiber reads its exact normal endpoint. -/
private theorem wallPoint_normal (patch : Patch equation chart normal) (base : Point Rational)
    (inside : patch.Contains base) (side : Bool) :
    patch.wallPoint base inside side normal = chart.endpoint normal (patch.signedSide side) :=
  (patch.fiber base inside).point_direction _

/-- Recover the signed unit clock of a point in the original chart over the same transverse base.

The returned rational clock belongs to the original wall-to-wall
segment, and every original ambient coordinate reads back exactly.
-/
public def wallClock (patch : Patch equation chart normal) (base : Point Rational) (inside : patch.Contains base)
    (query : Fin 3 → Rational) (here : chart.Contains query) (same : patch.project query = base) :
    { clock : Rational // affineClock.Contains clock ∧
      ∀ axis, Box.segmentPoint (patch.wallPoint base inside false) (patch.wallPoint base inside true) clock axis =
        query axis } := by
  let interval := chart.axis normal
  let forward := (query normal - interval.lower) / interval.width
  have widthPositive : 0 < interval.width := Arithmetic.sub_pos_direct (patch.normal_proper base inside)
  have forwardLow : 0 ≤ forward :=
    Field.div_nonneg_direct (Arithmetic.sub_nonneg_direct (here normal).1) widthPositive.le
  have forwardHigh : forward ≤ 1 := (Field.div_le_iff_pos widthPositive).mpr
    ((Arithmetic.sub_le_sub_right_direct (here normal).2 interval.lower).trans_eq (by
      change interval.width = 1 * interval.width
      ring1))
  have affine : interval.lower + interval.width * forward = query normal := by
    have cancel := Fraction.Field.div_mul_cancel_of_ne (query normal - interval.lower) interval.width widthPositive.ne'
    calc
      _ = interval.lower + forward * interval.width := by ring1
      _ = interval.lower + (query normal - interval.lower) := congrArg (fun value => interval.lower + value) cancel
      _ = _ := by ring1
  let clock := if patch.signedSide false then 1 - forward else forward
  have clockLow : 0 ≤ clock := by
    unfold clock
    split
    · exact Arithmetic.sub_nonneg_direct forwardHigh
    · exact forwardLow
  have clockHigh : clock ≤ 1 := by
    unfold clock
    split
    · exact (Arithmetic.sub_le_sub_left_direct forwardLow 1).trans_eq (by ring1)
    · exact forwardHigh
  refine ⟨clock, ⟨clockLow, clockHigh⟩, ?_⟩
  intro axis
  by_cases directed : axis = normal
  · subst axis
    unfold Box.segmentPoint
    rw [patch.wallPoint_normal base inside, patch.wallPoint_normal base inside, patch.signedSide_opposite]
    unfold clock
    cases side : patch.signedSide false
    · rw [show (!false : Bool) = true by rfl, ite_eq_right (by decide +kernel : ¬ false = true), Box.endpoint_lower,
        Box.endpoint_upper]
      exact affine
    · rw [show (!true : Bool) = false by rfl, ite_eq_left rfl, Box.endpoint_upper, Box.endpoint_lower]
      change interval.upper + (interval.lower - interval.upper) * (1 - forward) = query normal
      calc
        _ = interval.lower + interval.width * forward := by
          change _ = interval.lower + (interval.upper - interval.lower) * forward
          ring1
        _ = _ := affine
  · let original := patch.fiber (patch.project query) (patch.project_inside here)
    let chosen := patch.fiber base inside
    have originalAxis := patch.fiber_project_point here axis
    rw [original.point_transverse _ axis directed] at originalAxis
    have baseAxis : original.base axis = chosen.base axis :=
      congrArg (fun tag : Point Rational => if axis = (graphAxes normal).t then tag.x else tag.y) same
    have fixed : chosen.base axis = query axis := baseAxis.symm.trans originalAxis
    unfold Box.segmentPoint wallPoint
    rw [chosen.point_transverse _ axis directed, chosen.point_transverse _ axis directed]
    calc
      _ = chosen.base axis := by ring1
      _ = _ := fixed

/-- The selected direction traverses the exact two original normal walls in strict order. -/
private theorem walls_ordered (patch : Patch equation chart normal) (base : Point Rational)
    (inside : patch.Contains base) :
    AxisSlab.Ordered (patch.signedSide true) (patch.wallPoint base inside false normal)
      (patch.wallPoint base inside true normal) := by
  have positive := patch.normal_proper base inside
  rw [patch.wallPoint_normal base inside, patch.wallPoint_normal base inside, patch.signedSide_opposite]
  unfold AxisSlab.Ordered
  cases side : patch.signedSide false
  · rw [show (!false : Bool) = true by rfl, ite_eq_left rfl, Box.endpoint_lower, Box.endpoint_upper]
    exact positive
  · rw [show (!true : Bool) = false by rfl, ite_eq_right (by decide +kernel : ¬ false = true), Box.endpoint_upper,
      Box.endpoint_lower]
    exact positive

/-- The original chart's strict polynomial secant signs certify all enclosed interpolant cells. -/
public theorem affineSlab_of_enclosed (patch : Patch equation chart normal)
    (volume : SectionVolume equation partition) (proper : outer.Proper)
    (enclosed : ∀ leaf : Fin partition.leaves.length, AxisSlab.Overlaps chart (partition.leaves.get leaf) →
      (partition.leaves.get leaf).Refines chart) :
    ∀ cell, AxisSlab.CellReady volume chart normal (patch.signedSide true) cell := by
  apply AxisSlab.readyOfSecants proper patch.tests.secants enclosed
  cases patch with
  | mk tests orientation negative positive =>
    cases orientation with
    | positive signed => exact signed
    | negative signed => exact signed

namespace AffineRoot

variable {volume : SectionVolume equation partition} {proper : outer.Proper}

/-- A positive original affine walk recovers every affine zero on the same transverse chart fiber.

The inspected zero retains its own geometric location. The exact readback
uses the common checked tetrahedral faces even at a coincident seam.
-/
public theorem covers (saved : AffineRoot patch volume base inside proper)
    (slopes : SegmentSlopes volume saved.split proper) (faces : CheckedFaces partition)
    (positive : ∀ occurrence, 0 < slopes.get occurrence) {query : Fin 3 → Rational}
    (here : chart.Contains query) (same : patch.project query = base)
    (location : Location partition query) (zero : volume.affineValue location = 0) :
    ∀ axis, saved.point axis = query axis := by
  let clock := patch.wallClock base inside query here same
  let onLine := location.ofEqualCoordinates (fun axis => (clock.property.2 axis).symm)
  have onRoot : volume.affineValue onLine = 0 := zero
  have sameClock := saved.root.unique slopes faces positive clock.property.1 onLine onRoot
  intro axis
  change Box.segmentPoint (patch.wallPoint base inside false) (patch.wallPoint base inside true) saved.root.clock axis =
    query axis
  rw [← sameClock]
  exact clock.property.2 axis

/-- Compare a retained root with every original affine zero in the accepted chart above the same base.

The original slab certifies every piece of the actual split. Therefore
the checked analytic enclosure or a prior compiled slab can be shared
by all graph fibers instead of proving a separate condition per point.
-/
public theorem coversInSlab (saved : AffineRoot patch volume base inside proper)
    (faces : CheckedFaces partition)
    (ready : ∀ cell, AxisSlab.CellReady volume chart normal (patch.signedSide true) cell)
    {query : Fin 3 → Rational} (here : chart.Contains query) (same : patch.project query = base)
    (location : Location partition query) (zero : volume.affineValue location = 0) :
    ∀ axis, saved.point axis = query axis := by
  let slopes := SegmentSlopes.build volume saved.split proper
  have endpoint (side : Bool) : chart.Contains (patch.wallPoint base inside side) :=
    ((chart.face_contains_iff normal (patch.signedSide side) _).mp
      (patch.wallPoint_on_face base inside side)).1
  let fiber := patch.fiber base inside
  have fixed (axis : Fin 3) (off : axis ≠ normal) :
      patch.wallPoint base inside false axis = patch.wallPoint base inside true axis :=
    (fiber.point_transverse _ axis off).trans (fiber.point_transverse _ axis off).symm
  have positive := AxisSlab.positiveOn proper ready slopes (endpoint false) (endpoint true)
    ⟨Basic.le_refl _, Basic.le_refl _⟩ fixed (patch.walls_ordered base inside)
  exact saved.covers slopes faces positive here same location zero

/-- The sampled zero differs from an independently refined original graph sample by its own leaf remainder.

The transverse coordinates agree exactly. On the original normal axis the
retained graph bracket width and the actual sampled-interpolant residual
pay the displacement, through the original positive secant margin.
-/
public theorem liftAt_gap (saved : AffineRoot patch volume base inside proper) (depth : Nat) (axis : Fin 3) :
    Fraction.abs (patch.liftAt base inside depth axis - saved.point axis) ≤
      patch.liftAtAllowance (FaceValueRange.remainderBound equation
        (partition.leaves.get saved.root.location.1)) depth axis := by
  have paid := patch.liftAtAllowance_covers saved.inside_chart saved.residual_le depth axis
  have same := patch.liftAt_eq_of_tag_eq saved.project_point (patch.project_inside saved.inside_chart)
    inside depth axis
  rw [same] at paid
  exact paid

end AffineRoot

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch
