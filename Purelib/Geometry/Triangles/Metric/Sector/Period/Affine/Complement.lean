module

public import Purelib.Geometry.Triangles.Metric.Sector.Period.Affine.Reading
import Purelib.Geometry.Plane.Point.Vector
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Fin.Bijection.Enumeration
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # The complementary affine turns of an original positively oriented corner -/

public section

namespace Purelib.Geometry.Plane.Metric.Gram

open Purelib.Data.Rat.Fraction (Rational)
open Point.Affine (affineCombination)
open Point.Determinant (positionDeterminant)
open Point.Vector (determinant_opposite displacement opposite)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The same affine coefficient survives the simultaneous half turn of both original rays. -/
private theorem affineTurningForm_opposite (form : Gram Rational) (first last : Point Rational) (time : Rational) :
    form.affineTurningForm (opposite first) (opposite last) time = form.affineTurningForm first last time := by
  let aspect := affineCombination (1 - time) first time last
  let velocity := displacement first last
  have position : affineCombination (1 - time) (opposite first) time (opposite last) = opposite aspect := by
    apply Point.ext <;> dsimp only [aspect, affineCombination, opposite] <;> ring1
  have tangent : displacement (opposite first) (opposite last) = opposite velocity := by
    apply Point.ext <;> dsimp only [velocity, displacement, opposite] <;> ring1
  have quadrance : form.quadrance (opposite aspect) = form.quadrance aspect := by
    dsimp only [quadrance, pairing, opposite]
    ring1
  change form.turningForm _ (displacement (opposite first) (opposite last)) = form.turningForm aspect velocity
  rewrite [position, tangent, turningForm, determinant_opposite, quadrance]
  rfl

/-- Simultaneous negation preserves the actual weighted affine readings on the same retained clock. -/
theorem affineCornerReading_opposite (form : Gram Rational) (grid clock : Quadrature) (first last : Point Rational) :
    form.affineCornerReading grid clock (opposite first) (opposite last) =
      form.affineCornerReading grid clock first last := by
  unfold affineCornerReading
  apply congrArg (fun reading : Rational => reading / grid.fullTurnDenominator)
  apply Cell.taggedReading_congr
  intro cell _
  exact congrArg (grid.density form.determinant * ·) (form.affineTurningForm_opposite first last cell.start)

end Purelib.Geometry.Plane.Metric.Gram

namespace Purelib.Geometry.Triangles.Metric.Sector

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Data.Fin.Cyclic.Predecessor (cyclicBijection cyclicBijection_forward cyclicSuccessor)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Point.Vector (opposite opposite_opposite scale scale_one determinant_opposite)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond (Source)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

/-- The four-ray fan follows the two original rays and their exact opposites. -/
private def complementaryRay (first last : Point Rational) : Fin 4 → Point Rational :=
  Fin.cases first (Fin.cases last (Fin.cases (opposite first) (Fin.cases (opposite last) Fin.elim0)))

/-- The four original ray pairs all retain proper positive orientations. -/
private theorem complementary_oriented (first last : Point Rational)
    (oriented : 0 < positionDeterminant first last) (index : Fin 4) :
    0 < positionDeterminant (complementaryRay first last index)
      (complementaryRay first last (cyclicSuccessor (by decide +kernel) index)) := by
  have second : positionDeterminant last (opposite first) = positionDeterminant first last := by
    dsimp only [positionDeterminant, opposite]
    ring1
  have fourth : positionDeterminant (opposite last) first = positionDeterminant first last := by
    dsimp only [positionDeterminant, opposite]
    ring1
  refine Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)))) index
  · exact oriented
  · exact oriented.trans_eq second.symm
  · exact oriented.trans_eq (determinant_opposite first last).symm
  · exact oriented.trans_eq fourth.symm

/-- Realize the actual oriented complementary fan with the same Gram form at its common origin. -/
private def complementaryFan (form : Gram Rational) (first last : Point Rational)
    (oriented : 0 < positionDeterminant first last) (index : Fin 4) : Sector form :=
  ofCorner (Corner.ofRays form ⟨0, 0⟩ (complementaryRay first last index)
    (complementaryRay first last (cyclicSuccessor (by decide +kernel) index))
    (complementary_oriented first last oriented index))

/-- Each realized sector retains its original incoming and outgoing vectors. -/
private theorem complementaryFan_rays (form : Gram Rational) (first last : Point Rational)
    (oriented : 0 < positionDeterminant first last) (index : Fin 4) :
    let sector := complementaryFan form first last oriented index
    sector.corner.left = complementaryRay first last index ∧
      sector.corner.right = complementaryRay first last (cyclicSuccessor (by decide +kernel) index) := by
  dsimp only [complementaryFan, ofCorner, corner]
  exact ⟨(Corner.ofRays_fields form _ _ _ _).1, (Corner.ofRays_fields form _ _ _ _).2.1⟩

/-- The first actual ray belongs to just the first of the four half-open sectors. -/
private theorem complementaryFan_cut (form : Gram Rational) (first last : Point Rational)
    (oriented : 0 < positionDeterminant first last) :
    let fan := complementaryFan form first last oriented
    (fan 0).Contains first ∧ (∀ index, (fan index).Contains first → index = 0) := by
  let fan := complementaryFan form first last oriented
  have actual (index : Fin 4) : (fan index).Contains first ↔
      0 ≤ positionDeterminant (complementaryRay first last index) first ∧
        0 < positionDeterminant first (complementaryRay first last (cyclicSuccessor (by decide +kernel) index)) := by
    unfold Contains Purelib.Geometry.Plane.Sector.Contains
    have rays := complementaryFan_rays form first last oriented index
    rewrite [rays.1, rays.2]
    exact Iff.rfl
  have diagonal : positionDeterminant first first = 0 := by unfold positionDeterminant; ring1
  have reverse : positionDeterminant last first = -positionDeterminant first last := by
    unfold positionDeterminant
    ring1
  have oppositeLast : positionDeterminant first (opposite last) = -positionDeterminant first last := by
    dsimp only [opposite, positionDeterminant]
    ring1
  have negative : -positionDeterminant first last < 0 :=
    (Arithmetic.neg_lt_neg_direct oriented).trans_eq (by decide +kernel : -(0 : Rational) = 0)
  constructor
  · apply (actual 0).mpr
    exact ⟨diagonal.symm ▸ Basic.le_refl 0, oriented⟩
  · intro index inside
    have bounds := (actual index).mp inside
    revert bounds
    refine Fin.cases (fun _ => rfl) (Fin.cases ?_ (Fin.cases ?_ (Fin.cases ?_ (fun empty => Fin.elim0 empty)))) index
    · intro paid
      have lower : 0 ≤ positionDeterminant last first := paid.1
      rewrite [reverse] at lower
      exact False.elim ((negative.trans_le lower).false)
    · intro paid
      have upper : 0 < positionDeterminant first (opposite last) := paid.2
      rewrite [oppositeLast] at upper
      exact False.elim ((upper.trans negative).false)
    · intro paid
      have upper : 0 < positionDeterminant first first := paid.2
      rewrite [diagonal] at upper
      exact False.elim upper.false

/-- The original exterior and interior readings require this floor for a common period grid. -/
def complementaryPeriodDepth (form : Gram Rational) (first last : Point Rational)
    (oriented : 0 < positionDeterminant first last)
    (canonical : Source 1) (domain : Interval.Bounds) (radius : Rational) : Nat :=
  affineFanPeriodDepth (complementaryFan form first last oriented) canonical domain (2 * radius)

/-- Pay the complement of the measured exterior turn against the original interior sector.

The exterior uses the actual incoming motion and outgoing rays. The
interior uses the outgoing ray and the opposite incoming ray. Their
checked positive determinant makes each a proper sector. Both readings
keep the same grid, complete original clock and density normalization.
-/
@[noinline] def complementaryClockCutoff (form : Gram Rational) (positive : form.Positive)
    (first last : Point Rational) (oriented : 0 < positionDeterminant first last)
    (canonical : Source 1) (domain : Interval.Bounds) (domainPositive : 0 < domain.lower)
    (unit : domain.Contains 1) (covered : domain.Contains form.determinant)
    (radius : Rational) (radiusPositive : 0 < radius) (grid : Quadrature)
    (gridFiner : complementaryPeriodDepth form first last oriented canonical domain radius ≤ grid.depth) :
    {depth : Nat // ∀ clock : Quadrature, depth ≤ clock.depth →
      Fraction.abs ((1 / 2 - form.affineCornerReading grid clock first last) -
        form.affineCornerReading grid clock last (opposite first)) ≤ radius} := by
  let sectors := complementaryFan form first last oriented
  let next : Fin 4 → Fin 4 := cyclicSuccessor (by decide +kernel)
  let cycle := cyclicBijection (count := 4) (by decide +kernel)
  have ordering : List.Perm (List.ofFn next) (List.ofFn fun index : Fin 4 => index) := by
    have retained := cycle.ofFn_perm id
    have same : List.ofFn cycle.forward = List.ofFn next := OfFn.Basic.ofFn_congr (cyclicBijection_forward _)
    change List.Perm (List.ofFn cycle.forward) (List.ofFn fun index : Fin 4 => index) at retained
    rewrite [same] at retained
    exact retained
  have adjacent (left right : Fin 4) (step : left.val + 1 = right.val) : next left = right := by
    have bounded : left.val + 1 < 4 := step.symm ▸ right.isLt
    dsimp only [next, cyclicSuccessor]
    rewrite [dite_eq_left bounded]
    exact Fin.ext step
  have joined (index : Fin 4) : (sectors (next index)).corner.left = scale 1 (sectors index).corner.right := by
    rw [(complementaryFan_rays form first last oriented (next index)).1,
      (complementaryFan_rays form first last oriented index).2, scale_one]
  have nonzero : first ≠ ⟨0, 0⟩ := by
    intro zero
    have vanish : positionDeterminant first last = 0 := by
      rewrite [zero]
      unfold positionDeterminant
      ring1
    rewrite [vanish] at oriented
    exact oriented.false
  have cut := complementaryFan_cut form first last oriented
  have doubled : 0 < 2 * radius := Arithmetic.mul_pos_direct (by decide +kernel) radiusPositive
  let cutoff := affineFanClockCutoff (count := 3) sectors positive next ordering adjacent
    (by decide +kernel) (fun _ => 1) (fun _ => by decide +kernel) joined first nonzero 0 cut.1 cut.2
    canonical domain domainPositive unit covered (2 * radius) doubled grid gridFiner
  refine ⟨cutoff.val, ?_⟩
  intro clock finer
  let read := fun index => (sectors index).affineReading grid clock
  let exterior := form.affineCornerReading grid clock first last
  let interior := form.affineCornerReading grid clock last (opposite first)
  have named (index : Fin 4) : read index = form.affineCornerReading grid clock
      (complementaryRay first last index) (complementaryRay first last (next index)) := by
    change form.affineCornerReading grid clock (sectors index).corner.left (sectors index).corner.right = _
    rewrite [(complementaryFan_rays form first last oriented index).1,
      (complementaryFan_rays form first last oriented index).2]
    rfl
  have expand : (List.ofFn read).sum = read 0 + (read 1 + (read 2 + (read 3 + 0))) := by
    rfl
  have firstRead : read 0 = exterior := named 0
  have secondRead : read 1 = interior := named 1
  have thirdRead : read 2 = exterior :=
    (named 2).trans (form.affineCornerReading_opposite grid clock first last)
  have fourthRead : read 3 = interior := by
    refine (named 3).trans ?_
    exact ((congrArg (form.affineCornerReading grid clock (opposite last)) (opposite_opposite first)).symm.trans
      (form.affineCornerReading_opposite grid clock last (opposite first)))
  have actual : (List.ofFn read).sum - 1 = -((1 / 2 - exterior - interior) * 2) := by
    rewrite [expand, firstRead, secondRead, thirdRead, fourthRead]
    calc
      _ = -(1 - exterior * 2 - interior * 2) := by ring1
      _ = -((1 / 2 : Rational) * 2 - exterior * 2 - interior * 2) :=
        congrArg (fun unit : Rational => -(unit - exterior * 2 - interior * 2)) (by decide +kernel)
      _ = _ := by ring1
  have paid := cutoff.property clock finer
  change Fraction.abs ((List.ofFn read).sum - 1) ≤ 2 * radius at paid
  rewrite [actual, Bounds.Abs.abs_neg_direct, Bounds.Abs.abs_mul_direct,
    Bounds.Abs.abs_of_nonnegative (by decide +kernel : (0 : Rational) ≤ 2), Fraction.Field.mul_comm 2 radius] at paid
  exact Arithmetic.le_of_mul_le_mul_right_direct paid (by decide +kernel)

end Purelib.Geometry.Triangles.Metric.Sector
