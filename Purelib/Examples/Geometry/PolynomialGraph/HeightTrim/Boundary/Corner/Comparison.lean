module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner.Rays
import Purelib.Geometry.Plane.Metric.Turning.ProjectiveClock.Bounds
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Comparison
-- The signed total follows the existing exact slot numbering and exterior word.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Corner.Sewn
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
-- The original signed corner sum reduces the legacy clock readings.
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Payment
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Clock
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Sum
import Purelib.Data.List.Rat.Linear
import Purelib.Tactic.Ring

/-! # Comparing the actual retained corner clocks with the original capped trim corners -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List
open Purelib.Data.List.OfFn.Basic (ofFn_congr_size map_ofFn)
open Purelib.Data.List.Rat.Linear (sum_mul_right)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Metric.Gram.CornerClock
  (rayReadingAllowance affineCornerReading_sub_le_allowance normalizedCoefficient normalizedCoefficient_collinear)
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialMetric polynomialMetric_admitted)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)
variable {grid clock : Quadrature} {spatial : Nat}

attribute [local irreducible] sewnDiskLayout

/-- The old induced form at the exact original capped corner vertex. -/
public def sewnDiskCornerForm (index : Fin 6) : Gram Rational :=
  (polynomialMetric height).formAt (saved.sewnDiskPoints (sewnDiskSlotEdge index).finish)

/-- The actual original graph metric is positive at each retained corner. -/
public theorem sewnDiskCornerForm_positive (index : Fin 6) : (saved.sewnDiskCornerForm index).Positive :=
  (polynomialMetric_admitted height (saved.sewnDiskPoints (sewnDiskSlotEdge index).finish)).2

/-- The original normalized rays retain their old independently supplied corner clocks. -/
public def sewnDiskReferenceCorner (grid rationalClock lowerClock upperClock : Quadrature)
    (index : Fin 6) : Rational :=
  let readingClock := if index = 3 then lowerClock else if index = 4 then upperClock else rationalClock
  (saved.sewnDiskCornerForm index).affineCornerReading grid readingClock
    (saved.sewnDiskReferenceRay index 1) (saved.sewnDiskReferenceRay (sewnDiskNext index) 0)

/-- The actual positive ray lengths pay the two independent corner clock discretizations. -/
public def sewnDiskCornerAllowance (grid clock rationalClock lowerClock upperClock : Quadrature)
    (index : Fin 6) : Rational :=
  let readingClock := if index = 3 then lowerClock else if index = 4 then upperClock else rationalClock
  rayReadingAllowance (saved.sewnDiskCornerForm index) grid clock readingClock
    (saved.sewnDiskReferenceRay index 1) (saved.sewnDiskReferenceRay (sewnDiskNext index) 0)
    (saved.sewnDiskRayScale index 1) (saved.sewnDiskRayScale (sewnDiskNext index) 0)
    (saved.sewnDiskCornerForm_positive index)

/-- Each retained signed native corner uses its own exact physical vertex and actual incoming and outgoing jets. -/
public theorem periodCornerAt_eq
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (index : Fin 6) :
    let first := saved.sewnDiskReferenceRay index 1
    let last := saved.sewnDiskReferenceRay (sewnDiskNext index) 0
    let initial := saved.sewnDiskRayScale index 1
    let terminal := saved.sewnDiskRayScale (sewnDiskNext index) 0
    samples.exterior.corners.get (saved.sewnDiskSlot proper index) / samples.divisorCache.value =
      (saved.sewnDiskCornerForm index).affineCornerReading grid clock
        ⟨initial * first.x, initial * first.y⟩ ⟨terminal * last.x, terminal * last.y⟩ := by
  dsimp only
  let slot := saved.sewnDiskSlot proper index
  have corner := saved.sewnDiskSlot_cornerPoint proper samples.jetsCache.value index
  have rays := saved.sewnDiskCornerRays_eq proper samples.jetsCache.value index
  dsimp only at rays
  rw [samples.exterior.corners_eq slot, samples.divisorCache.eq]
  unfold Gram.affineCornerReading
  apply congrArg (fun raw : Rational => raw / grid.fullTurnDenominator)
  apply Clock.taggedReading_congr
  intro cell _
  rw [samples.jetsCache.value.cornerCoefficient_original, rays.1, rays.2, corner]
  rfl

/-- The normalized original native corner and its fixed old ray reading pay their separate physical tag sizes. -/
public theorem periodCornerAt_sub_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (rationalClock lowerClock upperClock : Quadrature) (index : Fin 6) :
    Fraction.abs (samples.exterior.corners.get (saved.sewnDiskSlot proper index) / samples.divisorCache.value -
      saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock index) ≤
        saved.sewnDiskCornerAllowance grid clock rationalClock lowerClock upperClock index := by
  rw [saved.periodCornerAt_eq proper samples index]
  unfold sewnDiskReferenceCorner sewnDiskCornerAllowance
  exact affineCornerReading_sub_le_allowance _ _ _ _ _ _
    (saved.sewnDiskCornerForm_positive index)
    (saved.sewnDiskRayScale_positive proper index 1 le_rfl)
    (saved.sewnDiskRayScale_positive proper (sewnDiskNext index) 0 (by decide +kernel))

/-- The original normalized corner total uses each of the six actual boundary slots once. -/
private theorem periodCorners_eq_word
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial) :
    samples.corners =
      ((List.ofFn fun index : Fin 6 => index).map (fun index =>
        samples.exterior.corners.get (saved.sewnDiskSlot proper index) / samples.divisorCache.value)).sum := by
  let observed := samples.exterior.corners.get
  let labels : List (Fin 6) := List.ofFn fun index => index
  let val (index : Fin 6) := observed (saved.sewnDiskSlot proper index)
  have order := ofFn_congr_size (saved.sewnDiskBoundary_size proper) observed val
    (fun original target same => congrArg observed (Fin.ext same))
  rw [samples.corners_eq, order]
  have bank : List.ofFn val = labels.map val := map_ofFn.symm
  rw [bank, Fraction.Field.div_eq_mul_inv_direct, ← sum_mul_right]
  rfl

/-- The actual native signed corner sum differs from the old projective-ray sum by the sum of its six payments. -/
public theorem periodCorners_sub_word_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (rationalClock lowerClock upperClock : Quadrature) :
    let labels : List (Fin 6) := List.ofFn fun index => index
    Fraction.abs (samples.corners -
      (labels.map (saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock)).sum) ≤
        (labels.map (saved.sewnDiskCornerAllowance grid clock rationalClock lowerClock upperClock)).sum := by
  dsimp only
  rw [saved.periodCorners_eq_word proper samples]
  exact Data.List.Rat.sum_sub_le _ _ _ _
    (fun index _ => saved.periodCornerAt_sub_le proper samples rationalClock lowerClock upperClock index)

/-- The added bottom seam passes through collinear right-directed rays and supplies no reference corner turn. -/
private theorem referenceCorner_seam_zero (grid rationalClock lowerClock upperClock : Quadrature) :
    saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock 0 = 0 := by
  let form := saved.sewnDiskCornerForm 0
  change form.affineCornerReading grid rationalClock bottomRay bottomRay = 0
  unfold Gram.affineCornerReading
  rw [← Clock.taggedReading_div]
  have zero : positionDeterminant bottomRay bottomRay = 0 := by decide +kernel
  change Clock.taggedReading rationalClock.cells (normalizedCoefficient form grid bottomRay bottomRay) = 0
  rw [Clock.taggedReading_congr rationalClock.cells
    (first := normalizedCoefficient form grid bottomRay bottomRay)
    (last := fun _ => 0) (fun cell _ => normalizedCoefficient_collinear form grid bottomRay bottomRay zero cell.start)]
  have masses := rationalClock.chain.taggedReading_bounds rationalClock.ordered (fun _ => (0 : Rational))
    (fun _ _ => ⟨le_rfl, le_rfl⟩)
  rw [Fraction.Field.mul_zero_direct] at masses
  exact Basic.le_antisymm _ _ masses.2 masses.1

/-- The original upper-left corner has its original incident top and left rays. -/
private theorem referenceCorner_topLeft (grid rationalClock lowerClock upperClock : Quadrature) :
    saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock 1 =
      ((polynomialMetric height).formAt ⟨0, 1⟩).affineCornerReading grid rationalClock ⟨-1, 0⟩ ⟨0, -1⟩ := by
  have place : saved.sewnDiskPoints (sewnDiskSlotEdge 1).finish = ⟨0, 1⟩ := by
    rw [show (sewnDiskSlotEdge 1).finish = 3 by decide +kernel]
    change truncationLift ⟨0, 1⟩ = _
    exact truncationLift_top (by decide +kernel)
  unfold sewnDiskReferenceCorner sewnDiskCornerForm
  rw [place]
  rfl

/-- The original lower-left corner has its original incident left and bottom rays. -/
private theorem referenceCorner_bottomLeft (grid rationalClock lowerClock upperClock : Quadrature) :
    saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock 2 =
      ((polynomialMetric height).formAt ⟨0, 0⟩).affineCornerReading grid rationalClock ⟨0, -1⟩ bottomRay := by
  have place : saved.sewnDiskPoints (sewnDiskSlotEdge 2).finish = ⟨0, 0⟩ := by
    rw [show (sewnDiskSlotEdge 2).finish = 0 by decide +kernel]
    change truncationLift ⟨0, 0⟩ = _
    exact truncationLift_bottom 0
  unfold sewnDiskReferenceCorner sewnDiskCornerForm
  rw [place]
  rfl

/-- The lower cap endpoint reads the old actual lower-cap form and rays at the retained marker. -/
private theorem referenceCorner_lowerCap (grid rationalClock lowerClock upperClock : Quadrature) :
    saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock 3 =
      Cap.lowerCorner grid lowerClock saved.lower.interval.lower := by
  have place : saved.sewnDiskPoints (sewnDiskSlotEdge 3).finish = ⟨saved.lower.interval.lower, 0⟩ := by
    rw [show (sewnDiskSlotEdge 3).finish = 2 by decide +kernel]
    change truncationLift ⟨saved.lower.interval.lower, 0⟩ = _
    exact truncationLift_bottom saved.lower.interval.lower
  unfold sewnDiskReferenceCorner sewnDiskCornerForm Cap.lowerCorner
  rw [place]
  rfl

/-- The upper cap endpoint reads the old true level-arc position and ray at the same retained marker. -/
private theorem referenceCorner_upperCap (grid rationalClock lowerClock upperClock : Quadrature) :
    saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock 4 =
      Cap.upperCorner grid upperClock saved.lower.interval.lower (saved.truncationCap 1).y := by
  let x := saved.lower.interval.lower
  let cap := saved.truncationCap 1
  have place : saved.sewnDiskPoints (sewnDiskSlotEdge 4).finish = cap := by
    rw [show (sewnDiskSlotEdge 4).finish = 5 by decide +kernel]
    rfl
  have capPoint : cap = ⟨x, cap.y⟩ := rfl
  have entry : -saved.sewnDiskArcTime 0 = x := by
    unfold sewnDiskArcTime
    dsimp only [x]
    ring1
  have outgoing : saved.sewnDiskReferenceRay (sewnDiskNext 4) 0 = levelRay cap := by
    change levelRay (levelPoint (-saved.sewnDiskArcTime 0)) = levelRay cap
    rw [entry]
    exact congrArg levelRay saved.truncationCap_finish.symm
  unfold sewnDiskReferenceCorner sewnDiskCornerForm
  rw [place, outgoing, Cap.upperCorner_eq, ← capPoint]
  rfl

/-- The rational top meet of the actual level and square sides reads the original two rays. -/
private theorem referenceCorner_topMeet (grid rationalClock lowerClock upperClock : Quadrature) :
    saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock 5 =
      ((polynomialMetric height).formAt ⟨1 / 2, 1⟩).affineCornerReading grid rationalClock
        (levelRay ⟨1 / 2, 1⟩) ⟨-1, 0⟩ := by
  have place : saved.sewnDiskPoints (sewnDiskSlotEdge 5).finish = ⟨1 / 2, 1⟩ := by
    rw [show (sewnDiskSlotEdge 5).finish = 4 by decide +kernel]
    change truncationLift ⟨1 / 2, 1⟩ = _
    exact truncationLift_top le_rfl
  have endTime : -saved.sewnDiskArcTime 1 = (1 / 2 : Rational) := by
    unfold sewnDiskArcTime sewnDiskArcSpeed
    ring1
  have incoming : saved.sewnDiskReferenceRay 5 1 = levelRay ⟨1 / 2, 1⟩ := by
    change levelRay (levelPoint (-saved.sewnDiskArcTime 1)) = _
    rw [endTime, show levelPoint (1 / 2) = ⟨1 / 2, 1⟩ by decide +kernel]
  unfold sewnDiskReferenceCorner sewnDiskCornerForm
  rw [place, incoming]
  rfl

/-- Each original corner appears once in the old rational-corner or cap-corner word. -/
public theorem sewnDiskReferenceCorner_sum (grid rationalClock lowerClock upperClock : Quadrature) :
    ((List.ofFn fun index : Fin 6 => index).map
      (saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock)).sum =
        rationalCorners grid rationalClock + saved.capCorners grid lowerClock upperClock := by
  let read := saved.sewnDiskReferenceCorner grid rationalClock lowerClock upperClock
  change read 0 + (read 1 + (read 2 + (read 3 + (read 4 + (read 5 + 0))))) = _
  dsimp only [read]
  rw [saved.referenceCorner_seam_zero, saved.referenceCorner_topLeft, saved.referenceCorner_bottomLeft,
    saved.referenceCorner_lowerCap, saved.referenceCorner_upperCap, saved.referenceCorner_topMeet]
  unfold rationalCorners rationalCornerSum capCorners
  ring1

/-- The actual retained corner total differs from the original capped reading by its six independently paid clocks. -/
public theorem periodCorners_sub_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (rationalClock lowerClock upperClock : Quadrature) :
    Fraction.abs (samples.corners -
      (rationalCorners grid rationalClock + saved.capCorners grid lowerClock upperClock)) ≤
        ((List.ofFn fun index : Fin 6 => index).map
          (saved.sewnDiskCornerAllowance grid clock rationalClock lowerClock upperClock)).sum := by
  have paid := saved.periodCorners_sub_word_le proper samples rationalClock lowerClock upperClock
  dsimp only at paid
  rw [saved.sewnDiskReferenceCorner_sum] at paid
  exact paid

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
