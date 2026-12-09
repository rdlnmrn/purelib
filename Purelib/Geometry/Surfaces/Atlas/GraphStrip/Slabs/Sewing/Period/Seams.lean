module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
public import Purelib.Topology.Surface.Triangulation.Incidence.Permutation
import Purelib.Algebra.Ring.Normalization
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Euler.Chain.PeriodReading
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Geodesic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Fold
import Purelib.Data.List.Map
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Rat.Sum
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Smooth seam readings on separate clocks in a checked sewn period observation -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.PeriodSamples

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Rational.Request
open Purelib.Data renaming Vector → VectorData
open Purelib.Data.List
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Field)
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
variable {identifications : layout.Identifications} {prepared : layout.Preparation identifications}
variable {inside : Point Rational → Prop} {region : Region prepared inside}
variable {metric : Field} {grid clock reverseClock : Quadrature} {spatial : Nat}
variable {samples : PeriodSamples region metric grid clock spatial}

set_option genInjectivity false in
/-- Independent observations of the opposite members of the original smooth seam pairs.

The existing whole-clock observation supplies the exterior and every first
member. The table contains only the actual opposite members on the second
clock. Its indices are the retained original internal edges.
-/
structure IndependentSeams (samples : PeriodSamples region metric grid clock spatial)
    (reverseClock : Quadrature) where
  /-- Original opposite members evaluated on the supplied second clock. -/
  reverse : VectorData Rational layout.triangulation.internalEdges.length
  /-- Each stored entry uses the exact original mate and retained quotient jet. -/
  reverse_eq : ∀ index,
    let pair := layout.incidence.property.internalCornerPair index
    let jet := samples.occurrences.atCorner pair.2
    reverse.get index = Cell.taggedReading reverseClock.cells (jet.smoothCoefficient samples.connection grid)

namespace IndependentSeams

/-- Retain only the opposite-clock readings, reusing the entire original bank when the two depths agree. -/
@[noinline] def observe (samples : PeriodSamples region metric grid clock spatial) (reverseClock : Quadrature) :
    IndependentSeams samples reverseClock :=
  let reversed := fun index => (layout.incidence.property.internalCornerPair index).2
  if same : reverseClock.depth = clock.depth then
    let read := fun index => samples.occurrenceSamples.geodesic.atCorner (reversed index)
    ⟨vectorOfFn read, fun index => by
      have cells : reverseClock.cells = clock.cells :=
        reverseClock.cells_eq.trans ((congrArg _ same).trans clock.cells_eq.symm)
      dsimp only
      rw [vectorOfFn_apply, cells]
      exact samples.occurrenceSamples.geodesic.atCorner_eq (reversed index)⟩
  else
    let read := fun index => Cell.taggedReading reverseClock.cells
      ((samples.occurrences.atCorner (reversed index)).smoothCoefficient samples.connection grid)
    ⟨vectorOfFn read, vectorOfFn_apply read⟩

/-- The signed residue of both original smooth seam observations at their own respective tags. -/
def pairResidual (saved : IndependentSeams samples reverseClock)
    (index : Fin layout.triangulation.internalEdges.length) : Rational :=
  let pair := layout.incidence.property.internalCornerPair index
  samples.occurrenceSamples.geodesic.atCorner pair.1 + saved.reverse.get index

/-- The signed residue splits into the reverse endpoint correction and the original first jet's clock discrepancy.

The checked seam's actual quotient curves reverse on the unit clock. The
forward difference retains the original first reading and uses its own
integrand on the supplied second clock.
-/
theorem pairResidual_eq (saved : IndependentSeams samples reverseClock)
    (index : Fin layout.triangulation.internalEdges.length) :
    let pair := layout.incidence.property.internalCornerPair index
    let forward := samples.occurrences.atCorner pair.1
    let read := forward.smoothCoefficient samples.connection grid
    saved.pairResidual index = (1 / 2 : Rational) ^ reverseClock.depth * (read 0 - read 1) +
      (samples.occurrenceSamples.geodesic.atCorner pair.1 - Cell.taggedReading reverseClock.cells read) := by
  let pair := layout.incidence.property.internalCornerPair index
  let first := samples.occurrences.atCorner pair.1
  let last := samples.occurrences.atCorner pair.2
  let read := first.smoothCoefficient samples.connection grid
  have mating : layout.incidence.property.mate pair.1 = some pair.2 :=
    layout.incidence.property.mate_internal_corner index false
  have reversed := prepared.geodesicReading_add_reverse_eq region.accepted mating first last
    samples.connection samples.connection grid reverseClock
  let actual := samples.occurrenceSamples.geodesic.atCorner pair.1
  let reverse := Cell.taggedReading reverseClock.cells (last.smoothCoefficient samples.connection grid)
  let refined := Cell.taggedReading reverseClock.cells read
  change refined + reverse = (1 / 2 : Rational) ^ reverseClock.depth * (read 0 - read 1) at reversed
  change actual + saved.reverse.get index = (1 / 2 : Rational) ^ reverseClock.depth * (read 0 - read 1) +
    (actual - refined)
  rw [saved.reverse_eq index, ← reversed]
  change actual + reverse = refined + reverse + (actual - refined)
  ring1

/-- Equal depths recover the original cached observation of the exact same reverse occurrence. -/
theorem reverse_eq_of_depth (saved : IndependentSeams samples reverseClock)
    (same : reverseClock.depth = clock.depth) (index : Fin layout.triangulation.internalEdges.length) :
    saved.reverse.get index =
      samples.occurrenceSamples.geodesic.atCorner (layout.incidence.property.internalCornerPair index).2 := by
  have cells : reverseClock.cells = clock.cells :=
    reverseClock.cells_eq.trans ((congrArg _ same).trans clock.cells_eq.symm)
  rw [saved.reverse_eq index, cells, samples.occurrenceSamples.geodesic.atCorner_eq]

/-- Read the same original directed occurrence, substituting the stored reverse-clock reading only at its mates. -/
def atCorner (saved : IndependentSeams samples reverseClock) (corner : Corner layout.triangulation) : Rational :=
  match layout.incidence.property.slot corner with
  | .interior index true => saved.reverse.get index
  | _ => samples.occurrenceSamples.geodesic.atCorner corner

/-- Exterior occurrences keep their exact original cached forward-clock observations. -/
theorem atCorner_boundary (saved : IndependentSeams samples reverseClock)
    (index : Fin layout.triangulation.boundary.length) :
    let corner := layout.incidence.property.boundaryCorner index
    saved.atCorner corner = samples.occurrenceSamples.geodesic.atCorner corner := by
  unfold atCorner
  dsimp only
  rw [layout.incidence.property.boundaryCorner_slot]

/-- Both clock readings of one actual seam give its retained signed residue. -/
theorem pairResidual_eq_atCorner (saved : IndependentSeams samples reverseClock)
    (index : Fin layout.triangulation.internalEdges.length) :
    let pair := layout.incidence.property.internalCornerPair index
    saved.pairResidual index = saved.atCorner pair.1 + saved.atCorner pair.2 := by
  unfold atCorner pairResidual
  dsimp only
  rw [(layout.incidence.property.internalCornerPair_slots index).1,
    (layout.incidence.property.internalCornerPair_slots index).2]

/-- Sum the independently clocked residues in the unchanged original internal edge order. -/
def seamResidual (saved : IndependentSeams samples reverseClock) : Rational :=
  (List.ofFn saved.pairResidual).sum

/-- Pay the magnitude of every original seam, even if differently signed residues cancel. -/
def seamAllowance (saved : IndependentSeams samples reverseClock) : Rational :=
  (List.ofFn fun index => Fraction.abs (saved.pairResidual index)).sum

/-- The signed total smooth correction fits the sum of the separately paid seam magnitudes. -/
theorem abs_seamResidual_le (saved : IndependentSeams samples reverseClock) :
    Fraction.abs saved.seamResidual ≤ saved.seamAllowance := by
  let indices := List.ofFn fun index : Fin layout.triangulation.internalEdges.length => index
  have bound := Rat.sum_sub_le saved.pairResidual (fun _ => 0)
    (fun index => Fraction.abs (saved.pairResidual index)) indices (fun index _ => by
      rw [Algebra.Ring.Normalization.sub_zero])
  rw [Rat.Linear.sum_zero, Algebra.Ring.Normalization.sub_zero, OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at bound
  exact bound

/-- The whole smooth fold retains the exterior and both original observations of every internal seam. -/
def rawWholeGeodesic (saved : IndependentSeams samples reverseClock) : Rational :=
  samples.rawGeodesic + saved.seamResidual

/-- The mixed-clock whole is the face-ordered sum of the same original directed occurrences. -/
theorem rawWholeGeodesic_eq_faceOccurrences (saved : IndependentSeams samples reverseClock) :
    saved.rawWholeGeodesic = ((Corner.faceBlocks layout.triangulation).map saved.atCorner).sum := by
  let incidence := layout.incidence.property
  have order := Rat.Linear.sum_permutation saved.atCorner incidence.corner_occurrence_permutation
  rw [Map.map_append, Fold.sum_append Fraction.Field.zero_add Fraction.Field.add_assoc, Rat.Linear.flatMap_sum,
    incidence.boundaryCorners_original, OfFn.Basic.map_ofFn,
    incidence.internalCornerPairs_original, OfFn.Basic.map_ofFn] at order
  have exterior : (List.ofFn fun index => saved.atCorner (incidence.boundaryCorner index)).sum =
      samples.rawGeodesic := by
    rw [samples.rawGeodesic_eq_exterior]
    unfold EdgeSamples.exterior
    rw [incidence.boundaryCorners_original, OfFn.Basic.map_ofFn]
    exact congrArg List.sum (OfFn.Basic.ofFn_congr saved.atCorner_boundary)
  have pairs : (List.ofFn fun index =>
      ([(incidence.internalCornerPair index).1, (incidence.internalCornerPair index).2].map saved.atCorner).sum).sum =
        saved.seamResidual := by
    apply congrArg List.sum
    apply OfFn.Basic.ofFn_congr
    intro index
    rw [saved.pairResidual_eq_atCorner index]
    change saved.atCorner (incidence.internalCornerPair index).1 +
      (saved.atCorner (incidence.internalCornerPair index).2 + 0) = _
    ring1
  change _ = (List.ofFn fun index => saved.atCorner (incidence.boundaryCorner index)).sum +
    (List.ofFn fun index =>
      ([(incidence.internalCornerPair index).1, (incidence.internalCornerPair index).2].map saved.atCorner).sum).sum
    at order
  rw [exterior, pairs] at order
  exact order.symm

/-- With equal depths the whole reading is exactly the original common-clock face-ordered sum. -/
theorem rawWholeGeodesic_eq_of_depth (saved : IndependentSeams samples reverseClock)
    (same : reverseClock.depth = clock.depth) :
    saved.rawWholeGeodesic = samples.occurrenceSamples.geodesic.whole := by
  unfold rawWholeGeodesic seamResidual
  rw [samples.rawGeodesic_eq_exterior, samples.occurrenceSamples.geodesic.whole_eq_exterior_add_pairs,
    layout.incidence.property.internalCornerPairs_original, OfFn.Basic.map_ofFn]
  apply congrArg (samples.occurrenceSamples.geodesic.exterior + ·)
  apply congrArg List.sum
  exact OfFn.Basic.ofFn_congr (fun i => congrArg
    (samples.occurrenceSamples.geodesic.atCorner (layout.incidence.property.internalCornerPair i).1 + ·)
    (saved.reverse_eq_of_depth same i))

/-- The original Green comparison is independent of the two smooth seam clocks. -/
def greenResidual (_saved : IndependentSeams samples reverseClock) : Rational :=
  Fraction.abs (samples.rawCurvature + samples.rawConnection)

/-- The original exterior winding error and all independently clocked smooth seam errors share this allowance. -/
def windingAllowance (saved : IndependentSeams samples reverseClock) : Rational :=
  Fraction.abs (samples.rawAngular + samples.rawCorners -
    (layout.triangulation.eulerCharacteristic : Rational) * samples.divisorCache.value) + saved.seamAllowance

/-- The squared Euler error of the whole smooth measurement before removing its paid internal smooth terms. -/
def residualSq (saved : IndependentSeams samples reverseClock) : Rational :=
  ((samples.rawCurvature + saved.rawWholeGeodesic + samples.rawCorners) / samples.divisorCache.value -
    (layout.triangulation.eulerCharacteristic : Rational)) ^ 2

/-- Both exterior and whole readings pay the original request from the same independently clocked seam observations. -/
theorem paid (saved : IndependentSeams samples reverseClock) (request : Observation.Request)
    (green : saved.greenResidual ≤ Square.pairTarget 4 1 request.targetSq)
    (winding : saved.windingAllowance ≤ Square.pairTarget 4 1 request.targetSq) :
    samples.residualSq < request.targetSq ∧ saved.residualSq < request.targetSq := by
  let expected := (layout.triangulation.eulerCharacteristic : Rational) * samples.divisorCache.value
  let exterior := samples.rawAngular + samples.rawCorners - expected
  have seamNonnegative : 0 ≤ saved.seamAllowance :=
    (Arithmetic.abs_nonneg_direct saved.seamResidual).trans saved.abs_seamResidual_le
  have exteriorBound : Fraction.abs exterior ≤ saved.windingAllowance := by
    change _ ≤ Fraction.abs exterior + saved.seamAllowance
    exact (show Fraction.abs exterior = Fraction.abs exterior + 0 by ring1).trans_le
      (Arithmetic.add_le_add_direct (Basic.le_refl _) seamNonnegative)
  have readback : saved.rawWholeGeodesic = (samples.rawAngular + saved.seamResidual) + samples.rawConnection := by
    rw [samples.rawAngular_eq]
    unfold rawWholeGeodesic
    ring1
  have wholeBound : Fraction.abs ((samples.rawAngular + saved.seamResidual) + samples.rawCorners - expected) ≤
      saved.windingAllowance := by
    rw [show (samples.rawAngular + saved.seamResidual) + samples.rawCorners - expected =
      exterior + saved.seamResidual by dsimp only [exterior]; ring1]
    exact (abs_add_le_direct _ _).trans
      (Arithmetic.add_le_add_direct (Basic.le_refl _) saved.abs_seamResidual_le)
  refine ⟨samples.paid request green (exteriorBound.trans winding), ?_⟩
  exact paidPeriodEuler samples.rawCurvature saved.rawWholeGeodesic samples.rawCorners
    (samples.rawAngular + saved.seamResidual) samples.rawConnection samples.divisorCache.value
    layout.triangulation.eulerCharacteristic 4 request.targetSq (by decide +kernel)
    (grid.four_le_fullTurnDenominator.trans_eq samples.divisorCache.eq.symm) request.positive readback green
    (wholeBound.trans winding)

end IndependentSeams

set_option genInjectivity false in
/-- Exact payment or the actual inconclusive finite comparison of the two original smooth seam clocks. -/
inductive IndependentSeamOutcome (samples : PeriodSamples region metric grid clock spatial)
    (reverseClock : Quadrature) (request : Observation.Request) where
  /-- Both original signed observations pay after charging every internal smooth seam residual. -/
  | paid (saved : IndependentSeams samples reverseClock)
      (green : saved.greenResidual ≤ Square.pairTarget 4 1 request.targetSq)
      (winding : saved.windingAllowance ≤ Square.pairTarget 4 1 request.targetSq)
  /-- Keep all original observations, both tested allowances and the exact failed comparison. -/
  | inconclusive (saved : IndependentSeams samples reverseClock)
      (green : Decidable (saved.greenResidual ≤ Square.pairTarget 4 1 request.targetSq))
      (winding : Decidable (saved.windingAllowance ≤ Square.pairTarget 4 1 request.targetSq))
      (unpaid : ¬ (saved.greenResidual ≤ Square.pairTarget 4 1 request.targetSq ∧
        saved.windingAllowance ≤ Square.pairTarget 4 1 request.targetSq))

/-- Check a new request using the same retained independent smooth seam observations. -/
def IndependentSeams.check (saved : IndependentSeams samples reverseClock) (request : Observation.Request) :
    IndependentSeamOutcome samples reverseClock request :=
  let radius := Square.pairTarget 4 1 request.targetSq
  let green : Decidable (saved.greenResidual ≤ radius) := inferInstance
  let winding : Decidable (saved.windingAllowance ≤ radius) := inferInstance
  match green, winding with
  | .isTrue first, .isTrue last => .paid saved first last
  | .isFalse refutes, _ => .inconclusive saved green winding (fun payment => refutes payment.1)
  | _, .isFalse refutes => .inconclusive saved green winding (fun payment => refutes payment.2)

/-- Check the original request using the supplied independent opposite seam clock on the prepared reading. -/
@[noinline] def tryIndependentSeams (samples : PeriodSamples region metric grid clock spatial)
    (reverseClock : Quadrature) (request : Observation.Request) : IndependentSeamOutcome samples reverseClock request :=
  (IndependentSeams.observe samples reverseClock).check request

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.PeriodSamples

end
