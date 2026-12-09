module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Arc.Sewn
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Cap.Sewn
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Variation
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Topology.Sewing
public import Purelib.Geometry.Plane.Metric.Turning.Period.Budget
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Preparation
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Metric
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Winding.Calibration
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Preparation
public import Purelib.Geometry.Surfaces.Implicit.Graph.Polynomial
-- The stored exterior normalization and the original six-slot label set are read directly.
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period
-- The actual six-slot table reduces the original directed straight indices.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Boundary.Straight.Sewn
-- Select the actual cap and arc corners from the same retained occurrence bank.
import Purelib.Geometry.Plane.Metric.Connection.Comparison
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # The original directed smooth boundary of the exact capped height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.List.OfFn.Basic (ofFn_congr_size)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic
open Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs (Sewing)
open Purelib.Geometry.Surfaces.Implicit.Graph (polynomialConnection polynomialMetric polynomialMetric_admitted)
open Purelib.Integration.Partition renaming Interval → Clock
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)
variable (proper : (1 / 2 : Rational) < saved.lower.interval.lower)
variable {grid clock : Quadrature} {spatial : Nat}

/-- Both retained connections read the induced metric's original first partials at the same point. -/
private theorem originalCovariantTurning
    {partials : Field.Expressions (polynomialMetric height)}
    (connection : Connection.Expressions (polynomialMetric height) partials)
    (point velocity second : Point Rational) :
    covariantTurningExpression connection point velocity velocity second =
      covariantTurningExpression (polynomialConnection height) point velocity velocity second := by
  let metric := polynomialMetric height
  let admitted := polynomialMetric_admitted height point
  let left := Field.Differential.ofPoint partials point admitted
  let right := Field.Differential.ofPoint (Field.Expressions.ofMetric metric) point admitted
  let before := Connection.ofDifferential left
  let after := Connection.ofDifferential right
  rw [covariantTurningExpression_eq (data := left) connection rfl before,
    covariantTurningExpression_eq (data := right) (polynomialConnection height) rfl after]
  dsimp only [covariantTurning]
  rw [before.covariantDerivative_eq_of_first after (left.form_eq.trans right.form_eq.symm)
    (fun axis => (left.first_original axis).trans (right.first_original axis).symm),
    left.form_eq, right.form_eq]

/-- Each exterior slot keeps its cached original jet and the original induced coefficient. -/
private theorem storedSmooth_eq
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (slot : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length) :
    let corner := (saved.sewnDiskLayout proper).incidence.property.boundaryCorner slot
    let jet := samples.occurrences.atCorner corner
    samples.exterior.smooth.get slot = Clock.taggedReading clock.cells
      (jet.smoothCoefficient (polynomialConnection height) grid) := by
  dsimp only
  rw [samples.exterior_eq, Sewing.GeodesicSamples.exteriorSamples_smooth, Sewing.EdgeSamples.boundaryValues_get,
    Sewing.EdgeSamples.atCorner_eq]
  apply Clock.taggedReading_congr
  intro cell _
  dsimp only [Sewing.EdgeJet.smoothCoefficient, weightedTurningCoefficient]
  rw [originalCovariantTurning]

/-- The exterior word consists of the four actual straight slots, the cap, and the original curved edge. -/
private theorem exteriorSlots (sample : Fin (saved.sewnDiskLayout proper).triangulation.boundary.length → Rational) :
    List.ofFn sample = [sample (StraightSide.bottomLeft.slot saved proper), sample (StraightSide.top.slot saved proper),
      sample (StraightSide.left.slot saved proper), sample (StraightSide.bottomRight.slot saved proper),
      sample (saved.sewnDiskCapSlot proper), sample (saved.sewnDiskArcSlot proper)] := by
  let size := saved.sewnDiskBoundary_size proper
  let values (index : Fin 6) := sample ⟨index.val, size.symm ▸ index.isLt⟩
  exact (ofFn_congr_size size sample values
    (fun left right same => congrArg sample (Fin.ext same))).trans (by rfl)

attribute [local irreducible] Slab.sewnDiskLayout in
/-- The native period smooth sum reads the exact original cap, arc, and inherited straight boundary.

The cap and left edge are geodesic. The clockwise top traversal keeps its
old sign. The bottom pieces preserve their actual original extents and
native tags on both sides of the sewing seam.
-/
public theorem periodGeodesic_eq
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial) :
    samples.geodesic =
      readHorizontal grid 1 0 StraightSide.bottomLeftSpan clock.depth +
      readHorizontal grid 1 0 (StraightSide.bottomRightSpan saved) clock.depth +
      saved.readArc grid clock.depth + readHorizontal grid (-1) 1 topSpan clock.depth := by
  let slot := fun side : StraightSide => side.slot saved proper
  let jet := fun side : StraightSide => samples.occurrences.atCorner (side.corner saved proper)
  let arc := samples.occurrences.atCorner (saved.sewnDiskArcCorner proper)
  let cap := samples.occurrences.atCorner (saved.sewnDiskCapCorner proper)
  let divisor := grid.fullTurnDenominator
  have identity (side : StraightSide) :
      samples.exterior.smooth.get (slot side) =
        Clock.taggedReading clock.cells ((jet side).smoothCoefficient (polynomialConnection height) grid) :=
    saved.storedSmooth_eq proper samples (slot side)
  have arcIdentity : samples.exterior.smooth.get (saved.sewnDiskArcSlot proper) =
      Clock.taggedReading clock.cells (arc.smoothCoefficient (polynomialConnection height) grid) :=
    saved.storedSmooth_eq proper samples (saved.sewnDiskArcSlot proper)
  have capIdentity : samples.exterior.smooth.get (saved.sewnDiskCapSlot proper) =
      Clock.taggedReading clock.cells (cap.smoothCoefficient (polynomialConnection height) grid) :=
    saved.storedSmooth_eq proper samples (saved.sewnDiskCapSlot proper)
  have first := StraightSide.bottomLeft_read saved proper (jet .bottomLeft) grid clock
  have last := StraightSide.bottomRight_read saved proper (jet .bottomRight) grid clock
  have upper := StraightSide.top_read saved proper (jet .top) grid clock
  have curve := saved.sewnDiskArc_read proper arc grid clock
  have left := StraightSide.left_read_zero saved proper (jet .left) grid clock
  have vertical := saved.sewnDiskCap_read_zero proper cap grid clock
  unfold Sewing.PeriodSamples.geodesic
  rw [samples.rawGeodesic_eq, samples.divisorCache.eq, saved.exteriorSlots proper]
  change (samples.exterior.smooth.get (slot .bottomLeft) +
    (samples.exterior.smooth.get (slot .top) + (samples.exterior.smooth.get (slot .left) +
      (samples.exterior.smooth.get (slot .bottomRight) +
        (samples.exterior.smooth.get (saved.sewnDiskCapSlot proper) +
          (samples.exterior.smooth.get (saved.sewnDiskArcSlot proper) + 0)))))) / divisor = _
  rw [identity .bottomLeft, identity .top, identity .left, identity .bottomRight, arcIdentity, capIdentity,
    left, vertical, ← first, ← last, ← curve, ← upper]
  simp only [-eq_self, -iff_self, Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- Comparing the retained actual smooth boundary with the whole bottom clock pays only the bottom retagging.

The original top and directed level arc use their common native depth.
Both original readings keep all their own bottom tags; only overlapping
bottom cells enter the explicit secant bound.
-/
public theorem periodGeodesic_sub_le
    (samples : Sewing.PeriodSamples (saved.sewnDiskRegion proper) (polynomialMetric height) grid clock spatial)
    (wholeBottomDepth : Nat) :
    Fraction.abs (samples.geodesic - (readHorizontal grid 1 0 saved.bottomSpan wholeBottomDepth +
      saved.readArc grid clock.depth + readHorizontal grid (-1) 1 topSpan clock.depth)) ≤
        saved.bottomSpan.width * (bottomReadingSlope *
          (saved.bottomSpan.width * ((1 / 2 : Rational) ^ wholeBottomDepth + (1 / 2 : Rational) ^ clock.depth))) := by
  have paid := saved.bottomReading_split_le grid wholeBottomDepth clock.depth clock.depth
  rw [Basic.max_eq_left le_rfl] at paid
  rw [saved.periodGeodesic_eq proper samples]
  refine (le_of_eq (congrArg Fraction.abs ?_)).trans paid
  ring1

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
