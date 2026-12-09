module

public import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.Normalization
import Purelib.Curves.Superelliptic.Infinity.Coordinates
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Curves.Superelliptic.Branches.MeshCoords
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.LinearAlgebra.Gaussian.Energy
import Purelib.Riemann.Branches.ClearSheetContinuation
import Purelib.Curves.Superelliptic.Infinity.BoundaryPoint.UnitPowers
import Purelib.Curves.Superelliptic.Infinity.Sampling
import Purelib.Curves.Superelliptic.Infinity.Parameters.Radius
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Cast
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Component agreement across paid point observations

Two supplied point caches use their original scalar movements and
normalization requests to identify the same retained component.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
namespace BoundaryGrid

open OuterRadius
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open OuterRadius.ReciprocalInputs
open Purelib
open Purelib.Data
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Curves.Superelliptic.Branches (Neighborhoods)
open Purelib.Curves.Superelliptic.Branches.Neighborhoods
open BranchGrid.PuncturedFaces.CellMeshes.Refinement.Exteriors (Occurrence)
open Purelib.Riemann.Branches.ClearSheetContinuation (Subdivision)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Data.Gaussian.Norm.Basic (normSq_nonneg)
open Purelib.Data.Rat
open Fraction.Order

section PointSetup

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}

/-- Three paid displacements between actual readings exclude distinct retained component sources.

Both unit readings belong to their own original component boxes. The
two independently paid normalization errors and intervening spatial
movement fit strictly within the same saved isolation's positive gap.
-/
private theorem component_eq_of_paid_readings
    (powers : LeadingPowers charts) {first last : Fin prepared.components.components.length}
    (firstUnit firstNormalized lastNormalized lastUnit : Canonical)
    (firstInside : LeadingPowers.Contains powers first firstUnit)
    (lastInside : LeadingPowers.Contains powers last lastUnit)
    (firstClose : normSq (firstUnit - firstNormalized) ≤
      powers.frame.isolation.separationGap / 64)
    (movement : normSq (firstNormalized - lastNormalized) ≤
      powers.frame.isolation.separationGap / 64)
    (lastClose : normSq (lastNormalized - lastUnit) ≤
      powers.frame.isolation.separationGap / 64) : first = last := by
  by_cases same : first = last
  · exact same
  · let gap := powers.frame.isolation.separationGap
    have positive : 0 < gap := powers.frame.isolation.separationGap_positive
    have close := Gaussian.Norm.Bounds.normSq_sub_le_weighted_sum
      firstUnit firstNormalized lastNormalized lastUnit (gap / 64) (gap / 64) (gap / 64)
      firstClose movement lastClose
    have scalar : 2 * (gap / 64 + 2 * (gap / 64 + gap / 64)) = gap * (10 / 64) := by
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1
    have fraction : (10 / 64 : Rational) < 1 := by
      change (((10 : Nat) : Rational) / ((64 : Nat) : Rational)) <
        ((1 : Nat) : Rational)
      simp only [Fraction.Cast.natCast_eq_fromInt]
      decide
    have upper : normSq (firstUnit - lastUnit) < gap :=
      (close.trans_eq scalar).trans_lt
        ((Arithmetic.mul_lt_mul_of_pos_left_direct positive fraction).trans_eq
          (Fraction.Field.mul_one_direct gap))
    have ownersDifferent : powers.owner first ≠ powers.owner last := by
      intro equal
      exact same (powers.owner_injective equal)
    have lower := powers.frame.track_distance_lower ownersDifferent firstInside lastInside
    exact False.elim ((_root_.lt_irrefl gap) (lower.trans_lt upper))

end PointSetup

namespace ComponentPoint

variable {sheets : Nat} (curve : Curve sheets) (prepared : RootProducts curve)
  (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {neighborhoods : Neighborhoods curve} {higher : 1 < curve.polynomial.natDegree} {movementStart : Nat}
  (saved : BoundaryGrid retained neighborhoods higher movementStart)

/-- Two retained Point programs obey their original paid scalar movement bound.

The same signed samples and program readbacks supply the two actual raw
readings at a supplied paid scalar distance. Only their raw stages enter;
unit comparisons and output-payment owners do not occur in this claim.
-/
private theorem program_movement_lt
    (powers : LeadingPowers charts)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {firstTime lastTime : Subdivision.Endpoint} {firstRequested lastRequested : Nat}
    (first : ComponentPoint saved payment source coordinates sheet firstRequested firstTime)
    (last : ComponentPoint saved payment source coordinates sheet lastRequested lastTime)
    (spatial : (firstTime.parameter - lastTime.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage)
    (firstRaw lastRaw : Nat)
    (firstLater : sampling.stage ≤ firstRaw) (lastLater : sampling.stage ≤ lastRaw) :
    normSq (first.program.sample firstRaw - last.program.sample lastRaw) < sampling.gap.val / 64 := by
  have firstProgramRead := first.program_sample firstRaw
  have lastProgramRead := last.program_sample lastRaw
  have originalMovement := sampling.movement_lt
    (inside := firstTime.inside) (otherInside := lastTime.inside)
    first.readings last.readings (depthLater := Nat.le_refl sampling.stage) spatial firstLater lastLater
  have displacementRead := congrArg normSq
    (congrArg₂ (fun first last : Canonical => first - last) firstProgramRead lastProgramRead)
  exact displacementRead.trans_lt originalMovement

/-- Two saved signed points within the paid spatial allowance have the same original component key.

Both point caches and both finite normalization comparisons remain
independent values. Their original unit-box memberships, actual signed
source displacement and two comparison payments fit inside the retained
isolation gap at their own raw and unit indices.
-/
theorem component_eq_of_span
    (powers : LeadingPowers charts)
    {additional : Option (List Rational)}
    (movement : PowerPayments powers movementStart)
    (payment : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {firstTime lastTime : Subdivision.Endpoint} {firstRequested lastRequested : Nat}
    (first : ComponentPoint saved payment source coordinates sheet firstRequested firstTime)
    (last : ComponentPoint saved payment source coordinates sheet lastRequested lastTime)
    (spatial : (firstTime.parameter - lastTime.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage)
    (firstComparison : NormalizationComparison sampling movement first)
    (lastComparison : NormalizationComparison sampling movement last) :
    first.component = last.component := by
  let target := sampling.gap.val / 64
  let firstRaw := NormalizationComparison.leftIndex firstComparison
  let lastRaw := NormalizationComparison.leftIndex lastComparison
  let firstUnit := NormalizationComparison.rightIndex firstComparison
  let lastUnit := NormalizationComparison.rightIndex lastComparison
  have firstInside : LeadingPowers.Contains powers first.component (first.unitPower.sample firstUnit) :=
    unit_power_inside (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      saved (powers := powers) (additional := additional) movement payment
      first firstUnit (NormalizationComparison.outputPaid firstComparison)
  have lastInside : LeadingPowers.Contains powers last.component (last.unitPower.sample lastUnit) :=
    unit_power_inside (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      saved (powers := powers) (additional := additional) movement payment
      last lastUnit (NormalizationComparison.outputPaid lastComparison)
  have spatialClose : normSq (first.program.sample firstRaw - last.program.sample lastRaw) < target :=
    program_movement_lt curve prepared charts saved powers payment sampling first last spatial
      firstRaw lastRaw (NormalizationComparison.left_ge firstComparison)
      (NormalizationComparison.left_ge lastComparison)
  have firstClose := NormalizationComparison.close firstComparison
    (Nat.le_refl firstRaw) (Nat.le_refl firstUnit)
  have lastClose := NormalizationComparison.close lastComparison
    (Nat.le_refl lastRaw) (Nat.le_refl lastUnit)
  have firstReverse : normSq (first.unitPower.sample firstUnit - first.program.sample firstRaw) < target :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt firstClose
  have gapRead : target = powers.frame.isolation.separationGap / 64 :=
    congrArg (fun gap : Rational => gap / 64) sampling.gap.property.1
  exact component_eq_of_paid_readings powers (first := first.component) (last := last.component)
    (first.unitPower.sample firstUnit) (first.program.sample firstRaw)
    (last.program.sample lastRaw) (last.unitPower.sample lastUnit) firstInside lastInside
    (firstReverse.le.trans_eq gapRead) (spatialClose.le.trans_eq gapRead) (lastClose.le.trans_eq gapRead)

/-- Two saved signed points on one paid subdivision edge have the same original component key.

Both point caches and both finite normalization comparisons remain
independent values. Their original unit-box memberships, actual signed
source displacement and two comparison payments fit inside the retained
isolation gap at their own raw and unit indices.
-/
theorem component_eq
    (powers : LeadingPowers charts)
    {additional : Option (List Rational)}
    (movement : PowerPayments powers movementStart)
    (payment : OuterRadius retained (some (combinedWidths movement.widths.val additional)))
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    (sampling : ComponentSampling saved powers source coordinates sheet initial) (step : sampling.Step)
    {firstRequested lastRequested : Nat}
    (first : ComponentPoint saved payment source coordinates sheet firstRequested step.val.left)
    (last : ComponentPoint saved payment source coordinates sheet lastRequested step.val.right)
    (firstComparison : NormalizationComparison sampling movement first)
    (lastComparison : NormalizationComparison sampling movement last) :
    first.component = last.component :=
  component_eq_of_span curve prepared charts saved powers movement payment sampling first last
    (sampling.step_displacement step).le firstComparison lastComparison

/-- Two saved reciprocal points within the paid spatial allowance keep their actual original component key.

Both point caches and both finite normalization comparisons remain
independent values. Their original unit-box memberships, actual signed
source displacement and two comparison payments fit inside the retained
isolation gap at their own raw and unit indices.
-/
theorem component_eq_original_of_span
    (one : curve.infinityBasePower = 1)
    (powers : LeadingPowers charts) (powers_eq : powers = LeadingPowers.ofRootProducts prepared charts one)
    (movement : PowerPayments powers movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    (sampling : ComponentSampling saved powers source coordinates sheet initial)
    {firstTime lastTime : Subdivision.Endpoint} {firstRequested lastRequested : Nat}
    (first : ComponentPoint saved payment source coordinates sheet firstRequested firstTime)
    (last : ComponentPoint saved payment source coordinates sheet lastRequested lastTime)
    (spatial : (firstTime.parameter - lastTime.parameter) ^ 2 ≤ quarterRadius 1 sampling.stage)
    (firstComparison : NormalizationComparison sampling movement first)
    (lastComparison : NormalizationComparison sampling movement last) :
    first.component = last.component := by
  let target := sampling.gap.val / 64
  let firstRaw := NormalizationComparison.leftIndex firstComparison
  let lastRaw := NormalizationComparison.leftIndex lastComparison
  let firstUnit := NormalizationComparison.rightIndex firstComparison
  let lastUnit := NormalizationComparison.rightIndex lastComparison
  have firstInside : LeadingPowers.Contains powers first.component (first.unitPower.sample firstUnit) :=
    unit_power_inside_original (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      saved one powers powers_eq payment first firstUnit
  have lastInside : LeadingPowers.Contains powers last.component (last.unitPower.sample lastUnit) :=
    unit_power_inside_original (sheets := sheets) curve prepared charts
      (coefficients := coefficients) (rows := rows) (start := start) (retained := retained)
      (neighborhoods := neighborhoods) (higher := higher) (movementStart := movementStart)
      saved one powers powers_eq payment last lastUnit
  have spatialClose : normSq (first.program.sample firstRaw - last.program.sample lastRaw) < target :=
    program_movement_lt curve prepared charts saved powers payment sampling first last spatial
      firstRaw lastRaw (NormalizationComparison.left_ge firstComparison)
      (NormalizationComparison.left_ge lastComparison)
  have firstClose := NormalizationComparison.close firstComparison
    (Nat.le_refl firstRaw) (Nat.le_refl firstUnit)
  have lastClose := NormalizationComparison.close lastComparison
    (Nat.le_refl lastRaw) (Nat.le_refl lastUnit)
  have firstReverse : normSq (first.unitPower.sample firstUnit - first.program.sample firstRaw) < target :=
    (Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_lt firstClose
  have gapRead : target = powers.frame.isolation.separationGap / 64 :=
    congrArg (fun gap : Rational => gap / 64) sampling.gap.property.1
  exact component_eq_of_paid_readings powers (first := first.component) (last := last.component)
    (first.unitPower.sample firstUnit) (first.program.sample firstRaw)
    (last.program.sample lastRaw) (last.unitPower.sample lastUnit) firstInside lastInside
    (firstReverse.le.trans_eq gapRead) (spatialClose.le.trans_eq gapRead) (lastClose.le.trans_eq gapRead)

/-- Two saved reciprocal points on one paid subdivision edge keep their actual original component key.

Both point caches and both finite normalization comparisons remain
independent values. Their original unit-box memberships, actual signed
source displacement and two comparison payments fit inside the retained
isolation gap at their own raw and unit indices.
-/
theorem component_eq_original
    (one : curve.infinityBasePower = 1)
    (powers : LeadingPowers charts) (powers_eq : powers = LeadingPowers.ofRootProducts prepared charts one)
    (movement : PowerPayments powers movementStart)
    {extra : Option (List Rational)} (payment : OuterRadius retained extra)
    {source : Fin saved.sources.positions.length}
    {coordinates : Occurrence.Coordinates (saved.occurrences.get source)} {sheet : Fin sheets} {initial : Nat}
    (sampling : ComponentSampling saved powers source coordinates sheet initial) (step : sampling.Step)
    {firstRequested lastRequested : Nat}
    (first : ComponentPoint saved payment source coordinates sheet firstRequested step.val.left)
    (last : ComponentPoint saved payment source coordinates sheet lastRequested step.val.right)
    (firstComparison : NormalizationComparison sampling movement first)
    (lastComparison : NormalizationComparison sampling movement last) :
    first.component = last.component :=
  component_eq_original_of_span curve prepared charts saved one powers powers_eq movement payment sampling first last
    (sampling.step_displacement step).le firstComparison lastComparison

end ComponentPoint

end BoundaryGrid
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
