module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Curvature.Denominator
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Metric
import Purelib.Geometry.Plane.Metric.Curvature.Density.Period.Bounds
public import Purelib.Geometry.Plane.Metric.Curvature.Density.Period
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
public import Purelib.Approximation.Gaussian.Coherent.Additive.Sum
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Data.List.Attach
import Purelib.Data.Vector.Basic

/-! # Signed Green sources over the original rational quarter-period tags -/

public section

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs

open Purelib.Geometry.Plane.Metric
open Curvature.Expressions
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)
open Purelib.Integration.Partition renaming Interval → AuxiliaryInterval
open Purelib.Integration.Program.Gaussian.Basic (RefinementProgram)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond
open QuarterPeriod (Quadrature)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Vector.Basic (vectorOfFn vectorOfFn_apply)
open Purelib.RationalFunctions.Multivariate (RationalFunction)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data renaming Vector → VectorData

variable {strip : GraphStrip} {cuts : List Rational}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}

set_option genInjectivity false in
/-- A Green comparison of the original metric at one retained auxiliary period interval.

The signed side programs and spatial area program use the same original
metric forms at the low tag. Their reciprocal tables are selected from
the retained pulled denominator floors for this exact tag. -/
structure PeriodGreenSlice {slabs : Slabs strip cuts} (cell : slabs.Cell)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (auxiliary : AuxiliaryInterval) where
  /-- The two positive bounds for the actual pulled form denominators. -/
  lower : VectorData Rational 2
  /-- The actual pullback of this tag's original period-weighted metric forms. -/
  floors : DenominatorFloors strip (rationalPullback expressions (Density.periodConnection original auxiliary.start))
    lower
  /-- The four signed side programs in original spatial order. -/
  sides : VectorData RefinementProgram 4
  /-- The original oriented Green comparison and its two retained output caches. -/
  sources : Family.SourceComparison
    (rationalCurvaturePrograms slabs expressions (Density.periodConnection original auxiliary.start) lower floors cell)
    sides
  /-- Each retained side program admits its original signed pullback coefficient. -/
  side_admits : ∀ side, (sides.get side).Admits
    (Box.sideCoefficient (slabs.stripAt cell).box
      (rationalPullback expressions (Density.periodConnection original auxiliary.start)) side)

namespace PeriodGreenSlice

variable {slabs : Slabs strip cuts} {cell : slabs.Cell}
variable {expressions : RationalMap.Expressions strip.forward} {original : Curvature.Expressions connection}
variable {auxiliary : AuxiliaryInterval}

/-- Construct the actual tagged Green programs from the original period density and its denominator bounds. -/
def ofFloors (cell : slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (original : Curvature.Expressions connection) (auxiliary : AuxiliaryInterval) (lower : VectorData Rational 2)
    (floors : DenominatorFloors strip (rationalPullback expressions (Density.periodConnection original auxiliary.start))
      lower) : PeriodGreenSlice cell expressions original auxiliary :=
  let result := rationalFormSources slabs expressions (Density.periodConnection original auxiliary.start) lower floors
    cell
  ⟨lower, floors, result.1, result.2,
    rationalFormSources_admits slabs expressions (Density.periodConnection original auxiliary.start) lower floors cell⟩

/-- The actual spatial area program of a period slice integrates the original exterior and signed chart Jacobian. -/
theorem mapped_integrates (slice : PeriodGreenSlice cell expressions original auxiliary)
    (regular : strip.Regular) (saved : MetricAdmission strip metric) :
    let forms := Density.periodConnection original auxiliary.start
    let pulled := rationalPullback expressions forms
    let data := reciprocalData strip pulled slice.lower
    Family.Integrates (rationalCurvatureFamilies pulled data slabs cell)
      (fun tag => (Density.periodExterior original auxiliary.start).eval
        (environment (strip.forward.eval ⟨tag.re, tag.im⟩)) *
        expressions.determinant.eval (environment (⟨tag.re, tag.im⟩ : Point Rational)))
      (Family.reciprocalCurlScale data)
      (rationalCurvaturePrograms slabs expressions forms slice.lower slice.floors cell) := by
  let child := slabs.stripAt cell
  let childRegular := slabs.regularAt regular cell
  have mapDefined (tag : Canonical) (inside : child.box.Contains tag) :
      strip.forward.Defined ⟨tag.re, tag.im⟩ := by
    have domain := child.forward_defined childRegular ⟨tag.re, tag.im⟩ ⟨inside.1, inside.2.1⟩
    rw [slabs.forwardAt cell] at domain
    exact domain
  have imageMem (tag : Canonical) (inside : child.box.Contains tag) :
      strip.Contains (strip.forward.eval ⟨tag.re, tag.im⟩) := by
    have domain := slabs.contains_parent cell ((GraphStrip.chart childRegular).image_mem ⟨tag.re, tag.im⟩ inside)
    rw [slabs.forwardAt cell] at domain
    exact domain
  have formsDefined (tag : Canonical) (inside : child.box.Contains tag) (direction : Fin 2) :
      ((Density.periodConnection original auxiliary.start).get direction).Defined
        (environment (strip.forward.eval ⟨tag.re, tag.im⟩)) :=
    Density.periodConnection_defined original auxiliary.start _
      (saved.admitted _ (imageMem tag inside)) direction
  rw [Density.periodExterior_eq_forms]
  exact rationalForm_mapped_integrates slabs expressions (Density.periodConnection original auxiliary.start)
    slice.lower slice.floors cell mapDefined formsDefined

/-- The area observation scaled by the signed width of its original auxiliary interval. -/
def weightedArea (slice : PeriodGreenSlice cell expressions original auxiliary) : CoherentNamed :=
  Power.scale (⟨auxiliary.signedLength, 0⟩ : Canonical) slice.sources.area

/-- The complete oriented side observation scaled by its original auxiliary interval width. -/
def weightedSides (slice : PeriodGreenSlice cell expressions original auxiliary) : CoherentNamed :=
  Power.scale (⟨auxiliary.signedLength, 0⟩ : Canonical) slice.sources.sides

/-- The signed Green comparison is preserved under the same exact auxiliary weight. -/
def weighted_comparison (slice : PeriodGreenSlice cell expressions original auxiliary) :
    NamedEquivalent slice.weightedArea.name slice.weightedSides.name :=
  Product.Congruence.coherentMul_respects _ _ _ _ (NamedEquivalent.refl _)
    slice.sources.comparison

end PeriodGreenSlice

set_option genInjectivity false in
/-- A finite bank of original spatial Green comparisons over one retained period grid.

The tag inventory equation retains the exact order and multiplicity of the
auxiliary grid. Each row owns its original signed side and area programs. -/
structure PeriodGreen {slabs : Slabs strip cuts} (cell : slabs.Cell)
    (expressions : RationalMap.Expressions strip.forward) (original : Curvature.Expressions connection)
    (grid : Quadrature) where
  /-- The original tag intervals and their computed spatial Green comparisons. -/
  rows : List ((auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary)
  /-- The rows retain all and only the original grid cells in the original order. -/
  rows_eq : rows.map Sigma.fst = grid.cells

namespace PeriodGreen

variable {slabs : Slabs strip cuts} {cell : slabs.Cell}
variable {expressions : RationalMap.Expressions strip.forward} {original : Curvature.Expressions connection}
variable {grid : Quadrature}

/-- Read the ordered sum of the actual weighted area observations. -/
def area (bank : PeriodGreen cell expressions original grid) : CoherentNamed :=
  Sum.sumList (bank.rows.map fun row => row.2.weightedArea)

/-- Read the ordered sum of the actual weighted signed side observations. -/
def sides (bank : PeriodGreen cell expressions original grid) : CoherentNamed :=
  Sum.sumList (bank.rows.map fun row => row.2.weightedSides)

/-- Finite weighted Green sums preserve the two original row outputs and their oriented comparisons. -/
def comparison (bank : PeriodGreen cell expressions original grid) :
    NamedEquivalent bank.area.name bank.sides.name := by
  unfold area sides
  induction bank.rows with
  | nil => exact NamedEquivalent.refl _
  | cons row remaining ih =>
      exact Sum.Congruence.coherentAdd_respects _ _ _ _ row.2.weighted_comparison ih

/-- Construct the exact finite Green bank for an original quarter-period grid and chart metric.

The requested denominator data concern each original auxiliary tag's
same retained source form. The construction computes and folds each
tag's spatial programs independently. -/
def ofFloors (cell : slabs.Cell) (expressions : RationalMap.Expressions strip.forward)
    (original : Curvature.Expressions connection) (grid : Quadrature)
    (selected : ∀ auxiliary ∈ grid.cells, {lower : VectorData Rational 2 //
      DenominatorFloors strip (rationalPullback expressions (Density.periodConnection original auxiliary.start))
        lower}) :
    PeriodGreen cell expressions original grid := by
  let entry (tag : {tag // tag ∈ grid.cells}) :
      (auxiliary : AuxiliaryInterval) × PeriodGreenSlice cell expressions original auxiliary :=
    let margins := selected tag.val tag.property
    ⟨tag.val, PeriodGreenSlice.ofFloors cell expressions original tag.val margins.val margins.property⟩
  let rows := grid.cells.attach.map entry
  refine ⟨rows, ?_⟩
  have read (attached : List {tag // tag ∈ grid.cells}) :
      (attached.map entry).map Sigma.fst = attached.map Subtype.val := by
    induction attached with
    | nil => rfl
    | cons _ _ ih => exact congrArg (List.cons _) ih
  exact (read grid.cells.attach).trans (Data.List.attach_map_subtype_val grid.cells)

/-- Retain the positive pulled form floors for each original auxiliary tag.

The original prepared chart pays its two coordinate denominators. The
original metric margins supply each slice's physical coefficient floors,
and literal substitution pays the two actual pulled coefficients.
-/
@[noinline] def pulledFloors {depth : Nat} (checked : Prepared strip cuts depth)
    (expressions : RationalMap.Expressions strip.forward)
    (original : Curvature.Expressions connection) (saved : MetricAdmission strip metric) :
    ∀ time, {lower : VectorData Rational 2 //
      DenominatorFloors strip (rationalPullback expressions (Density.periodConnection original time)) lower} :=
  let chart := checked.chartDenominatorFloors
  let coefficients := Density.Period.connectionFloors original saved
  fun time =>
    let originalForms := Density.periodConnection original time
    let coefficientFloors := coefficients time
    let floor := vectorOfFn fun direction => (coefficientFloors direction).val
    rationalPullbackFloors checked.regular expressions originalForms chart.val chart.property floor
      (fun direction => by
        dsimp only [floor]
        rw [vectorOfFn_apply]
        exact (coefficientFloors direction).property.1)
      (fun point inside direction => by
        dsimp only [floor]
        rw [vectorOfFn_apply]
        exact (coefficientFloors direction).property.2 point inside)

/-- Build the spatial Green bank for every original auxiliary tag from the selected metric's admission.

Each row uses the same retained chart and metric floors as the direct
tagged Green estimate.
-/
def ofMetric {depth : Nat} (checked : Prepared strip cuts depth) (cell : checked.slabs.Cell)
    (expressions : RationalMap.Expressions strip.forward)
    (original : Curvature.Expressions connection) (grid : Quadrature)
    (saved : MetricAdmission strip metric) : PeriodGreen cell expressions original grid :=
  let selected := pulledFloors checked expressions original saved
  ofFloors cell expressions original grid fun auxiliary _ => selected auxiliary.start

end PeriodGreen

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs
