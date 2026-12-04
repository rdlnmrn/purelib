module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge.Cells
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Period.Geodesic
import Purelib.Geometry.Plane.Metric.Connection.Geodesic.Reversal
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.OfFn.Basic
import Purelib.Tactic.Ring

/-! # Connection readings of the original generated cell boundaries -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.ConnectionSamples

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List
open Purelib.Data.List.Rat.Linear
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Metric (Connection Field)
open Purelib.Geometry.Plane.Metric.Connection.Geodesic (weightedConnectionCoefficient_reverse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}
variable {identifications : layout.Identifications}
variable {metric : Field} {partials : Field.Expressions metric} {connection : Connection.Expressions metric partials}
variable {jets : EdgeJetBank layout} {grid clock : QuarterPeriod.Quadrature}

/-- Sum the saved connection readings over the original four directed sides of every generated cell. -/
@[expose] public def cellSides (samples : ConnectionSamples jets connection grid clock) : Rational :=
  (List.ofFn fun bank : Fin bankCount => (List.ofFn fun cell : (layout.banks bank).Cell =>
    (List.ofFn fun side => EdgeSamples.atCorner samples (layout.cellSide bank cell side)).sum).sum).sum

/-- Sum the signed endpoint differences of the original forward diagonals in their original cells. -/
@[expose] public def diagonalEndpointTotal (jets : EdgeJetBank layout)
    (connection : Connection.Expressions metric partials) (grid : QuarterPeriod.Quadrature) : Rational :=
  (List.ofFn fun bank : Fin bankCount => (List.ofFn fun cell : (layout.banks bank).Cell =>
    EdgeSamples.seamEndpointDifference jets (fun _ jet => jet.connectionCoefficient connection grid)
      (layout.cellDiagonal bank cell false)).sum).sum

/-- The two original cell diagonals pay exactly one signed endpoint difference on the common clock.

Their genuine quotient jets describe the same original strip image in
opposite directions. Both values belong to the retained whole bank.
-/
public theorem cellDiagonal_add_eq (samples : ConnectionSamples jets connection grid clock)
    (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :
    EdgeSamples.atCorner samples (layout.cellDiagonal bank cell false) +
        EdgeSamples.atCorner samples (layout.cellDiagonal bank cell true) =
      (1 / 2 : Rational) ^ clock.depth *
        EdgeSamples.seamEndpointDifference jets (fun _ jet => jet.connectionCoefficient connection grid)
          (layout.cellDiagonal bank cell false) := by
  let first := layout.cellDiagonal bank cell false
  let last := layout.cellDiagonal bank cell true
  let firstJet := jets.atCorner first
  let lastJet := jets.atCorner last
  apply EdgeSamples.add_eq_of_reverse
  intro time inside
  apply weightedConnectionCoefficient_reverse firstJet.first lastJet.first
    connection connection grid.density _ time inside.1 inside.2
  intro parameter lower upper
  have complementLower := Arithmetic.sub_nonneg_direct upper
  have complementUpper : 1 - parameter ≤ 1 :=
    (Arithmetic.sub_le_sub_direct (Basic.le_refl _) lower).trans_eq (by ring1)
  refine ⟨firstJet.defined _ complementLower complementUpper, lastJet.defined _ lower upper, ?_⟩
  have reversed := layout.edgePoint_cellDiagonal_reverse bank cell parameter
  exact (EdgeJet.point layout last lastJet parameter lower upper).trans
    ((congrArg (fun point : Point Rational => (⟨point.x, point.y⟩ : Canonical)) reversed).trans
      (EdgeJet.point layout first firstJet (1 - parameter) complementLower complementUpper).symm)

/-- An original bounded sum distributes over the pointwise sum of its actual two terms. -/
private theorem ofFn_sum_add {count : Nat} (first last : Fin count → Rational) :
    (List.ofFn fun index => first index + last index).sum = (List.ofFn first).sum + (List.ofFn last).sum := by
  have distribute := sum_add first last (List.ofFn fun index : Fin count => index)
  simp only [OfFn.Basic.map_ofFn] at distribute
  exact distribute

/-- An original bounded sum distributes over an unchanged rational factor. -/
private theorem ofFn_sum_scale {count : Nat} (read : Fin count → Rational) (scale : Rational) :
    (List.ofFn fun index => scale * read index).sum = scale * (List.ofFn read).sum := by
  have factor (index : Fin count) : scale * read index = read index * scale := by ring1
  refine (congrArg List.sum (OfFn.Basic.ofFn_congr factor)).trans ?_
  have distribute := sum_mul_right read scale (List.ofFn fun index : Fin count => index)
  rw [OfFn.Basic.map_ofFn, OfFn.Basic.map_ofFn] at distribute
  change (List.ofFn fun index => read index * scale).sum = (List.ofFn read).sum * scale at distribute
  exact distribute.trans (by ring1)

/-- The original triangle connection bank equals the cell boundaries plus the actual diagonal correction.

The exact grouping compares observations on the original four directed
cell sides with the same cached edge entries in the original triangle
bank. It pays the two observed diagonal tags of each cell.
-/
public theorem whole_eq_cellSides_add_diagonals (samples : ConnectionSamples jets connection grid clock) :
    EdgeSamples.whole samples = samples.cellSides +
      (1 / 2 : Rational) ^ clock.depth * diagonalEndpointTotal jets connection grid := by
  unfold EdgeSamples.whole
  rw [layout.cornerSum_eq_cells]
  let scale := (1 / 2 : Rational) ^ clock.depth
  let side (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :=
    (List.ofFn fun side => EdgeSamples.atCorner samples (layout.cellSide bank cell side)).sum
  let diagonal (bank : Fin bankCount) (cell : (layout.banks bank).Cell) :=
    EdgeSamples.seamEndpointDifference jets (fun _ jet => jet.connectionCoefficient connection grid)
      (layout.cellDiagonal bank cell false)
  let bankSide (bank : Fin bankCount) := (List.ofFn (side bank)).sum
  let bankDiagonal (bank : Fin bankCount) := (List.ofFn (diagonal bank)).sum
  calc
    _ = (List.ofFn fun bank => (List.ofFn fun cell => side bank cell + scale * diagonal bank cell).sum).sum := by
      apply congrArg List.sum
      apply OfFn.Basic.ofFn_congr
      intro bank
      apply congrArg List.sum
      apply OfFn.Basic.ofFn_congr
      intro cell
      exact congrArg (side bank cell + ·) (samples.cellDiagonal_add_eq bank cell)
    _ = (List.ofFn fun bank => bankSide bank + scale * bankDiagonal bank).sum := by
      apply congrArg List.sum
      apply OfFn.Basic.ofFn_congr
      intro bank
      exact (ofFn_sum_add (side bank) _).trans (congrArg (bankSide bank + ·) (ofFn_sum_scale (diagonal bank) scale))
    _ = _ :=
      (ofFn_sum_add bankSide _).trans (congrArg (samples.cellSides + ·) (ofFn_sum_scale bankDiagonal scale))

/-- Original cell-boundary connection minus exterior connection is exactly the difference of the seam corrections.

The correction removes the local triangle diagonals before comparing
the independently retained original physical exterior. It retains the
same directed observations and one common dyadic clock throughout.
-/
public theorem cellSides_sub_exterior_eq (samples : ConnectionSamples jets connection grid clock)
    (prepared : layout.Preparation identifications) (accepted : prepared.Accepted) :
    samples.cellSides - EdgeSamples.exterior samples =
      (1 / 2 : Rational) ^ clock.depth *
        (EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.connectionCoefficient connection grid) -
          diagonalEndpointTotal jets connection grid) := by
  let scale := (1 / 2 : Rational) ^ clock.depth
  let internal := EdgeSamples.seamEndpointTotal jets (fun _ jet => jet.connectionCoefficient connection grid)
  let diagonal := diagonalEndpointTotal jets connection grid
  have allSeams := samples.whole_sub_exterior_eq prepared accepted
  rw [samples.whole_eq_cellSides_add_diagonals] at allSeams
  calc
    _ = (samples.cellSides + scale * diagonal - EdgeSamples.exterior samples) - scale * diagonal := by ring1
    _ = _ := by
      rw [allSeams]
      change scale * internal - scale * diagonal = scale * (internal - diagonal)
      ring1

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.ConnectionSamples
