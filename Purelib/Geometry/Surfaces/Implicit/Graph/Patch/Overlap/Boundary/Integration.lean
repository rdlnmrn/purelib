module

public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Boundary.Envelope
public import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Overlap.Retag
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Space.Tetrahedron.Fiber.Stability

/-! # Signed finite boundary discrepancies on the actual projected subedges -/

namespace Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_right)
open Purelib.Algebra.FiniteSum.Rational.Order.IndexedBudget (sumFin_le)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point.Affine (affineCombination)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (abs_sumFin_le)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Stellar (Triangle)
open Purelib.Geometry.Triangles
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

variable {equation : Sparse Rational 3} {sourceBox targetBox : Box} {source target : Fin 3}
  {patch : Patch equation sourceBox source} {triangle : Triangle} {side : Fin 3}
  {edge : Subedge patch triangle side} {ranges : DerivativeRanges equation sourceBox} {residual : Rational}

set_option genInjectivity false in
/-- An original finite boundary sample retains its own subclock and ambient point.

The same original source-side support and original polynomial residual
are checked before this sample can enter a target-plane cap.
-/
public structure Sample (edge : Subedge patch triangle side) (residual : Rational) where
  /-- The affine subclock between the two exact original subedge endpoint clocks. -/
  clock : Rational
  /-- The particular observed ambient boundary point. -/
  point : Fin 3 → Rational
  /-- The original subclock lies in the closed unit interval. -/
  timeInside : 0 ≤ clock ∧ clock ≤ 1
  /-- The point belongs to the original source patch box. -/
  inside : sourceBox.Contains point
  /-- The point's projected source tag lies on the actual original side at that clock. -/
  onSide : patch.project point = triangle.edge side (edge.originalClock clock)
  /-- The original polynomial has the specified residual bound at this actual point. -/
  small : Fraction.abs (equation.eval point) ≤ residual

namespace Sample

/-- The retained sample's matching linear target point has the identical original subclock. -/
@[expose] public def chordPoint (saved : Sample edge residual) (chart : Patch equation targetBox target) :
    Point Rational :=
  affineCombination (1 - saved.clock) (chart.project edge.start) saved.clock (chart.project edge.finish)

/-- The exact signed area lying between the two displayed straight pieces and their original end connectors. -/
public def capArea (first last : Sample edge residual) (chart : Patch equation targetBox target) : Rational :=
  AffineStrip.capBetween (first.chordPoint chart) (last.chordPoint chart)
    (chart.project first.point) (chart.project last.point)

/-- The unchanged coordinate span of the actual two matching chord points. -/
@[expose] public def capSpan (first last : Sample edge residual) (chart : Patch equation targetBox target) :
    Rational :=
  AffineStrip.span (fixedAxis source target) (first.chordPoint chart) (last.chordPoint chart)

/-- Subdividing the original chart chord keeps the exact proportional share of its unchanged span. -/
public theorem capSpan_eq (first last : Sample edge residual) (chart : Patch equation targetBox target) :
    first.capSpan last chart = Fraction.abs (last.clock - first.clock) *
      AffineStrip.span (fixedAxis source target) (chart.project edge.start) (chart.project edge.finish) :=
  AffineStrip.span_subsegment _ _ _ _ _

/-- The original strip width pays the actual signed chord cap using just its unchanged subsegment span. -/
public theorem abs_capArea_le (first last : Sample edge residual) (saved : Bound edge ranges residual)
    (chart : Patch equation targetBox target) :
    Fraction.abs (first.capArea last chart) ≤ saved.radius * first.capSpan last chart := by
  have before := saved.covers chart first.timeInside.1 first.timeInside.2 first.inside first.onSide first.small
  have after := saved.covers chart last.timeInside.1 last.timeInside.2 last.inside last.onSide last.small
  unfold capArea
  rw [before.1, after.1]
  change Fraction.abs (AffineStrip.capBetween (first.chordPoint chart) (last.chordPoint chart)
      (AffineStrip.shift (fixedAxis source target) (first.chordPoint chart) (Bound.offset edge chart _ _))
      (AffineStrip.shift (fixedAxis source target) (last.chordPoint chart) (Bound.offset edge chart _ _))) ≤ _
  rw [← AffineStrip.cap_eq_between]
  exact AffineStrip.abs_cap_le _ _ _ before.2 after.2

end Sample

variable {count : Nat} {triangles : Fin count → Triangle} {sides : Fin count → Fin 3}
  {edges : (index : Fin count) → Subedge patch (triangles index) (sides index)}

/-- The finite original target envelope area is the exact sum of the two physical triangles per segment. -/
public theorem sum_envelope_eq (saved : ∀ index, Bound (edges index) ranges residual)
    (chart : Patch equation targetBox target) :
    sumFin (fun index => (saved index).area chart) =
      sumFin (fun index => AffineStrip.area (fixedAxis source target)
        (chart.project (edges index).start) (chart.project (edges index).finish) (saved index).radius) :=
  sumFin_congr (fun index => (saved index).area_eq chart)

/-- The finite signed cap reading with the actual normalized target curvature at each retained ambient tag. -/
public def weightedCaps (first last : ∀ index, Sample (edges index) residual)
    (chart : Patch equation targetBox target) {derivatives : DerivativeRanges equation targetBox}
    (jet : PolynomialJet derivatives) (grid : QuarterPeriod.Quadrature)
    (tag : Fin count → Fin 3 → Rational) : Rational :=
  sumFin fun index => (first index).capArea (last index) chart * chart.orientedFullTurnAt jet grid (tag index)

/-- The exact finite cap reading is paid by the original edge widths, actual spans and checked target density.

Each signed cap keeps its two independently retained curve samples and
their actual matching chord points. The density tag of that same
occurrence lies in the original target patch, so its magnitude uses the
existing normalized curvature enclosure.
-/
public theorem abs_weightedCaps_le (first last : ∀ index, Sample (edges index) residual)
    (saved : ∀ index, Bound (edges index) ranges residual) (chart : Patch equation targetBox target)
    {derivatives : DerivativeRanges equation targetBox} (jet : PolynomialJet derivatives)
    (grid : QuarterPeriod.Quadrature) (tag : Fin count → Fin 3 → Rational)
    (inside : ∀ index, targetBox.Contains (tag index)) :
    Fraction.abs (weightedCaps first last chart jet grid tag) ≤
      sumFin (fun index => (saved index).radius * (first index).capSpan (last index) chart) *
        (chart.curvatureRange jet grid).val.magnitude := by
  let values := fun index => chart.orientedFullTurnAt jet grid (tag index)
  let areas := fun index => (first index).capArea (last index) chart
  let budget := fun index => (saved index).radius * (first index).capSpan (last index) chart
  let magnitude := (chart.curvatureRange jet grid).val.magnitude
  have paid (index : Fin count) : Fraction.abs (areas index * values index) ≤ budget index * magnitude := by
    rw [abs_mul_direct]
    have areaPaid : Fraction.abs (areas index) ≤ budget index :=
      (first index).abs_capArea_le (last index) (saved index) chart
    have nonnegative := (Arithmetic.abs_nonneg_direct _).trans areaPaid
    exact Arithmetic.mul_le_mul_direct areaPaid
      (chart.orientedFullTurnAt_abs_le_magnitude jet grid (inside index)) (Arithmetic.abs_nonneg_direct _) nonnegative
  change Fraction.abs (sumFin (fun index => areas index * values index)) ≤ sumFin budget * magnitude
  rw [← sumFin_mul_right]
  exact (abs_sumFin_le _).trans (sumFin_le paid)

end Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Boundary.Subedge
