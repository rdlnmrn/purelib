module

public import Purelib.RationalFunctions.Curve.Canonical.Line.Metric.Source
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.Source.Primitive.Path.Turning
import Purelib.Geometry.Plane.Metric.Lifted
import Purelib.Geometry.Plane.Quadrant
import Purelib.Geometry.Plane.Point.Determinant
import Purelib.Geometry.Plane.Point.Vector.Matrix
import Purelib.Data.Vector.Dependent
import Purelib.Data.Vector.Basic
import Purelib.Tactic.Ring

/-!
# Scanned turns of original metric diamond sources

The original whole image preparations retain their quotient derivatives and
cleared edges. Independently scanned affine sectors and actual closed
endpoint incidence derive a full lifted turn and raw winding normalization.
-/

public section

namespace Purelib.RationalFunctions.Curve.Canonical.Line.MetricSources

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Metric (Gram)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Plane.Point.Determinant (positionDeterminant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix → Matrix2
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.RationalFunctions.Curve.RationalCurve.Turning (Prepared)
open Purelib.Topology.Chain
open Radial
open Radial.Diamond

variable {form : Gram Rational} {map inverse : Matrix2.Invertible Rational}
  {curves : VectorData RationalCurve 4} {canonical : Diamond.Source form.determinant}
  (source : MetricSources form map inverse curves canonical)

/-- The same retained image vertex is the original first-axis metric turn of its physical axis. -/
theorem vertices_metric (side : Quadrant) : source.vertices side = metricPoint form ⟨1, 0⟩
    ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩ := by
  rewrite [source.vertices_original side, Diamond.imageVertices_at]
  apply Basic.ext <;> dsimp only [Vector.transform,
    metricPoint, Gram.turn, Gram.pairing, positionDeterminant] <;>
    rewrite [source.map_original] <;> ring1

include source

/-- Every supplied original image curve retains its actual metric segment parent on the entire interval. -/
theorem curves_metric (side : Quadrant) : curves side = metricSegment form ⟨1, 0⟩
    ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
    ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩ := by
  exact (source.curves_original side).trans
    (congrArg₂ segment (source.vertices_metric side) (source.vertices_metric (Quadrant.next side)))

/-- Read the same complete original preparation under its exact metric-segment curve equation. -/
def metricPrepared (side : Quadrant) : Prepared (metricSegment form ⟨1, 0⟩
    ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
    ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩) 0 1 :=
  (source.whole.get side).cast (source.curves_metric side)

/-- The metric-segment preparation view retains the complete original quotient and differential caches. -/
theorem metricPrepared_original (side : Quadrant) : HEq (source.metricPrepared side) (source.whole.get side) :=
  Prepared.cast_original (source.whole.get side) (source.curves_metric side)

/-- The curve-index view keeps the literal original denominator-cleared edge. -/
theorem metricPrepared_edge (side : Quadrant) : (source.metricPrepared side).edge = (source.whole.get side).edge :=
  Prepared.cast_edge (source.whole.get side) (source.curves_metric side)

/-- A comparison bank is indexed by the same original whole image edges and Gram determinant. -/
abbrev ComparisonBank := DependentVector fun side : Quadrant =>
  Path.Winding.Comparison (source.whole.get side).edge form.determinant

/-- Independently scan one original whole image edge from its actual positive affine-sector clearance.

The certified curve view changes only its curve index. The resulting
comparison is transported back to the same retained cleared edge. The
supplied preparation, derivative and source programmes remain unchanged.
-/
def comparison (side : Quadrant) : Path.Winding.Comparison (source.whole.get side).edge form.determinant :=
  let oriented : 0 < positionDeterminant (Quadrant.axis side) (Quadrant.axis (Quadrant.next side)) := by
    have identity : positionDeterminant (Quadrant.axis side) (Quadrant.axis (Quadrant.next side)) = 1 := by
      calc
        _ = (Quadrant.axis side).x * (Quadrant.axis (Quadrant.next side)).y -
            (Quadrant.axis side).y * (Quadrant.axis (Quadrant.next side)).x := by
          dsimp only [positionDeterminant]
          ring1
        _ = 1 := Quadrant.axis_determinant side
    exact (by decide : (0 : Rational) < 1).trans_eq identity.symm
  let actual := metricComparison form source.positive ⟨1, 0⟩ (by decide)
    ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
    ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩
    (source.metricPrepared side) oriented
  actual.cast (source.metricPrepared_edge side)

/-- Materialize only the four missing independent scans over the same supplied whole preparations. -/
def comparisons : source.ComparisonBank := DependentVector.ofFn source.comparison

/-- The retained scan bank reads its exact independently constructed original comparison. -/
theorem comparisons_get (side : Quadrant) : (source.comparisons.get side) = source.comparison side :=
  DependentVector.ofFn_get _ side

/-- Any supplied original scan bank excludes zero at every actual unit-interval point. -/
theorem scan_nonzero (bank : source.ComparisonBank) (side : Quadrant) (time : Rational)
    (initial : 0 ≤ time) (terminal : time ≤ 1) :
    (source.whole.get side).edge.realPart.eval time ≠ 0 ∨
      (source.whole.get side).edge.imagPart.eval time ≠ 0 := by
  apply (bank.get side).eval_ne_zero
  rewrite [(source.whole.get side).edge_start, (source.whole.get side).edge_stop]
  exact ⟨initial, terminal⟩

/-- The four original scanned metric sectors compose to one full turn, for every supplied positive Gram form.

Each full traversal is identified by the actual affine-sector theorem.
The original antipodal metric rays then give two genuine half turns,
including their signed full-turn carry; endpoint closure alone is unused.
-/
theorem full_turn (bank : source.ComparisonBank) :
    Lifted.sum source.positive.2 (fun side => (bank.get side).traversal.turn) [0, 1, 2, 3] =
      Lifted.fullTurn source.positive.2 := by
  have nonzero : ∀ side : Quadrant, Quadrant.axis side ≠ (⟨0, 0⟩ : Point Rational) := by decide
  have turns (side : Quadrant) : (bank.get side).traversal.turn = Lifted.positiveTurn source.positive.2
      (form.direction source.positive (Quadrant.axis side) (Quadrant.axis (Quadrant.next side))
        (nonzero side) (nonzero (Quadrant.next side))) := by
    let actual := (bank.get side).cast (source.metricPrepared_edge side).symm
    have oriented : 0 < positionDeterminant (Quadrant.axis side) (Quadrant.axis (Quadrant.next side)) := by
      have identity : positionDeterminant (Quadrant.axis side) (Quadrant.axis (Quadrant.next side)) = 1 := by
        calc
          _ = (Quadrant.axis side).x * (Quadrant.axis (Quadrant.next side)).y -
              (Quadrant.axis side).y * (Quadrant.axis (Quadrant.next side)).x := by
            dsimp only [positionDeterminant]
            ring1
          _ = 1 := Quadrant.axis_determinant side
      exact (by decide : (0 : Rational) < 1).trans_eq identity.symm
    have retained := metric_turn form source.positive ⟨1, 0⟩ (by decide)
      ⟨(Quadrant.axis side).x, (Quadrant.axis side).y⟩
      ⟨(Quadrant.axis (Quadrant.next side)).x, (Quadrant.axis (Quadrant.next side)).y⟩
      (source.metricPrepared side) actual (nonzero side) (nonzero (Quadrant.next side)) oriented
    exact (Path.Winding.Comparison.cast_turn _ (bank.get side)).symm.trans retained
  dsimp only [Lifted.sum]
  rewrite [Lifted.compose_zero, ← Lifted.compose_assoc, turns 0, turns 1, turns 2, turns 3]
  exact form.positiveTurn_antipodal source.positive ⟨1, 0⟩ ⟨0, 1⟩
    (by decide) (by decide) (by decide) (by decide) (by decide)

/-- The actual ordered lifted word has winding one, including off-diagonal signs and axis endpoints. -/
theorem winding_one (bank : source.ComparisonBank) :
    (Lifted.sum source.positive.2 (fun side => (bank.get side).traversal.turn) [0, 1, 2, 3]).winding = 1 :=
  congrArg Lifted.winding (source.full_turn bank)

/-- Actual closed endpoint incidence identifies the same independent scanner count with winding one. -/
theorem crossings_one (bank : source.ComparisonBank) :
    Source.Primitive.wordCrossings bank [0, 1, 2, 3] = 1 := by
  have path : PathBoundary.PathEndpoints (fun side : Quadrant => side) Quadrant.next [0, 1, 2, 3] 0 0 :=
    .cons (.cons (.cons (.cons (.nil _))))
  let turns := Source.Primitive.turnValues bank
  have reading := Lifted.sum_congr source.positive.2 [0, 1, 2, 3] turns
    (fun side => (bank.get side).traversal.turn)
    (fun side _ => Source.Primitive.turnValues_get bank side)
  have actual := Source.Primitive.closed_word_winding source.vertices
    (fun side : Quadrant => side) Quadrant.next curves source.curves_original source.whole bank
    source.positive.2 turns (Source.Primitive.turnValues_get bank) path
  exact actual.symm.trans ((congrArg Lifted.winding reading).trans (source.winding_one bank))

/-- The independently retained raw readings sum to four through the original closed-word normalization.

The supplied raw values remain the readings of those same original
cleared edges. Actual endpoint incidence cancels the endpoint cut phases,
and the independent full lifted turn fixes the signed winding factor.
-/
theorem raw_four (bank : source.ComparisonBank) (raws : VectorData Int 4)
    (original : ∀ side, raws side = (source.whole.get side).edge.doubledWinding) :
    ([0, 1, 2, 3] : List Quadrant).foldr (fun side total => raws side + total) 0 = 4 := by
  have path : PathBoundary.PathEndpoints (fun side : Quadrant => side) Quadrant.next [0, 1, 2, 3] 0 0 :=
    .cons (.cons (.cons (.cons (.nil _))))
  let turns := Source.Primitive.turnValues bank
  have reading := Lifted.sum_congr source.positive.2 [0, 1, 2, 3] turns
    (fun side => (bank.get side).traversal.turn)
    (fun side _ => Source.Primitive.turnValues_get bank side)
  have winding := (congrArg Lifted.winding reading).trans (source.winding_one bank)
  have actual := Source.Primitive.closed_word_raw_eq_four_mul source.vertices
    (fun side : Quadrant => side) Quadrant.next curves source.curves_original source.whole bank
    source.positive.2 raws original turns (Source.Primitive.turnValues_get bank) path
  rewrite [winding] at actual
  exact actual.trans (by decide)

end Purelib.RationalFunctions.Curve.Canonical.Line.MetricSources
