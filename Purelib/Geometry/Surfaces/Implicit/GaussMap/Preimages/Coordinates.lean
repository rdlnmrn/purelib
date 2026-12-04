module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Preimages.Height.Samples
public import Purelib.Topology.Surface.Triangulation.Height
public import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative.Renaming
import Purelib.Data.Fin.Cases
import Purelib.Tactic.Ring

/-! # Cyclic ambient coordinates of the original normal equations -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Fin (Bijection)
open Purelib.Data.Fin.Cases (three)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon

/-- Read one chart index as its original ambient coordinate. -/
private def ambientAxis (normal : Fin 3) : Fin 3 → Fin 3 :=
  let axes := graphAxes normal
  Fin.cases axes.t (Fin.cases axes.r fun _ => normal)

/-- Read the chart slot occupied by an original ambient coordinate. -/
private def chartAxis (normal axis : Fin 3) : Fin 3 :=
  let axes := graphAxes normal
  if axis = axes.t then 0 else if axis = axes.r then 1 else 2

/-- The positive cyclic order of the original ambient axes with the selected pivot last.

The forward map reads ambient axes from chart slots. The backward map
specifies the variable renaming from the original equation into the chart.
-/
public def coordinateOrder (normal : Fin 3) : Bijection 3 3 :=
  ⟨ambientAxis normal, chartAxis normal,
    (show ∀ normal axis, chartAxis normal (ambientAxis normal axis) = axis by decide +kernel) normal,
    (show ∀ normal axis, ambientAxis normal (chartAxis normal axis) = axis by decide +kernel) normal⟩

/-- Reorder a geometric point into the original normal's cyclic chart. -/
@[expose] public def chartPoint (normal : Fin 3) (point : Vector3 Rational) : Vector3 Rational :=
  ⟨spatialCoordinate point (graphAxes normal).t, spatialCoordinate point (graphAxes normal).r,
    spatialCoordinate point normal⟩

/-- Reconstruct an ambient point from its cyclic chart coordinates. -/
public def ambientPoint (normal : Fin 3) (point : Vector3 Rational) : Vector3 Rational :=
  let map := (coordinateOrder normal).backward
  ⟨spatialCoordinate point (map 0), spatialCoordinate point (map 1), spatialCoordinate point (map 2)⟩

/-- Every chart coordinate reads the same original ambient coordinate. -/
public theorem chartPoint_coordinate (normal : Fin 3) (point : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (chartPoint normal point) axis =
      spatialCoordinate point ((coordinateOrder normal).forward axis) :=
  spatialCoordinate_assembled (fun index => spatialCoordinate point ((coordinateOrder normal).forward index)) axis

/-- The first two chart components read the two original transverse coordinates in order. -/
public theorem chartPoint_transverse (normal : Fin 3) (point : Vector3 Rational) :
    (chartPoint normal point).t = spatialCoordinate point (graphAxes normal).t ∧
    (chartPoint normal point).r = spatialCoordinate point (graphAxes normal).r :=
  ⟨(rfl), (rfl)⟩

/-- Every reconstructed ambient coordinate reads the original corresponding chart slot. -/
public theorem ambientPoint_coordinate (normal : Fin 3) (point : Vector3 Rational) (axis : Fin 3) :
    spatialCoordinate (ambientPoint normal point) axis =
      spatialCoordinate point ((coordinateOrder normal).backward axis) :=
  spatialCoordinate_assembled (fun index => spatialCoordinate point ((coordinateOrder normal).backward index)) axis

/-- Reading a chart point back into the ambient order recovers the original point. -/
public theorem ambientPoint_chartPoint (normal : Fin 3) (point : Vector3 Rational) :
    ambientPoint normal (chartPoint normal point) = point := by
  have read (axis : Fin 3) : spatialCoordinate (ambientPoint normal (chartPoint normal point)) axis =
      spatialCoordinate point axis := by
    rw [ambientPoint_coordinate, chartPoint_coordinate, (coordinateOrder normal).forward_backward]
  exact Vector3.ext (read 0) (read 1) (read 2)

/-- Re-entering the chart from its ambient reconstruction recovers every original chart coordinate. -/
public theorem chartPoint_ambientPoint (normal : Fin 3) (point : Vector3 Rational) :
    chartPoint normal (ambientPoint normal point) = point := by
  have read (axis : Fin 3) : spatialCoordinate (chartPoint normal (ambientPoint normal point)) axis =
      spatialCoordinate point axis := by
    rw [chartPoint_coordinate, ambientPoint_coordinate, (coordinateOrder normal).backward_forward]
  exact Vector3.ext (read 0) (read 1) (read 2)

/-- Reorder the exact original box axes into the cyclic chart. -/
public def chartBox (normal : Fin 3) (box : Box) : Box := ⟨fun axis => box.axis ((coordinateOrder normal).forward axis)⟩

/-- A chart box retains exactly the original interval at each cyclic coordinate slot. -/
public theorem chartBox_axis (normal : Fin 3) (box : Box) (axis : Fin 3) :
    (chartBox normal box).axis axis = box.axis ((coordinateOrder normal).forward axis) := (rfl)

/-- Membership in the rotated box is exactly original box membership for the same ambient point. -/
public theorem chartBox_contains (normal : Fin 3) (box : Box) (point : Vector3 Rational) :
    (chartBox normal box).Contains (spatialCoordinate (chartPoint normal point)) ↔
      box.Contains (spatialCoordinate point) := by
  constructor
  · intro inside axis
    have paid := inside ((coordinateOrder normal).backward axis)
    change (box.axis ((coordinateOrder normal).forward ((coordinateOrder normal).backward axis))).Contains _ at paid
    rw [chartPoint_coordinate, (coordinateOrder normal).forward_backward] at paid
    exact paid
  · intro inside axis
    change (box.axis ((coordinateOrder normal).forward axis)).Contains _
    rw [chartPoint_coordinate]
    exact inside _

/-- Rename the original equation's variables into the cyclic chart, with the actual normal in slot two. -/
public def chartEquation (normal : Fin 3) (equation : Sparse Rational 3) : Sparse Rational 3 :=
  equation.rename (coordinateOrder normal).backward

/-- Polynomial evaluation in chart coordinates reads the same original ambient equation. -/
public theorem chartEquation_eval (normal : Fin 3) (equation : Sparse Rational 3) (point : Vector3 Rational) :
    (chartEquation normal equation).eval (spatialCoordinate (chartPoint normal point)) =
      equation.eval (spatialCoordinate point) := by
  rw [chartEquation, Sparse.eval_rename]
  apply equation.eval_congr
  intro axis
  rw [chartPoint_coordinate, (coordinateOrder normal).forward_backward]

/-- Reading a differentiated chart coordinate gives the original partial at the corresponding ambient coordinate. -/
public theorem chartEquation_derivative (normal : Fin 3) (equation : Sparse Rational 3)
    (point : Vector3 Rational) (axis : Fin 3) :
    ((chartEquation normal equation).coordinateDerivative axis).eval (spatialCoordinate (chartPoint normal point)) =
      (equation.coordinateDerivative ((coordinateOrder normal).forward axis)).eval (spatialCoordinate point) := by
  let order := coordinateOrder normal
  have renamed := equation.eval_coordinateDerivative_rename order.reverse (order.forward axis)
    (spatialCoordinate (chartPoint normal point))
  change ((chartEquation normal equation).coordinateDerivative (order.backward (order.forward axis))).eval
      (spatialCoordinate (chartPoint normal point)) = _ at renamed
  rw [order.backward_forward] at renamed
  apply renamed.trans
  apply (equation.coordinateDerivative (order.forward axis)).eval_congr
  intro coordinate
  rw [Bijection.reverse_forward, chartPoint_coordinate, order.forward_backward]

/-- Reading two differentiated chart slots retains both ordered original ambient derivative indices. -/
public theorem chartEquation_secondDerivative (normal : Fin 3) (equation : Sparse Rational 3)
    (point : Vector3 Rational) (first last : Fin 3) :
    (((chartEquation normal equation).coordinateDerivative first).coordinateDerivative last).eval
        (spatialCoordinate (chartPoint normal point)) =
      ((equation.coordinateDerivative ((coordinateOrder normal).forward first)).coordinateDerivative
        ((coordinateOrder normal).forward last)).eval (spatialCoordinate point) := by
  let order := coordinateOrder normal
  have renamed := equation.eval_secondCoordinateDerivative_rename order.reverse (order.forward first)
    (order.forward last) (spatialCoordinate (chartPoint normal point))
  change (Sparse.coordinateDerivative (order.backward (order.forward last))
      ((chartEquation normal equation).coordinateDerivative (order.backward (order.forward first)))).eval
        (spatialCoordinate (chartPoint normal point)) = _ at renamed
  rw [order.backward_forward, order.backward_forward] at renamed
  apply renamed.trans
  apply ((equation.coordinateDerivative (order.forward first)).coordinateDerivative (order.forward last)).eval_congr
  intro coordinate
  rw [Bijection.reverse_forward, chartPoint_coordinate, order.forward_backward]

/-- A chart derivative cache reads exactly the original gradient in the selected cyclic order. -/
public theorem chartGradient (normal : Fin 3) {equation : Sparse Rational 3} {box : Box}
    (first : DerivativeRanges equation box) (charted : DerivativeRanges (chartEquation normal equation)
      (chartBox normal box)) (point : Vector3 Rational) :
    PolynomialJet.gradient charted 2 (spatialCoordinate (chartPoint normal point)) =
      PolynomialJet.gradient first normal (spatialCoordinate point) := by
  rw [PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  exact Vector3.ext (chartEquation_derivative normal equation point 0)
    (chartEquation_derivative normal equation point 1) (chartEquation_derivative normal equation point 2)

/-- A chart jet reads both original Hessian indices in the selected cyclic order. -/
public theorem chartHessian (normal : Fin 3) {equation : Sparse Rational 3} {box : Box}
    {first : DerivativeRanges equation box} {charted : DerivativeRanges (chartEquation normal equation)
      (chartBox normal box)} (jet : PolynomialJet first) (chartJet : PolynomialJet charted) (point : Vector3 Rational) :
    chartJet.hessian 2 (spatialCoordinate (chartPoint normal point)) =
      jet.hessian normal (spatialCoordinate point) := by
  rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original]
  have horizontal : (graphAxes 2).t = 0 := rfl
  have vertical : (graphAxes 2).r = 1 := rfl
  rw [horizontal, vertical]
  let entry := chartEquation_secondDerivative normal equation point
  congr 1
  · exact entry 0 0
  · exact entry 0 1
  · exact entry 0 2
  · exact entry 1 0
  · exact entry 1 1
  · exact entry 1 2
  · exact entry 2 0
  · exact entry 2 1
  · exact entry 2 2

namespace NormalEquations

/-- Use the existing normal-equation builder in the actual cyclic coordinate chart of the original equation. -/
public def buildOn (normal : Fin 3) (equation : Sparse Rational 3) (ray : Point Rational) :
    NormalEquations (chartEquation normal equation) ray := .build (chartEquation normal equation) ray

/-- The cleared chart's pivot has the exact magnitude and sign of the original selected partial. -/
public theorem pivot_buildOn (normal : Fin 3) (equation : Sparse Rational 3) (ray : Point Rational)
    (point : Vector3 Rational) :
    (buildOn normal equation ray).pivot.eval (spatialCoordinate (chartPoint normal point)) =
      (equation.coordinateDerivative normal).eval (spatialCoordinate point) := by
  rw [(buildOn normal equation ray).pivot_eq]
  exact chartEquation_derivative normal equation point 2

/-- An exact chart root reads the original surface equation and the actual ordered ambient gradient. -/
public theorem readbackOn (normal : Fin 3) {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
    (first : DerivativeRanges equation box) (charted : DerivativeRanges (chartEquation normal equation)
      (chartBox normal box)) {point : Vector3 Rational}
    (zero : PolynomialSystem.evaluate (buildOn normal equation ray).rows (chartPoint normal point) = Vector3.zero) :
    equation.eval (spatialCoordinate point) = 0 ∧ PolynomialJet.gradient first normal (spatialCoordinate point) =
      Vector3.scale ((equation.coordinateDerivative normal).eval (spatialCoordinate point)) ⟨ray.x, ray.y, 1⟩ := by
  have original := (buildOn normal equation ray).readback charted zero
  rw [chartEquation_eval] at original
  refine ⟨original.1, ?_⟩
  have aligned := original.2
  rw [chartGradient normal first charted, pivot_buildOn] at aligned
  exact aligned

/-- The chart cofactor uses the actual selected global pivot and original derivative jet in the same cyclic order. -/
public theorem cofactorOn (normal : Fin 3) {equation : Sparse Rational 3} {box : Box}
    {first : DerivativeRanges equation box} {charted : DerivativeRanges (chartEquation normal equation)
      (chartBox normal box)} (jet : PolynomialJet first) (chartJet : PolynomialJet charted) (point : Vector3 Rational) :
    cofactor chartJet (chartPoint normal point) =
      Graph.pairing (jet.hessian normal (spatialCoordinate point)).adjugate
        (PolynomialJet.gradient first normal (spatialCoordinate point))
        (PolynomialJet.gradient first normal (spatialCoordinate point)) := by
  rw [cofactor_eq, chartHessian normal jet chartJet, chartGradient normal first charted]

/-- The exact original Hessian cofactor is unchanged by the positive cyclic derivative order. -/
public theorem cofactorPairing_eq_original (normal : Fin 3) {equation : Sparse Rational 3} {box : Box}
    {first : DerivativeRanges equation box} (jet : PolynomialJet first) (point : Fin 3 → Rational) :
    Graph.pairing (jet.hessian normal point).adjugate
      (PolynomialJet.gradient first normal point) (PolynomialJet.gradient first normal point) =
    Graph.pairing (jet.hessian 2 point).adjugate
      (PolynomialJet.gradient first 2 point) (PolynomialJet.gradient first 2 point) := by
  rw [PolynomialJet.hessian_original, PolynomialJet.hessian_original,
    PolynomialJet.gradient_original, PolynomialJet.gradient_original]
  have horizontal : (graphAxes 2).t = 0 := rfl
  have vertical : (graphAxes 2).r = 1 := rfl
  rcases three normal with rfl | rfl | rfl
  · have x : (graphAxes 0).t = 1 := rfl
    have y : (graphAxes 0).r = 2 := rfl
    simp only [x, y, horizontal, vertical, Graph.pairing, Matrix3.adjugate, Matrix3.rowMul,
      Vector3.dot, -eq_self, -iff_self]
    ring1
  · have x : (graphAxes 1).t = 2 := rfl
    have y : (graphAxes 1).r = 0 := rfl
    simp only [x, y, horizontal, vertical, Graph.pairing, Matrix3.adjugate, Matrix3.rowMul,
      Vector3.dot, -eq_self, -iff_self]
    ring1
  · rfl

/-- A cyclic chart change keeps the exact ambient Gaussian cofactor and hence its orientation sign. -/
public theorem cofactorOn_eq_original (normal : Fin 3) {equation : Sparse Rational 3} {box : Box}
    {first : DerivativeRanges equation box} {charted : DerivativeRanges (chartEquation normal equation)
      (chartBox normal box)} (jet : PolynomialJet first) (chartJet : PolynomialJet charted) (point : Vector3 Rational) :
    cofactor chartJet (chartPoint normal point) = cofactor jet point := by
  rw [cofactorOn normal jet chartJet, cofactor_eq]
  exact cofactorPairing_eq_original normal jet (spatialCoordinate point)

/-- The physical height of an original vertex along the selected projective line. -/
public def ambientHeight (normal : Fin 3) (ray : Point Rational) (point : Vector3 Rational) : Rational :=
  ray.x * spatialCoordinate point (graphAxes normal).t + ray.y * spatialCoordinate point (graphAxes normal).r +
    spatialCoordinate point normal

/-- The chart height is exactly the physical height of the same original point. -/
public theorem heightOn (normal : Fin 3) (equation : Sparse Rational 3) (ray : Point Rational)
    (point : Vector3 Rational) :
    (buildOn normal equation ray).height (chartPoint normal point) = ambientHeight normal ray point := by
  rw [height_eq]
  rfl

/-- Chart height indices read the same original triangulation and original physical vertices. -/
public theorem heightIndexOn {vertexCount faceCount : Nat} (owner : Stokes.Triangulation vertexCount faceCount)
    (normal : Fin 3) (equation : Sparse Rational 3) (ray : Point Rational)
    (points : Fin vertexCount → Vector3 Rational) (vertex : Fin vertexCount) :
    owner.heightIndex (fun index => (buildOn normal equation ray).height (chartPoint normal (points index))) vertex =
      owner.heightIndex (fun index => ambientHeight normal ray (points index)) vertex :=
  owner.heightIndex_congr (fun index => heightOn normal equation ray (points index)) vertex

end NormalEquations

namespace SignedPreimage

/-- Reconstruct the original ambient point of a cyclic chart's certified root and retain its original membership. -/
public theorem ambientRoot (normal : Fin 3) {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
    (saved : SignedPreimage (NormalEquations.buildOn normal equation ray) (chartBox normal box)) :
    let point := ambientPoint normal saved.point
    box.Contains (spatialCoordinate point) ∧ equation.eval (spatialCoordinate point) = 0 := by
  let point := ambientPoint normal saved.point
  have inside := saved.inside
  rw [← chartPoint_ambientPoint normal saved.point] at inside
  refine ⟨(chartBox_contains normal box point).mp inside, ?_⟩
  have level := ((NormalEquations.buildOn normal equation ray).readback saved.first saved.zero).1
  rw [← chartPoint_ambientPoint normal saved.point, chartEquation_eval] at level
  exact level

end SignedPreimage

end Purelib.Geometry.Surfaces.Implicit.GaussMap
