module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Edge
public import Purelib.Geometry.Plane.Point.Vector.Matrix

-- Reduce the original directed edge to its same private affine clock and chart composition.
import Purelib.Geometry.Plane.Point.RationalMap.Affine
import Purelib.Data.Gaussian.Basic
import Purelib.Tactic.Ring

/-! # Physical velocities of the original sewn edge jets -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Geometry.Plane.Point.Vector
  (displacement displacement_reverse opposite opposite_opposite transform transform_opposite)
open Purelib.LinearAlgebra.Coordinates2 (Matrix)
open Purelib.RationalFunctions.Curve (RationalCurve)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat}
variable {strips : Fin bankCount → GraphStrip} {cuts : Fin bankCount → List Rational}
variable {points : Fin vertexCount → Point Rational} {layout : Sewing strips cuts points}

attribute [local irreducible] GraphStrip.forward in
/-- The original sewn quotient tangent is the original chart Jacobian applied to its directed source edge.

The formal differential of the retained quotient and the genuine affine
clock obey the chain rule throughout the closed unit interval. The source
edge displacement and forward chart are those of the same original occurrence.
-/
public theorem EdgeJet.tangent {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (forward : RationalMap.Expressions (strips (layout.source corner.face).1).forward)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1) :
    let J := Matrix.RationalFunctions.eval (environment (layout.edgeParameter corner time)) forward.jacobian
    (⟨(jet.first.tangent time).re, (jet.first.tangent time).im⟩ : Point Rational) =
      transform J (displacement (layout.sourcePoint corner) (layout.sourcePoint corner.next)) := by
  rcases jet with ⟨curve, original, first, second⟩
  subst curve
  let source := layout.sourcePoint corner
  let target := layout.sourcePoint corner.next
  let vector := displacement source target
  let matrix : Matrix Rational := ⟨vector.x, 0, vector.y, 0⟩
  let clock := edgeClock layout corner
  let clockLine := RationalMap.Horizontal.ofMap clock 0
  let clockJet := RationalCurve.Differential.ofCurve clockLine.curve
  let clockExpressions := RationalMap.Expressions.ofMap clock
  let edgeExpressions := RationalMap.Expressions.ofMap (layout.edgeMap corner)
  have clockDomain : clock.Defined ⟨time, 0⟩ := RationalMap.Affine.defined matrix source _
  have sourceRead : clock.eval ⟨time, 0⟩ = layout.edgeParameter corner time :=
    edgeClock_eval layout corner time
  have outerDomain : (strips (layout.source corner.face).1).forward.Defined (clock.eval ⟨time, 0⟩) :=
    sourceRead.symm ▸ layout.edgeParameter_defined corner time lower upper
  have jacobian := RationalMap.Affine.jacobian matrix source rfl clockExpressions ⟨time, 0⟩
  have x := congrArg (fun value : Matrix Rational => value.a) jacobian
  have y := congrArg (fun value : Matrix Rational => value.c) jacobian
  rw [clockExpressions.jacobian_eq] at x y
  change ((clockExpressions.first.get 0).get 0).eval (environment (⟨time, 0⟩ : Point Rational)) = vector.x at x
  change ((clockExpressions.first.get 0).get 1).eval (environment (⟨time, 0⟩ : Point Rational)) = vector.y at y
  have raw := clockLine.tangent clockJet clockExpressions time clockDomain
  rw [x, y] at raw
  have actual := RationalMap.Horizontal.tangent_compose rfl clockLine (layout.edgeLine corner) clockJet first
    forward clockExpressions edgeExpressions time clockDomain outerDomain
  rw [sourceRead, raw] at actual
  exact actual

/-- The original starting velocity uses the forward Jacobian at the original starting source vertex. -/
public theorem EdgeJet.tangent_start {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (forward : RationalMap.Expressions (strips (layout.source corner.face).1).forward) :
    let J := Matrix.RationalFunctions.eval (environment (layout.sourcePoint corner)) forward.jacobian
    (⟨(jet.first.tangent 0).re, (jet.first.tangent 0).im⟩ : Point Rational) =
      transform J (displacement (layout.sourcePoint corner) (layout.sourcePoint corner.next)) := by
  have actual := jet.tangent forward 0 (by decide +kernel) (by decide +kernel)
  have read : layout.edgeParameter corner 0 = layout.sourcePoint corner := by
    unfold edgeParameter
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]
      ring1
    · rw [Point.Affine.affineCombination_y]
      ring1
  dsimp only at actual ⊢
  rw [read] at actual
  exact actual

/-- The original terminal velocity uses the forward Jacobian at the original terminal source vertex. -/
public theorem EdgeJet.tangent_finish {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (forward : RationalMap.Expressions (strips (layout.source corner.face).1).forward) :
    let J := Matrix.RationalFunctions.eval (environment (layout.sourcePoint corner.next)) forward.jacobian
    (⟨(jet.first.tangent 1).re, (jet.first.tangent 1).im⟩ : Point Rational) =
      transform J (displacement (layout.sourcePoint corner) (layout.sourcePoint corner.next)) := by
  have actual := jet.tangent forward 1 (by decide +kernel) (by decide +kernel)
  have read : layout.edgeParameter corner 1 = layout.sourcePoint corner.next := by
    unfold edgeParameter
    apply Point.ext
    · rw [Point.Affine.affineCombination_x]
      ring1
    · rw [Point.Affine.affineCombination_y]
      ring1
  dsimp only at actual ⊢
  rw [read] at actual
  exact actual

/-- The backwards terminal ray is the chart image of the source displacement toward the previous endpoint. -/
public theorem EdgeJet.tangent_finish_reverse {corner : Corner layout.triangulation} (jet : EdgeJet layout corner)
    (forward : RationalMap.Expressions (strips (layout.source corner.face).1).forward) :
    let J := Matrix.RationalFunctions.eval (environment (layout.sourcePoint corner.next)) forward.jacobian
    opposite (⟨(jet.first.tangent 1).re, (jet.first.tangent 1).im⟩ : Point Rational) =
      transform J (displacement (layout.sourcePoint corner.next) (layout.sourcePoint corner)) := by
  dsimp only
  rw [jet.tangent_finish forward, displacement_reverse, transform_opposite, opposite_opposite]

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
