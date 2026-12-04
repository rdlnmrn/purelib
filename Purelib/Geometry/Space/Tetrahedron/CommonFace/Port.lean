module

public import Purelib.Geometry.Space.Tetrahedron.CommonFace
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Bracket
import Purelib.Algebra.FiniteSum.Bijection

/-! # Exact sewing of two original mixed ports on a shared tetrahedral face -/

namespace Purelib.Geometry.Space.Tetrahedron.CommonFace

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Fin (Check)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.Interval.Bisection (Bracket)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

variable {first last : Fin 4 → Vector3 Rational}

/-- The two original port positions and sign groups agree through the checked common-face order.

The support condition requires each active original weight to belong to
the common face. The matching reads the actual weights and compares
labels only on the original active support.
-/
public structure PortMatch (face : CommonFace first last) (left right : Barycentric)
    (leftLabels rightLabels : Fin 4 → Bool) : Prop where
  /-- Weights outside the original shared support vanish. -/
  support : ∀ index, face.shared index = false → left.weight index = 0
  /-- Every original weight reads the matched original weight on the other cell. -/
  weights : ∀ index, left.weight index = right.weight (face.order.forward index)
  /-- Every active original vertex belongs to the same sign side in the two occurrences. -/
  labels : ∀ index, left.weight index ≠ 0 → leftLabels index = rightLabels (face.order.forward index)

set_option genInjectivity false in
/-- A port check reports agreement or the actual original slot with its unresolved incidence. -/
public inductive PortCheck (face : CommonFace first last) (left right : Barycentric)
    (leftLabels rightLabels : Fin 4 → Bool) where
  /-- Both original ports match with the support and sign order of their actual common face. -/
  | paired (matched : PortMatch face left right leftLabels rightLabels)
  /-- The first port has nonzero weight at an original vertex outside the common face. -/
  | offFirst (index : Fin 4) (outside : face.shared index = false) (active : left.weight index ≠ 0)
  /-- The second port has nonzero weight at the matched original vertex outside the common face. -/
  | offLast (index : Fin 4) (outside : face.shared index = false)
      (active : right.weight (face.order.forward index) ≠ 0)
  /-- The two original port weights differ at the recorded matched vertex. -/
  | unequalWeights (index : Fin 4) (different : left.weight index ≠ right.weight (face.order.forward index))
  /-- A common active original weight has different sign-side owners. -/
  | unequalLabels (index : Fin 4) (active : left.weight index ≠ 0)
      (different : leftLabels index ≠ rightLabels (face.order.forward index))

/-- Check the two displayed original ports on their actual common face.

The bounded search preserves the original first index and the original
match into the second tetrahedron. Checking support first distinguishes
a port outside the face from a differing occurrence on that same face.
-/
public def checkPorts (face : CommonFace first last) (left right : Barycentric)
    (leftLabels rightLabels : Fin 4 → Bool) : PortCheck face left right leftLabels rightLabels := by
  let leftSupport := Check.check (fun index => face.shared index = false → left.weight index = 0)
  let rightSupport := Check.check (fun index =>
    face.shared index = false → right.weight (face.order.forward index) = 0)
  let weights := Check.check (fun index => left.weight index = right.weight (face.order.forward index))
  let labels := Check.check (fun index =>
    left.weight index ≠ 0 → leftLabels index = rightLabels (face.order.forward index))
  match leftSupport with
  | .invalid index failed =>
    if outside : face.shared index = false then
      exact .offFirst index outside (fun zero => failed (fun _ => zero))
    else exact (failed (fun shared => (outside shared).elim)).elim
  | .valid supported =>
    match rightSupport with
    | .invalid index failed =>
      if outside : face.shared index = false then
        exact .offLast index outside (fun zero => failed (fun _ => zero))
      else exact (failed (fun shared => (outside shared).elim)).elim
    | .valid _ =>
      match weights with
      | .invalid index failed => exact .unequalWeights index failed
      | .valid same =>
        match labels with
        | .valid ordered => exact .paired ⟨supported, same, ordered⟩
        | .invalid index failed =>
          if zero : left.weight index = 0 then
            exact (failed (fun nonzero => (nonzero zero).elim)).elim
          else exact .unequalLabels index zero (fun equal => failed (fun _ => equal))

namespace PortMatch

variable {face : CommonFace first last} {left right : Barycentric}
  {leftLabels rightLabels : Fin 4 → Bool}

/-- A retained active port weight selects the same original spatial vertex on each cell. -/
public theorem vertex_eq (matched : PortMatch face left right leftLabels rightLabels)
    (index : Fin 4) (active : left.weight index ≠ 0) : first index = last (face.order.forward index) := by
  cases selected : face.shared index
  · exact (active (matched.support index selected)).elim
  · exact face.vertex_eq index selected

/-- A common reading at the actual vertices gives the same affine value in both original ports. -/
public theorem affine_eq (matched : PortMatch face left right leftLabels rightLabels)
    (level : Vector3 Rational → Rational) : left.affine (fun index => level (first index)) =
      right.affine (fun index => level (last index)) := by
  change sumFin (fun index => left.weight index * level (first index)) =
    sumFin (fun index => right.weight index * level (last index))
  calc
    _ = sumFin (fun index => right.weight (face.order.forward index) * level (last (face.order.forward index))) := by
      apply sumFin_congr
      intro index
      by_cases zero : left.weight index = 0
      · rw [← matched.weights index, zero, zero_mul, zero_mul]
      · rw [matched.vertex_eq index zero, matched.weights index]
    _ = _ := sumFin_bijection face.order (fun index => right.weight index * level (last index))

/-- The two retained port occurrences have exactly the same ambient position. -/
public theorem position_eq (matched : PortMatch face left right leftLabels rightLabels) :
    left.position first = right.position last :=
  Vector3.ext (matched.affine_eq Vector3.t) (matched.affine_eq Vector3.r) (matched.affine_eq Vector3.s)

/-- Both actual normalized spatial endpoints agree in their original sign-group order. -/
public theorem endpoints (matched : PortMatch face left right leftLabels rightLabels)
    (leftMixed : left.Mixed leftLabels) (rightMixed : right.Mixed rightLabels) :
    let before := left.fiber leftLabels leftMixed
    let after := right.fiber rightLabels rightMixed
    before.first.position first = after.first.position last ∧ before.last.position first = after.last.position last :=
  Barycentric.fiber_position_agrees face.order matched.weights matched.labels leftMixed rightMixed
    first last matched.vertex_eq

/-- Both occurrences retain identical clock bounds and endpoint observations at every finite request.

Exact port support and the common original level identify the same
oriented physical fiber. Each local bracket retains its own owner.
-/
public theorem brackets_eq (matched : PortMatch face left right leftLabels rightLabels)
    (leftMixed : left.Mixed leftLabels) (rightMixed : right.Mixed rightLabels)
    (level : Vector3 Rational → Rational)
    (leftNegative : level ((left.fiber leftLabels leftMixed).first.position first) < 0)
    (leftPositive : 0 < level ((left.fiber leftLabels leftMixed).last.position first))
    (rightNegative : level ((right.fiber rightLabels rightMixed).first.position last) < 0)
    (rightPositive : 0 < level ((right.fiber rightLabels rightMixed).last.position last)) (depth : Nat) :
    let before := Bracket.latest (((left.fiber leftLabels leftMixed).bracket first level
      leftNegative leftPositive).refine depth)
    let after := Bracket.latest (((right.fiber rightLabels rightMixed).bracket last level
      rightNegative rightPositive).refine depth)
    before.interval = after.interval ∧ before.lowerValue = after.lowerValue ∧ before.upperValue = after.upperValue :=
  Fiber.sharedBracket_agrees face.order matched.weights matched.labels leftMixed rightMixed first last
    matched.vertex_eq level leftNegative leftPositive rightNegative rightPositive depth

end PortMatch

end Purelib.Geometry.Space.Tetrahedron.CommonFace
