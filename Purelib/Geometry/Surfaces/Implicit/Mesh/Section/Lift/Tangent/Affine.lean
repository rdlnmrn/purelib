module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Tangent.Frame
public import Purelib.Geometry.Surfaces.Implicit.Jet.Transversal
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Rat.Fraction.Field
public import Purelib.Geometry.Space.Tetrahedron.Fiber.Tangent
import Purelib.Tactic.Ring

/-! # Anchoring the actual transversal tangent to the original affine face -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_congr sumFin_mul_left sumFin_sub)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Field
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}

/-- The exact affine edge in one original local face parameter direction. -/
public def affineTangent (lifted : FaceLift prepared face weights) (direction : Fin 2) : Vector3 Rational :=
  ((lifted.corners direction.succ).position lifted.vertices).sub ((lifted.corners 0).position lifted.vertices)

/-- The derivative of the actual terminal-minus-initial native fiber direction along the original face. -/
public def clockTangent (lifted : FaceLift prepared face weights) (direction : Fin 2) : Vector3 Rational :=
  (lifted.chartTangent direction 1).sub (lifted.chartTangent direction 0)

/-- At the original mixed point all fixed-clock weight reweighting factors become one. -/
private theorem fiberWeightSlope_atMass (lifted : FaceLift prepared face weights) (direction : Fin 2)
    (vertex : Fin 4) :
    let labels := lifted.readings.label
    let change := lifted.weightTangent direction
    let fiber := lifted.fiber
    lifted.point.fiberWeightSlope labels lifted.mixed (lifted.point.mass labels true) change vertex =
      change vertex - Barycentric.faceMassSlope change labels true *
        (fiber.last.weight vertex - fiber.first.weight vertex) := by
  intro labels change fiber
  let mass := lifted.point.mass labels true
  have firstMass : 1 - mass = lifted.point.mass labels false := by
    calc
      _ = (lifted.point.mass labels false + mass) - mass := by rw [lifted.point.mass_add]
      _ = _ := by ring1
  have factors : (if labels vertex then mass / lifted.point.mass labels true
      else (1 - mass) / lifted.point.mass labels false) = 1 := by
    cases original : labels vertex with
    | false =>
      rw [ite_eq_right Bool.false_ne_true, firstMass]
      rw [div_eq_mul_inv_direct, mul_inv_cancel _ lifted.mixed.1.ne']
    | true =>
      rw [ite_eq_left rfl]
      rw [div_eq_mul_inv_direct, mul_inv_cancel _ lifted.mixed.2.ne']
  rw [lifted.point.fiberWeightSlope_reweight labels lifted.mixed mass change (lifted.weightTangent_total direction)
    vertex, factors, Purelib.Data.Rat.Fraction.Field.one_mul]

/-- The fixed-clock derivative at the affine anchor differs from its true affine edge only along the native fiber. -/
public theorem chartTangent_atMass (lifted : FaceLift prepared face weights) (direction : Fin 2) :
    let labels := lifted.readings.label
    let rate := Barycentric.faceMassSlope (lifted.weightTangent direction) labels true
    lifted.chartTangent direction (lifted.point.mass labels true) =
      (lifted.affineTangent direction).sub (lifted.clockDirection.scale rate) := by
  intro labels rate
  let mass := lifted.point.mass labels true
  have component (values : Fin 4 → Rational) :
      lifted.point.fiberSlope labels lifted.mixed mass (lifted.weightTangent direction) values =
        ((lifted.corners direction.succ).affine values - (lifted.corners 0).affine values) -
          rate * (lifted.fiber.last.affine values - lifted.fiber.first.affine values) := by
    rw [Barycentric.fiberSlope_eq_weights]
    calc
      _ = sumFin (fun vertex =>
          ((lifted.corners direction.succ).weight vertex * values vertex -
            (lifted.corners 0).weight vertex * values vertex) -
          rate * (lifted.fiber.last.weight vertex * values vertex -
            lifted.fiber.first.weight vertex * values vertex)) := by
        apply sumFin_congr
        intro vertex
        rw [fiberWeightSlope_atMass lifted direction vertex, lifted.weightTangent_eq]
        unfold rate
        ring1
      _ = _ := by
        rw [sumFin_sub, sumFin_sub, sumFin_mul_left, sumFin_sub]
        rfl
  rw [lifted.chartTangent_eq, Barycentric.fiberTangent_coordinates, lifted.clockDirection_eq]
  unfold affineTangent
  exact Vector3.ext (component _) (component _) (component _)

/-- Varying the fixed clock adds the derivative of the same actual fiber displacement. -/
public theorem chartTangent_affineOffset (lifted : FaceLift prepared face weights)
    (direction : Fin 2) (time : Rational) :
    let labels := lifted.readings.label
    let rate := Barycentric.faceMassSlope (lifted.weightTangent direction) labels true
    lifted.chartTangent direction time =
      ((lifted.affineTangent direction).add
        ((lifted.clockTangent direction).scale (time - lifted.point.mass labels true))).sub
          (lifted.clockDirection.scale rate) := by
  intro labels rate
  let mass := lifted.point.mass labels true
  have affine := lifted.chartTangent_atMass direction
  have decomposition : lifted.chartTangent direction time =
      (lifted.chartTangent direction mass).add ((lifted.clockTangent direction).scale (time - mass)) := by
    rw [lifted.chartTangent_affine direction time, lifted.chartTangent_affine direction mass]
    unfold clockTangent
    apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub, Vector3.scale] <;> ring1
  rw [decomposition, affine]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub, Vector3.scale] <;> ring1

/-- Correcting a direction by the implicit gradient erases any displacement along the same original transversal. -/
private theorem tangent_sub_transversal (gradient transversal direction : Vector3 Rational) (offset : Rational)
    (regular : gradient.dot transversal ≠ 0) :
    Transversal.tangent gradient transversal (direction.sub (transversal.scale offset)) =
      Transversal.tangent gradient transversal direction := by
  let pivot := gradient.dot transversal
  have dot : gradient.dot (direction.sub (transversal.scale offset)) = gradient.dot direction - offset * pivot := by
    unfold pivot Vector3.dot Vector3.sub Vector3.scale
    ring1
  have ratio : (gradient.dot direction - offset * pivot) / pivot = gradient.dot direction / pivot - offset := by
    apply mul_right_cancel_of_ne regular
    calc
      _ = gradient.dot direction - offset * pivot := div_mul_cancel_of_ne _ _ regular
      _ = _ := by rw [sub_mul, div_mul_cancel_of_ne _ _ regular]
  rw [Transversal.tangent_eq, Transversal.tangent_eq, dot, ratio]
  apply Vector3.ext <;> dsimp only [Vector3.add, Vector3.sub, Vector3.scale] <;> ring1

/-- The actual corrected tangent is the projected affine edge plus the original signed clock correction.

The variation of the affine seed's clock only contributes an original
fiber component and is erased by the same gradient projection.
-/
public theorem correctedTangent_affineOffset (lifted : FaceLift prepared face weights) (gradient : Vector3 Rational)
    (regular : gradient.dot lifted.clockDirection ≠ 0) (direction : Fin 2) (time : Rational) :
    Transversal.tangent gradient lifted.clockDirection (lifted.chartTangent direction time) =
      Transversal.tangent gradient lifted.clockDirection ((lifted.affineTangent direction).add
        ((lifted.clockTangent direction).scale (time - lifted.point.mass lifted.readings.label true))) := by
  rw [lifted.chartTangent_affineOffset]
  exact tangent_sub_transversal _ _ _ _ regular

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
