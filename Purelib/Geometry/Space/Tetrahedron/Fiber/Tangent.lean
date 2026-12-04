module

public import Purelib.Geometry.Space.Tetrahedron.Fiber
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Tangents of complementary-face fibers

A signed change to the original four weights changes each face mass and
each affine numerator linearly. The normalized endpoint slope admits an
exact finite remainder with the actual ending mass as its denominator.
-/

namespace Purelib.Geometry.Space.Tetrahedron

open Purelib.Algebra.FiniteSum.Fin
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs (abs_mul_direct abs_neg_direct abs_of_nonnegative)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

namespace Fiber

/-- Select the original normalized endpoint on the indicated complementary face. -/
public def endpoint {labels : Fin 4 → Bool} (fiber : Fiber labels) (side : Bool) : Barycentric :=
  if side then fiber.last else fiber.first

/-- The false endpoint is the original first normalized point. -/
public theorem endpoint_false {labels : Fin 4 → Bool} (fiber : Fiber labels) :
    fiber.endpoint false = fiber.first :=
  (rfl)

/-- The true endpoint is the original last normalized point. -/
public theorem endpoint_true {labels : Fin 4 → Bool} (fiber : Fiber labels) :
    fiber.endpoint true = fiber.last :=
  (rfl)

end Fiber

namespace Barycentric

/-- Restrict a signed change of weight to the selected complementary face. -/
private def partChange (change : Fin 4 → Rational) (labels : Fin 4 → Bool) (side : Bool)
    (index : Fin 4) : Rational :=
  if labels index = side then change index else 0

/-- The directional change of the original mass on the selected face. -/
public def faceMassSlope (change : Fin 4 → Rational) (labels : Fin 4 → Bool) (side : Bool) : Rational :=
  sumFin (partChange change labels side)

/-- The unnormalized affine numerator on one of the original faces. -/
public def faceNumerator (weights : Fin 4 → Rational) (labels : Fin 4 → Bool) (side : Bool)
    (values : Fin 4 → Rational) : Rational :=
  sumFin (fun index => partChange weights labels side index * values index)

/-- The exact directional derivative of an affine reading at the normalized endpoint.

The original masked mass is the denominator. The change in that mass
subtracts the corresponding multiple of the original endpoint reading.
-/
public def faceSlope (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change values : Fin 4 → Rational) : Rational :=
  let reading := ((point.fiber labels mixed).endpoint side).affine values
  (faceNumerator change labels side values - reading * faceMassSlope change labels side) / point.mass labels side

/-- The original normalized derivative reads the signed numerator and its actual face mass. -/
public theorem faceSlope_eq (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change values : Fin 4 → Rational) :
    point.faceSlope labels mixed side change values =
      (faceNumerator change labels side values -
        ((point.fiber labels mixed).endpoint side).affine values * faceMassSlope change labels side) /
          point.mass labels side :=
  (rfl)

/-- Pointwise agreement of original vertex readings preserves the same normalized endpoint derivative. -/
public theorem faceSlope_congr_values (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change : Fin 4 → Rational) {first last : Fin 4 → Rational}
    (same : ∀ vertex, first vertex = last vertex) :
    point.faceSlope labels mixed side change first = point.faceSlope labels mixed side change last := by
  have numerator : faceNumerator change labels side first = faceNumerator change labels side last :=
    sumFin_congr (fun vertex => congrArg (fun value => partChange change labels side vertex * value) (same vertex))
  let endpoint := (point.fiber labels mixed).endpoint side
  have reading : endpoint.affine first = endpoint.affine last :=
    sumFin_congr (fun vertex => congrArg (fun value => endpoint.weight vertex * value) (same vertex))
  rw [faceSlope_eq, faceSlope_eq, numerator, reading]

/-- Each original mass is strictly positive when the base is mixed. -/
private theorem mass_positive (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (side : Bool) : 0 < point.mass labels side := by
  cases side
  · exact mixed.1
  · exact mixed.2

/-- The retained endpoint reads its exact original masked numerator divided by the same mass. -/
private theorem endpoint_mul_mass (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (side : Bool) (values : Fin 4 → Rational) :
    ((point.fiber labels mixed).endpoint side).affine values * point.mass labels side =
      faceNumerator point.weight labels side values := by
  change sumFin (fun index => ((point.fiber labels mixed).endpoint side).weight index * values index) *
    point.mass labels side = _
  rw [← sumFin_mul_right]
  apply sumFin_congr
  intro index
  have weight : ((point.fiber labels mixed).endpoint side).weight index =
      point.part labels side index / point.mass labels side := by
    cases side
    · rw [Fiber.endpoint_false]; exact point.fiber_first_weight labels mixed index
    · rw [Fiber.endpoint_true]; exact point.fiber_last_weight labels mixed index
  change _ = point.part labels side index * values index
  rw [weight]
  calc
    _ = ((point.part labels side index / point.mass labels side) * point.mass labels side) * values index := by ring1
    _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ (mass_positive point labels mixed side).ne']

/-- Restricting an affine weight increment retains the same original index and step. -/
private theorem part_at_step (point next : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (step : Rational) (change : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) (index : Fin 4) :
    next.part labels side index = point.part labels side index + step * partChange change labels side index := by
  unfold part partChange
  by_cases selected : labels index = side
  · rw [ite_eq_left selected, ite_eq_left selected, ite_eq_left selected, weight index]
  · rw [ite_eq_right selected, ite_eq_right selected, ite_eq_right selected, mul_zero, add_zero]

/-- Moving the original weights in a signed direction changes the face mass affinely. -/
public theorem mass_at_step (point next : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (step : Rational) (change : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) :
    next.mass labels side = point.mass labels side + step * faceMassSlope change labels side := by
  change sumFin (next.part labels side) =
    sumFin (point.part labels side) + step * sumFin (partChange change labels side)
  rw [← sumFin_mul_left, ← sumFin_add]
  exact sumFin_congr (part_at_step point next labels side step change weight)

/-- The masked numerator changes by the same affine weight increment. -/
private theorem numerator_at_step (point next : Barycentric) (labels : Fin 4 → Bool) (side : Bool)
    (step : Rational) (change values : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) :
    faceNumerator next.weight labels side values =
      faceNumerator point.weight labels side values + step * faceNumerator change labels side values := by
  unfold faceNumerator
  rw [← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro index
  change next.part labels side index * values index =
    point.part labels side index * values index + step * (partChange change labels side index * values index)
  rw [part_at_step point next labels side step change weight index]
  ring1

/-- The normalized endpoint has an exact quadratic remainder for a finite affine weight step.

The affine readings are of the two original recovered endpoints. The
remainder uses the same initial slope and the actual final face mass.
-/
public theorem faceSlope_remainder (point next : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (nextMixed : next.Mixed labels) (side : Bool)
    (step : Rational) (change values : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) :
    ((next.fiber labels nextMixed).endpoint side).affine values -
        ((point.fiber labels mixed).endpoint side).affine values -
          step * point.faceSlope labels mixed side change values =
      -(step ^ 2 * faceMassSlope change labels side * point.faceSlope labels mixed side change values) /
        next.mass labels side := by
  let reading := ((point.fiber labels mixed).endpoint side).affine values
  let nextReading := ((next.fiber labels nextMixed).endpoint side).affine values
  let mass := point.mass labels side
  let nextMass := next.mass labels side
  let massSlope := faceMassSlope change labels side
  let numerator := faceNumerator point.weight labels side values
  let numeratorSlope := faceNumerator change labels side values
  let slope := point.faceSlope labels mixed side change values
  have mass_eq : nextMass = mass + step * massSlope := mass_at_step point next labels side step change weight
  have read_eq : reading * mass = numerator := endpoint_mul_mass point labels mixed side values
  have next_eq : nextReading * nextMass = numerator + step * numeratorSlope :=
    (endpoint_mul_mass next labels nextMixed side values).trans
      (numerator_at_step point next labels side step change values weight)
  have slope_eq : slope * mass = numeratorSlope - reading * massSlope :=
    Fraction.Field.div_mul_cancel_of_ne _ _ (mass_positive point labels mixed side).ne'
  have nonzero : nextMass ≠ 0 := (mass_positive next labels nextMixed side).ne'
  change (nextReading - reading - step * slope) = -(step ^ 2 * massSlope * slope) / nextMass
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = nextReading * nextMass - (reading + step * slope) * nextMass := by ring1
    _ = numerator + step * numeratorSlope - (reading + step * slope) * (mass + step * massSlope) := by
      rw [next_eq, mass_eq]
    _ = numerator - reading * mass + step * (numeratorSlope - reading * massSlope - slope * mass) -
        step ^ 2 * massSlope * slope := by ring1
    _ = -(step ^ 2 * massSlope * slope) := by rw [read_eq, slope_eq]; ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm

/-- The exact normalized endpoint secant is the initial differential times the original mass ratio.

The affine step is measured in the original tetrahedral weights. Both
normalized endpoints and the two masses are those of the same labeled
face. The identity applies to every original affine value table.
-/
public theorem faceSlope_secant (point next : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (nextMixed : next.Mixed labels) (side : Bool)
    (step : Rational) (change values : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) :
    ((next.fiber labels nextMixed).endpoint side).affine values -
        ((point.fiber labels mixed).endpoint side).affine values =
      (point.mass labels side / next.mass labels side) * (step * point.faceSlope labels mixed side change values) := by
  let gap := ((next.fiber labels nextMixed).endpoint side).affine values -
    ((point.fiber labels mixed).endpoint side).affine values
  let mass := point.mass labels side
  let nextMass := next.mass labels side
  let slope := point.faceSlope labels mixed side change values
  let massSlope := faceMassSlope change labels side
  have nextNonzero : nextMass ≠ 0 := (mass_positive next labels nextMixed side).ne'
  have nextMass_eq : nextMass = mass + step * massSlope := mass_at_step point next labels side step change weight
  have remainder : gap - step * slope = -(step ^ 2 * massSlope * slope) / nextMass :=
    faceSlope_remainder point next labels mixed nextMixed side step change values weight
  change gap = (mass / nextMass) * (step * slope)
  apply Fraction.Field.mul_right_cancel_of_ne nextNonzero
  calc
    _ = (gap - step * slope) * nextMass + (step * slope) * nextMass := by ring1
    _ = -(step ^ 2 * massSlope * slope) + (step * slope) * (mass + step * massSlope) := by
      rw [remainder, Fraction.Field.div_mul_cancel_of_ne _ _ nextNonzero, nextMass_eq]
    _ = mass * (step * slope) := by ring1
    _ = ((mass / nextMass) * nextMass) * (step * slope) := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ nextNonzero]
    _ = _ := by ring1

/-- The exact endpoint remainder factors through the observed mass and endpoint changes.

The denominator is the original initial mass. This factorization gives
a quadratic error from separate first-order bounds on the two changes.
-/
public theorem faceSlope_remainder_eq_displacement (point next : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (nextMixed : next.Mixed labels) (side : Bool)
    (step : Rational) (change values : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) :
    let gap := ((next.fiber labels nextMixed).endpoint side).affine values -
      ((point.fiber labels mixed).endpoint side).affine values
    gap - step * point.faceSlope labels mixed side change values =
      -((next.mass labels side - point.mass labels side) * gap) / point.mass labels side := by
  let gap := ((next.fiber labels nextMixed).endpoint side).affine values -
    ((point.fiber labels mixed).endpoint side).affine values
  let mass := point.mass labels side
  let nextMass := next.mass labels side
  let slope := step * point.faceSlope labels mixed side change values
  have nextNonzero : nextMass ≠ 0 := (mass_positive next labels nextMixed side).ne'
  have nonzero : mass ≠ 0 := (mass_positive point labels mixed side).ne'
  have secant : gap = (mass / nextMass) * slope :=
    faceSlope_secant point next labels mixed nextMixed side step change values weight
  have crossed : gap * nextMass = mass * slope := by
    calc
      _ = ((mass / nextMass) * slope) * nextMass := congrArg (· * nextMass) secant
      _ = ((mass / nextMass) * nextMass) * slope := by ring1
      _ = _ := by rw [Fraction.Field.div_mul_cancel_of_ne _ _ nextNonzero]
  change gap - slope = -((nextMass - mass) * gap) / mass
  apply Fraction.Field.mul_right_cancel_of_ne nonzero
  calc
    _ = mass * gap - mass * slope := by ring1
    _ = -((nextMass - mass) * gap) := by rw [← crossed]; ring1
    _ = _ := (Fraction.Field.div_mul_cancel_of_ne _ _ nonzero).symm

/-- The actual endpoint linearization error is paid by the two changes and a positive original mass floor. -/
public theorem faceSlope_remainder_abs_le (point next : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (nextMixed : next.Mixed labels) (side : Bool)
    (step : Rational) (change values : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index)
    (floor massBudget endpointBudget : Rational) (positive : 0 < floor) (floor_le : floor ≤ point.mass labels side)
    (massGap : Fraction.abs (next.mass labels side - point.mass labels side) ≤ massBudget)
    (endpointGap : Fraction.abs (((next.fiber labels nextMixed).endpoint side).affine values -
      ((point.fiber labels mixed).endpoint side).affine values) ≤ endpointBudget) :
    Fraction.abs (((next.fiber labels nextMixed).endpoint side).affine values -
        ((point.fiber labels mixed).endpoint side).affine values -
          step * point.faceSlope labels mixed side change values) ≤ massBudget * endpointBudget / floor := by
  let gap := ((next.fiber labels nextMixed).endpoint side).affine values -
    ((point.fiber labels mixed).endpoint side).affine values
  let massChange := next.mass labels side - point.mass labels side
  let mass := point.mass labels side
  have massPositive : 0 < mass := positive.trans_le floor_le
  have remainder : gap - step * point.faceSlope labels mixed side change values = -(massChange * gap) / mass :=
    faceSlope_remainder_eq_displacement point next labels mixed nextMixed side step change values weight
  have absolute : Fraction.abs (-(massChange * gap) / mass) =
      (Fraction.abs massChange * Fraction.abs gap) / mass := by
    rw [Fraction.Field.div_eq_mul_inv_direct, abs_mul_direct, abs_neg_direct, abs_mul_direct,
      abs_of_nonnegative (Field.inv_pos_direct massPositive).le, ← Fraction.Field.div_eq_mul_inv_direct]
  have massNonnegative := (Arithmetic.abs_nonneg_direct massChange).trans massGap
  have endpointNonnegative := (Arithmetic.abs_nonneg_direct gap).trans endpointGap
  have product := Arithmetic.mul_le_mul_direct massGap endpointGap (Arithmetic.abs_nonneg_direct gap) massNonnegative
  change Fraction.abs (gap - step * point.faceSlope labels mixed side change values) ≤ _
  rw [remainder, absolute]
  exact (Field.divide_mono product massPositive).trans
    (Field.div_le_div_of_nonneg_left_direct (Arithmetic.mul_nonneg_direct massNonnegative endpointNonnegative)
      positive floor_le)

/-- The directional derivative of an original affine reading at a fixed fiber clock. -/
public def fiberSlope (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change values : Fin 4 → Rational) : Rational :=
  (1 - time) * point.faceSlope labels mixed false change values +
    time * point.faceSlope labels mixed true change values

/-- The fixed-clock tangent reading is the exact weighted combination of its two original endpoint slopes. -/
public theorem fiberSlope_eq (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change values : Fin 4 → Rational) :
    point.fiberSlope labels mixed time change values =
      (1 - time) * point.faceSlope labels mixed false change values +
        time * point.faceSlope labels mixed true change values :=
  (rfl)

/-- Pointwise agreement at the same original vertices preserves the fixed-clock slope. -/
public theorem fiberSlope_congr_values (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change : Fin 4 → Rational) {first last : Fin 4 → Rational}
    (same : ∀ vertex, first vertex = last vertex) :
    point.fiberSlope labels mixed time change first = point.fiberSlope labels mixed time change last := by
  rw [fiberSlope_eq, fiberSlope_eq, faceSlope_congr_values point labels mixed false change same,
    faceSlope_congr_values point labels mixed true change same]

/-- At a fixed time, the remainder is the same weighted combination of the two endpoint remainders. -/
public theorem fiberSlope_remainder (point next : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (nextMixed : next.Mixed labels)
    (time : Rational) (lower : 0 ≤ time) (upper : time ≤ 1)
    (step : Rational) (change values : Fin 4 → Rational)
    (weight : ∀ index, next.weight index = point.weight index + step * change index) :
    ((next.fiber labels nextMixed).atTime time lower upper).affine values -
        ((point.fiber labels mixed).atTime time lower upper).affine values -
          step * point.fiberSlope labels mixed time change values =
      (1 - time) * (-(step ^ 2 * faceMassSlope change labels false *
        point.faceSlope labels mixed false change values) / next.mass labels false) +
      time * (-(step ^ 2 * faceMassSlope change labels true *
        point.faceSlope labels mixed true change values) / next.mass labels true) := by
  rw [Fiber.atTime_affine, Fiber.atTime_affine]
  have first := faceSlope_remainder point next labels mixed nextMixed false step change values weight
  have last := faceSlope_remainder point next labels mixed nextMixed true step change values weight
  rw [Fiber.endpoint_false, Fiber.endpoint_false] at first
  rw [Fiber.endpoint_true, Fiber.endpoint_true] at last
  rw [← first, ← last]
  unfold fiberSlope
  ring1

/-- The directional derivative of an original normalized face weight. -/
private def faceWeightSlope (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change : Fin 4 → Rational) (vertex : Fin 4) : Rational :=
  (partChange change labels side vertex -
    ((point.fiber labels mixed).endpoint side).weight vertex * faceMassSlope change labels side) /
      point.mass labels side

/-- Each endpoint slope reads the original directional weights against the same value bank. -/
private theorem faceSlope_eq_weights (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change values : Fin 4 → Rational) :
    point.faceSlope labels mixed side change values =
      sumFin (fun vertex => point.faceWeightSlope labels mixed side change vertex * values vertex) := by
  unfold faceSlope faceWeightSlope faceNumerator
  let endpoint := (point.fiber labels mixed).endpoint side
  let mass := point.mass labels side
  let slope := faceMassSlope change labels side
  change (sumFin (fun i => partChange change labels side i * values i) -
      sumFin (fun i => endpoint.weight i * values i) * slope) * mass⁻¹ = _
  rewrite [← sumFin_mul_right, ← sumFin_sub, ← sumFin_mul_right]
  apply sumFin_congr
  intro vertex
  change ((partChange change labels side vertex * values vertex) -
      (endpoint.weight vertex * values vertex) * slope) * mass⁻¹ =
    ((partChange change labels side vertex - endpoint.weight vertex * slope) * mass⁻¹) * values vertex
  ring1

/-- The derivative weight at a fixed clock uses the same two endpoint slopes. -/
public def fiberWeightSlope (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change : Fin 4 → Rational) (vertex : Fin 4) : Rational :=
  (1 - time) * point.faceWeightSlope labels mixed false change vertex +
    time * point.faceWeightSlope labels mixed true change vertex

/-- Every original fixed-clock reading is the same weighted sum of directional weights. -/
public theorem fiberSlope_eq_weights (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change values : Fin 4 → Rational) :
    point.fiberSlope labels mixed time change values =
      sumFin (fun vertex => point.fiberWeightSlope labels mixed time change vertex * values vertex) := by
  unfold fiberSlope fiberWeightSlope
  rewrite [faceSlope_eq_weights, faceSlope_eq_weights, ← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
  apply sumFin_congr
  intro vertex
  ring1

/-- The derivative weights of a normalized endpoint sum to zero. -/
private theorem faceWeightSlope_total (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change : Fin 4 → Rational) :
    sumFin (point.faceWeightSlope labels mixed side change) = 0 := by
  let endpoint := (point.fiber labels mixed).endpoint side
  let mass := point.mass labels side
  let slope := faceMassSlope change labels side
  change sumFin (fun i => (partChange change labels side i - endpoint.weight i * slope) * mass⁻¹) = 0
  rewrite [sumFin_mul_right, sumFin_sub, sumFin_mul_right, endpoint.total]
  change (slope - 1 * slope) * mass⁻¹ = 0
  ring1

/-- The derivative weights of a fixed-clock reading preserve the full barycentric total. -/
public theorem fiberWeightSlope_total (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change : Fin 4 → Rational) :
    sumFin (point.fiberWeightSlope labels mixed time change) = 0 := by
  unfold fiberWeightSlope
  rewrite [sumFin_add, sumFin_mul_left, sumFin_mul_left, faceWeightSlope_total, faceWeightSlope_total]
  ring1

/-- The signed changes in the two complementary masses sum to the original total change. -/
private theorem faceMassSlope_add (labels : Fin 4 → Bool) (change : Fin 4 → Rational) :
    faceMassSlope change labels false + faceMassSlope change labels true = sumFin change := by
  unfold faceMassSlope
  rewrite [← sumFin_add]
  apply sumFin_congr
  intro vertex
  unfold partChange
  cases labels vertex
  · exact add_zero _
  · exact zero_add _

/-- A derivative weight off the original face vanishes. -/
private theorem faceWeightSlope_off (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (side : Bool) (change : Fin 4 → Rational) (vertex : Fin 4) (off : labels vertex ≠ side) :
    point.faceWeightSlope labels mixed side change vertex = 0 := by
  unfold faceWeightSlope partChange
  rewrite [ite_eq_right off]
  have zero : ((point.fiber labels mixed).endpoint side).weight vertex = 0 := by
    cases side
    · rw [Fiber.endpoint_false, point.fiber_first_weight]
      change (if labels vertex = false then point.weight vertex else 0) / point.mass labels false = 0
      rw [ite_eq_right off, Fraction.Field.zero_div_direct]
    · rw [Fiber.endpoint_true, point.fiber_last_weight]
      change (if labels vertex = true then point.weight vertex else 0) / point.mass labels true = 0
      rw [ite_eq_right off, Fraction.Field.zero_div_direct]
  rw [zero, zero_mul, sub_self, Fraction.Field.zero_div_direct]

/-- A fixed-clock tangent projects off the clock direction and rescales the two face parts.

The original direction has total weight zero. Subtracting its true-mass
variation times the same original fiber direction makes both complementary
parts have total zero before applying their respective clock factors.
-/
public theorem fiberWeightSlope_reweight (point : Barycentric) (labels : Fin 4 → Bool)
    (mixed : point.Mixed labels) (time : Rational) (change : Fin 4 → Rational)
    (total : sumFin change = 0) (vertex : Fin 4) :
    let fiber := point.fiber labels mixed
    point.fiberWeightSlope labels mixed time change vertex =
      (if labels vertex then time / point.mass labels true else (1 - time) / point.mass labels false) *
        (change vertex - faceMassSlope change labels true *
          (fiber.last.weight vertex - fiber.first.weight vertex)) := by
  let fiber := point.fiber labels mixed
  let rate := faceMassSlope change labels true
  have falseRate : faceMassSlope change labels false = -rate := by
    have both := (faceMassSlope_add labels change).trans total
    calc
      _ = faceMassSlope change labels false + rate - rate := by ring1
      _ = -rate := by rw [both, zero_sub]
  change point.fiberWeightSlope labels mixed time change vertex =
    (if labels vertex then time / point.mass labels true else (1 - time) / point.mass labels false) *
      (change vertex - rate * (fiber.last.weight vertex - fiber.first.weight vertex))
  unfold fiberWeightSlope
  cases label : labels vertex with
  | false =>
    have off : labels vertex ≠ true := fun other => Bool.false_ne_true (label.symm.trans other)
    rw [faceWeightSlope_off point labels mixed true change vertex off]
    unfold faceWeightSlope partChange
    rw [ite_eq_left label, Fiber.endpoint_false, fiber.last_off vertex label, falseRate]
    change (1 - time) * ((change vertex - fiber.first.weight vertex * -rate) / point.mass labels false) +
      time * 0 = ((1 - time) / point.mass labels false) *
        (change vertex - rate * (0 - fiber.first.weight vertex))
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  | true =>
    have off : labels vertex ≠ false := fun other => Bool.false_ne_true (other.symm.trans label)
    rw [faceWeightSlope_off point labels mixed false change vertex off]
    unfold faceWeightSlope partChange
    rw [ite_eq_left label, Fiber.endpoint_true, fiber.first_off vertex label]
    change (1 - time) * 0 + time * ((change vertex - fiber.last.weight vertex * rate) / point.mass labels true) =
      (time / point.mass labels true) * (change vertex - rate * (fiber.last.weight vertex - 0))
    simp only [Fraction.Field.div_eq_mul_inv_direct]
    ring1

/-- Read the spatial tangent in the original three vertex-coordinate banks at a fixed clock. -/
public def fiberTangent (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change : Fin 4 → Rational) (vertices : Fin 4 → Vector3 Rational) : Vector3 Rational :=
  ⟨point.fiberSlope labels mixed time change (fun index => (vertices index).t),
    point.fiberSlope labels mixed time change (fun index => (vertices index).r),
    point.fiberSlope labels mixed time change (fun index => (vertices index).s)⟩

/-- The spatial tangent has the same signed endpoint derivatives in each original coordinate. -/
public theorem fiberTangent_coordinates (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change : Fin 4 → Rational) (vertices : Fin 4 → Vector3 Rational) :
    point.fiberTangent labels mixed time change vertices =
      ⟨point.fiberSlope labels mixed time change (fun index => (vertices index).t),
        point.fiberSlope labels mixed time change (fun index => (vertices index).r),
        point.fiberSlope labels mixed time change (fun index => (vertices index).s)⟩ :=
  (rfl)

/-- The exact fixed-clock differential is linear in the original tetrahedral weight direction.

The masked masses and affine numerators both use the original same
weights. The same unchanged normalization denominators give linearity
of both normalized endpoint differentials.
-/
public theorem fiberTangent_linear (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change first last : Fin 4 → Rational) (firstScale lastScale : Rational)
    (combined : ∀ vertex, change vertex = firstScale * first vertex + lastScale * last vertex)
    (vertices : Fin 4 → Vector3 Rational) :
    point.fiberTangent labels mixed time change vertices =
      ((point.fiberTangent labels mixed time first vertices).scale firstScale).add
        ((point.fiberTangent labels mixed time last vertices).scale lastScale) := by
  have part (side : Bool) (vertex : Fin 4) :
      partChange change labels side vertex =
        firstScale * partChange first labels side vertex + lastScale * partChange last labels side vertex := by
    unfold partChange
    by_cases selected : labels vertex = side
    · rw [ite_eq_left selected, ite_eq_left selected, ite_eq_left selected, combined]
    · rw [ite_eq_right selected, ite_eq_right selected, ite_eq_right selected, mul_zero, mul_zero, add_zero]
  have mass (side : Bool) : faceMassSlope change labels side =
      firstScale * faceMassSlope first labels side + lastScale * faceMassSlope last labels side := by
    unfold faceMassSlope
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    exact sumFin_congr (part side)
  have numerator (side : Bool) (values : Fin 4 → Rational) : faceNumerator change labels side values =
      firstScale * faceNumerator first labels side values + lastScale * faceNumerator last labels side values := by
    unfold faceNumerator
    rw [← sumFin_mul_left, ← sumFin_mul_left, ← sumFin_add]
    apply sumFin_congr
    intro vertex
    rw [part]
    ring1
  have endpoint (side : Bool) (values : Fin 4 → Rational) :
      point.faceSlope labels mixed side change values =
        firstScale * point.faceSlope labels mixed side first values +
          lastScale * point.faceSlope labels mixed side last values := by
    rw [faceSlope_eq, faceSlope_eq, faceSlope_eq, numerator, mass]
    repeat rewrite [Fraction.Field.div_eq_mul_inv_direct]
    ring1
  have scalar (values : Fin 4 → Rational) : point.fiberSlope labels mixed time change values =
      firstScale * point.fiberSlope labels mixed time first values +
        lastScale * point.fiberSlope labels mixed time last values := by
    rw [fiberSlope_eq, fiberSlope_eq, fiberSlope_eq, endpoint false, endpoint true]
    ring1
  exact Vector3.ext (scalar (fun index => (vertices index).t))
    (scalar (fun index => (vertices index).r)) (scalar (fun index => (vertices index).s))

/-- At a fixed original face point, the tangent varies affinely in the original fiber clock. -/
public theorem fiberTangent_affine (point : Barycentric) (labels : Fin 4 → Bool) (mixed : point.Mixed labels)
    (time : Rational) (change : Fin 4 → Rational) (vertices : Fin 4 → Vector3 Rational) :
    point.fiberTangent labels mixed time change vertices =
      ((point.fiberTangent labels mixed 0 change vertices).scale (1 - time)).add
        ((point.fiberTangent labels mixed 1 change vertices).scale time) := by
  apply Vector3.ext <;> dsimp only [fiberTangent, fiberSlope, Vector3.scale, Vector3.add] <;> ring1

end Barycentric

end Purelib.Geometry.Space.Tetrahedron
