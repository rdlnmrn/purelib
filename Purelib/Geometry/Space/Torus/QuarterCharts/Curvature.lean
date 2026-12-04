module

public import Purelib.Geometry.Space.Torus.Curvature
public import Purelib.Geometry.Space.Torus.QuarterCharts
public import Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod.Quadrature
import Purelib.Geometry.Gaussian.UnitCircle.Stereographic.Tangent
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Integration.Partition.Interval.Reading
import Purelib.Data.List.Rat.Linear
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Exact signed Gaussian area readings on the original torus quarter squares -/

namespace Purelib.Geometry.Space.Torus.QuarterCharts

open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Data.Gaussian
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Gaussian.UnitCircle
open Quarter (UnitCircuitQuarter unitCircuitMultiplier)
open Polygon (quarterPoint)
open Purelib.Geometry.Surfaces
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Integration.Partition renaming Interval → Cell
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond

/-- The rational speed of the original stereographic quarter clock. -/
public def speed (time : Rational) : Rational := (Stereographic.Tangent.logarithmicVelocity time).im

/-- The original rational quarter speed is positive on its complete closed chart interval. -/
public theorem speed_pos (time : Rational) (low : 0 ≤ time) (high : time ≤ 1) : 0 < speed time :=
  (show (0 : Rational) < 1 by decide +kernel).trans_le
    (Stereographic.Tangent.logarithmicVelocity_im_ge_one time low high)

/-- Rotate the original proven stereographic velocity into the actual selected quarter. -/
private def quarterVelocity (quarter : UnitCircuitQuarter) (time : Rational) : Basic.Canonical :=
  unitCircuitMultiplier quarter * Stereographic.Tangent.velocity time

/-- The original rotated velocity is the right-angle tangent of the same quarter point times its speed. -/
private theorem quarterVelocity_read (quarter : UnitCircuitQuarter) (time : Rational) :
    let original := (quarterPoint quarter time).value
    quarterVelocity quarter time = ⟨-speed time * original.im, speed time * original.re⟩ := by
  unfold quarterVelocity
  rw [Stereographic.Tangent.velocity_eq_point_mul, ← mul_assoc]
  change (quarterPoint quarter time).value * Stereographic.Tangent.logarithmicVelocity time = _
  apply Basic.Canonical.ext
  · rw [Basic.mul_re, Stereographic.Tangent.logarithmicVelocity_real]
    change _ = -((Stereographic.Tangent.logarithmicVelocity time).im) * (quarterPoint quarter time).value.im
    ring1
  · rw [Basic.mul_im, Stereographic.Tangent.logarithmicVelocity_real]
    change _ = (Stereographic.Tangent.logarithmicVelocity time).im * (quarterPoint quarter time).value.re
    ring1

/-- The longitude velocity of the actual chart with its profile parameter fixed. -/
public def longitudeVelocity (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) : Vector3 Rational :=
  let radius := profileRadius radii (quarterPoint quarters.2 time.y)
  let value := quarterVelocity quarters.1 time.x
  ⟨radius * value.re, radius * value.im, 0⟩

/-- The profile velocity of the actual chart with its longitude parameter fixed. -/
public def profileVelocity (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) : Vector3 Rational :=
  let longitude := (quarterPoint quarters.1 time.x).value
  let value := quarterVelocity quarters.2 time.y
  ⟨radii.minor * value.re * longitude.re, radii.minor * value.re * longitude.im, radii.minor * value.im⟩

/-- The two original chart velocities are positive-speed scalings of the corresponding original unit tangents. -/
public theorem velocities_eq (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) :
    let longitude := quarterPoint quarters.1 time.x
    let profile := quarterPoint quarters.2 time.y
    longitudeVelocity radii quarters time =
      Vector3.scale (profileRadius radii profile * speed time.x) (longitudeTangent longitude) ∧
    profileVelocity radii quarters time =
      Vector3.scale (radii.minor * speed time.y) (profileTangent longitude profile) := by
  constructor
  · dsimp only [longitudeVelocity]
    rw [quarterVelocity_read]
    apply Vector3.ext <;> dsimp only [longitudeTangent, Vector3.scale] <;> ring1
  · dsimp only [profileVelocity]
    rw [quarterVelocity_read]
    apply Vector3.ext <;> dsimp only [profileTangent, Vector3.scale] <;> ring1

/-- The finite tangent remainder of one actual rotated quarter circle. -/
private def quarterRemainder (quarter : UnitCircuitQuarter) (time delta : Rational) : Basic.Canonical :=
  (quarterPoint quarter (time + delta)).value - (quarterPoint quarter time).value -
    Stereographic.Tangent.increment delta * quarterVelocity quarter time

/-- Rotation keeps the original rational circle's squared tangent remainder. -/
private theorem quarterRemainder_bound (quarter : UnitCircuitQuarter) (time delta : Rational) :
    Norm.Basic.normSq (quarterRemainder quarter time delta) ≤ 4 * delta ^ 4 := by
  have rotated : quarterRemainder quarter time delta = unitCircuitMultiplier quarter *
      (Stereographic.unitQuarterPoint (time + delta) - Stereographic.unitQuarterPoint time -
        Stereographic.Tangent.increment delta * Stereographic.Tangent.velocity time) := by
    dsimp only [quarterRemainder, quarterPoint, quarterVelocity]
    ring1
  rw [rotated, Norm.Basic.normSq_mul, Quarter.unitCircuitMultiplier_unit, Fraction.Field.one_mul]
  exact Stereographic.Tangent.remainder_normSq_le time delta

/-- The longitude velocity has a quadratic remainder at the actual original quarter-chart positions.

Only the longitude changes. The same original profile radius multiplies
both the embedded circle's velocity and its finite tangent remainder.
-/
public theorem longitudeRemainder_bound (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) (delta : Rational) :
    let next := (position radii quarters ⟨time.x + delta, time.y⟩).val
    let base := (position radii quarters time).val
    let remainder := (next.sub base).sub (Vector3.scale delta (longitudeVelocity radii quarters time))
    remainder.quadrance ≤ 4 * profileRadius radii (quarterPoint quarters.2 time.y) ^ 2 * delta ^ 4 := by
  let radius := profileRadius radii (quarterPoint quarters.2 time.y)
  let native := quarterRemainder quarters.1 time.x delta
  let next := (position radii quarters ⟨time.x + delta, time.y⟩).val
  let base := (position radii quarters time).val
  let remainder := (next.sub base).sub (Vector3.scale delta (longitudeVelocity radii quarters time))
  have read : remainder = ⟨radius * native.re, radius * native.im, 0⟩ := by
    dsimp only [remainder, next, base]
    rw [position_value, position_value]
    apply Vector3.ext <;>
      dsimp only [Vector3.sub, Vector3.scale, Torus.position, longitudeVelocity, radius, native, quarterRemainder] <;>
      (try simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
        Stereographic.Tangent.increment]) <;> ring1
  change remainder.quadrance ≤ _
  calc
    _ = radius ^ 2 * Norm.Basic.normSq native := by
      rw [read]
      dsimp only [Vector3.quadrance, Vector3.dot, Norm.Basic.normSq]
      ring1
    _ ≤ radius ^ 2 * (4 * delta ^ 4) := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (quarterRemainder_bound quarters.1 time.x delta) (Arithmetic.sq_nonneg_direct radius)
    _ = _ := by dsimp only [radius]; ring1

/-- The profile velocity has a quadratic remainder at the actual original quarter-chart positions.

Only the profile changes. Longitude stays a unit direction and the same
original minor radius scales the two coordinates of the profile remainder.
-/
public theorem profileRemainder_bound (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) (delta : Rational) :
    let next := (position radii quarters ⟨time.x, time.y + delta⟩).val
    let base := (position radii quarters time).val
    let remainder := (next.sub base).sub (Vector3.scale delta (profileVelocity radii quarters time))
    remainder.quadrance ≤ 4 * radii.minor ^ 2 * delta ^ 4 := by
  let longitude := quarterPoint quarters.1 time.x
  let native := quarterRemainder quarters.2 time.y delta
  let next := (position radii quarters ⟨time.x, time.y + delta⟩).val
  let base := (position radii quarters time).val
  let remainder := (next.sub base).sub (Vector3.scale delta (profileVelocity radii quarters time))
  have read : remainder = ⟨radii.minor * native.re * longitude.value.re,
      radii.minor * native.re * longitude.value.im, radii.minor * native.im⟩ := by
    dsimp only [remainder, next, base]
    rw [position_value, position_value]
    apply Vector3.ext <;>
      dsimp only [Vector3.sub, Vector3.scale, Torus.position, profileRadius, profileVelocity, longitude,
        native, quarterRemainder] <;>
      simp only [-eq_self, -iff_self, Basic.sub_re, Basic.sub_im, Basic.mul_re, Basic.mul_im,
        Stereographic.Tangent.increment] <;> ring1
  have unit : longitude.value.re ^ 2 + longitude.value.im ^ 2 = 1 := longitude.unit
  change remainder.quadrance ≤ _
  calc
    _ = radii.minor ^ 2 * Norm.Basic.normSq native := by
      rw [read]
      dsimp only [Vector3.quadrance, Vector3.dot, Norm.Basic.normSq]
      calc
        _ = radii.minor ^ 2 * (native.re ^ 2 * (longitude.value.re ^ 2 + longitude.value.im ^ 2) +
            native.im ^ 2) := by ring1
        _ = _ := by rw [unit, Fraction.Field.mul_one_direct]
    _ ≤ radii.minor ^ 2 * (4 * delta ^ 4) := Arithmetic.mul_le_mul_of_nonneg_left_direct
      (quarterRemainder_bound quarters.2 time.y delta) (Arithmetic.sq_nonneg_direct _)
    _ = _ := by ring1

/-- The root-free area weight on the actual quarter square is a product of four positive rational factors. -/
public def areaWeight (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) : Rational :=
  (radii.minor * profileRadius radii (quarterPoint quarters.2 time.y)) * (speed time.x * speed time.y)

/-- The chosen area weight is positive everywhere on the original unit square. -/
public theorem areaWeight_pos (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) (inside : Domain time) : 0 < areaWeight radii quarters time :=
  Arithmetic.mul_pos_direct (Arithmetic.mul_pos_direct radii.minor_pos (profileRadius_pos radii _))
    (Arithmetic.mul_pos_direct (speed_pos time.x inside.1 inside.2.1)
      (speed_pos time.y inside.2.2.1 inside.2.2.2))

/-- The area weight has exactly the Gram determinant of the original two chart velocities as its square. -/
public theorem areaWeight_sq (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) :
    let x := longitudeVelocity radii quarters time
    let y := profileVelocity radii quarters time
    areaWeight radii quarters time ^ 2 = x.quadrance * y.quadrance - (x.dot y) ^ 2 := by
  let longitude := quarterPoint quarters.1 time.x
  let profile := quarterPoint quarters.2 time.y
  let first := longitudeTangent longitude
  let last := profileTangent longitude profile
  let scaleX := profileRadius radii profile * speed time.x
  let scaleY := radii.minor * speed time.y
  have perpendicular := (tangents_orthogonal longitude profile).2.2
  have product : (Vector3.scale scaleX first).dot (Vector3.scale scaleY last) = 0 := by
    calc
      _ = scaleX * scaleY * first.dot last := by dsimp only [Vector3.scale, Vector3.dot]; ring1
      _ = _ := by rw [perpendicular, Fraction.Field.mul_zero_direct]
  dsimp only
  rw [(velocities_eq radii quarters time).1, (velocities_eq radii quarters time).2,
    Vector3.quadrance_scale, Vector3.quadrance_scale, (tangents_orthogonal longitude profile).1,
    (tangents_orthogonal longitude profile).2.1, product]
  unfold areaWeight
  ring1

/-- The original signed Gaussian area density simplifies to the profile coordinate times the two clock speeds. -/
public def signedArea (quarters : UnitCircuitQuarter × UnitCircuitQuarter) (time : Point Rational) : Rational :=
  (quarterPoint quarters.2 time.y).value.re * (speed time.x * speed time.y)

/-- The signed density is exactly the original polynomial Gaussian quotient times the actual chart area. -/
public theorem signedArea_eq (radii : Radii) (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (time : Point Rational) :
    let point := (position radii quarters time).val
    signedArea quarters time = Implicit.gaussian (gradient radii point) (hessian radii point) *
      areaWeight radii quarters time := by
  let longitude := quarterPoint quarters.1 time.x
  let profile := quarterPoint quarters.2 time.y
  let factor := radii.minor * profileRadius radii profile
  let speeds := speed time.x * speed time.y
  have positive : 0 < factor := Arithmetic.mul_pos_direct radii.minor_pos (profileRadius_pos radii profile)
  dsimp only
  rw [position_value, gaussian_position]
  change profile.value.re * speeds = (profile.value.re / factor) * (factor * speeds)
  calc
    _ = ((profile.value.re / factor) * factor) * speeds := by
      rw [Fraction.Field.div_mul_cancel_of_ne _ _ positive.ne']
    _ = _ := by ring1

/-- The profile quarter across the same original profile circle. -/
public def opposite : UnitCircuitQuarter → UnitCircuitQuarter
  | .first => .third
  | .second => .fourth
  | .third => .first
  | .fourth => .second

/-- The opposite original profile quarter negates the same horizontal coordinate at each unchanged time. -/
private theorem profile_opposite (quarter : UnitCircuitQuarter) (time : Rational) :
    (quarterPoint (opposite quarter) time).value.re = -(quarterPoint quarter time).value.re := by
  cases quarter <;>
    simp only [opposite, quarterPoint, unitCircuitMultiplier, Basic.mul_re] <;> ring1

/-- Opposite original profile patches have exactly opposite signed density at the same two tags. -/
public theorem signedArea_opposite (longitude profile : UnitCircuitQuarter) (time : Point Rational) :
    signedArea (longitude, opposite profile) time = -signedArea (longitude, profile) time := by
  unfold signedArea
  dsimp only
  rw [profile_opposite]
  ring1

/-- Read the original quarter-square signed Gaussian density on the two retained dyadic grids. -/
public def signedReading (quarters : UnitCircuitQuarter × UnitCircuitQuarter)
    (longitude profile : QuarterPeriod.Quadrature) : Rational :=
  Cell.taggedReading longitude.cells fun x =>
    Cell.taggedReading profile.cells fun y => signedArea quarters ⟨x, y⟩

/-- The finite original tagged fold commutes with negation at exactly the same retained cells. -/
private theorem reading_neg (cells : List Cell) (source : Rational → Rational) :
    Cell.taggedReading cells (fun tag => -source tag) = -Cell.taggedReading cells source := by
  induction cells with
  | nil => change (0 : Rational) = -0; ring1
  | cons first rest induction =>
    change first.signedLength * (-source first.start) + Cell.taggedReading rest (fun tag => -source tag) =
      -(first.signedLength * source first.start + Cell.taggedReading rest source)
    rw [induction]
    ring1

/-- Opposite profile quarters cancel the two actual signed readings at every retained grid depth. -/
public theorem signedReading_opposite (longitude profile : UnitCircuitQuarter)
    (longGrid profileGrid : QuarterPeriod.Quadrature) :
    signedReading (longitude, opposite profile) longGrid profileGrid =
      -signedReading (longitude, profile) longGrid profileGrid := by
  unfold signedReading
  apply Eq.trans _ (reading_neg _ _)
  apply Cell.taggedReading_congr
  intro cell _
  apply Eq.trans _ (reading_neg _ _)
  apply Cell.taggedReading_congr
  intro next _
  exact signedArea_opposite longitude profile ⟨cell.start, next.start⟩

/-- Fold the four actual signed profile patches for the retained longitude quarter. -/
public def profileReading (longitude : UnitCircuitQuarter) (longGrid profileGrid : QuarterPeriod.Quadrature) :
    Rational :=
  signedReading (longitude, .first) longGrid profileGrid + signedReading (longitude, .second) longGrid profileGrid +
    signedReading (longitude, .third) longGrid profileGrid + signedReading (longitude, .fourth) longGrid profileGrid

/-- Every longitude band's four original signed profile readings sum exactly to zero. -/
public theorem profileReading_zero (longitude : UnitCircuitQuarter) (longGrid profileGrid : QuarterPeriod.Quadrature) :
    profileReading longitude longGrid profileGrid = 0 := by
  unfold profileReading
  have first := signedReading_opposite longitude .first longGrid profileGrid
  have last := signedReading_opposite longitude .second longGrid profileGrid
  change signedReading (longitude, .third) longGrid profileGrid = _ at first
  change signedReading (longitude, .fourth) longGrid profileGrid = _ at last
  rw [first, last]
  ring1

/-- The four original circuit quarters in their cyclic order. -/
private def quarterOrder : List UnitCircuitQuarter := [.first, .second, .third, .fourth]

/-- Materialize the sixteen original signed readings before their whole-surface cancellation. -/
public def signedPatches (longGrid profileGrid : QuarterPeriod.Quadrature) : List (List Rational) :=
  quarterOrder.map fun longitude =>
    quarterOrder.map fun profile => signedReading (longitude, profile) longGrid profileGrid

set_option genInjectivity false in
/-- One complete original torus observation retains the sixteen signed quarter-square readings.

Both original parameter grids remain indices. The retained rows run over
longitude quarters and the entries of each row run over profile quarters.
-/
public structure Observation (longGrid profileGrid : QuarterPeriod.Quadrature) where
  /-- The materialized signed readings in original row and column order. -/
  readings : List (List Rational)
  /-- Every signed reading uses the displayed original two grids. -/
  readings_eq : readings = signedPatches longGrid profileGrid

/-- Read the original patch bank once with the chosen original spatial grids. -/
public def observe (longGrid profileGrid : QuarterPeriod.Quadrature) : Observation longGrid profileGrid :=
  ⟨signedPatches longGrid profileGrid, rfl⟩

/-- Normalize the same retained signed bank with its original longitude grid's full-turn calibration. -/
public def Observation.fullTurnReading {longGrid profileGrid : QuarterPeriod.Quadrature}
    (saved : Observation longGrid profileGrid) : Rational :=
  (saved.readings.map List.sum).sum / longGrid.fullTurnDenominator

/-- The exact original finite profile row has the same four signed summands as the named profile reading. -/
private theorem profileRow_sum (longitude : UnitCircuitQuarter) (longGrid profileGrid : QuarterPeriod.Quadrature) :
    (quarterOrder.map fun profile => signedReading (longitude, profile) longGrid profileGrid).sum =
      profileReading longitude longGrid profileGrid := by
  simp only [quarterOrder, List.map, List.sum, List.foldr, profileReading]
  ring1

/-- The retained signed observation is exactly zero at every pair of grid depths. -/
public theorem Observation.fullTurnReading_zero {longGrid profileGrid : QuarterPeriod.Quadrature}
    (saved : Observation longGrid profileGrid) : saved.fullTurnReading = 0 := by
  unfold Observation.fullTurnReading
  rw [saved.readings_eq]
  dsimp only [signedPatches]
  have every : ((quarterOrder.map fun longitude =>
      (quarterOrder.map fun profile => signedReading (longitude, profile) longGrid profileGrid).sum).sum : Rational) =
      0 := by
    apply (Purelib.Data.List.Rat.Linear.sum_congr _ (fun _ => (0 : Rational)) quarterOrder ?_).trans
      (Purelib.Data.List.Rat.Linear.sum_zero quarterOrder)
    intro longitude _
    exact (profileRow_sum longitude longGrid profileGrid).trans (profileReading_zero longitude longGrid profileGrid)
  have project : (quarterOrder.map (fun longitude =>
      quarterOrder.map fun profile => signedReading (longitude, profile) longGrid profileGrid)).map List.sum =
      quarterOrder.map (fun longitude =>
        (quarterOrder.map fun profile => signedReading (longitude, profile) longGrid profileGrid).sum) := rfl
  rw [project]
  change (quarterOrder.map (fun longitude =>
    (quarterOrder.map fun profile => signedReading (longitude, profile) longGrid profileGrid).sum)).sum /
      longGrid.fullTurnDenominator = 0
  rw [every]
  exact Fraction.Field.zero_div_direct _

/-- Compute the exact normalized observation of the original torus's sixteen signed quarter-square readings. -/
public def fullTurnReading (longGrid profileGrid : QuarterPeriod.Quadrature) : Rational :=
  (observe longGrid profileGrid).fullTurnReading

/-- The complete original torus's normalized signed reading is exactly zero at every shared tag refinement. -/
public theorem fullTurnReading_zero (longGrid profileGrid : QuarterPeriod.Quadrature) :
    fullTurnReading longGrid profileGrid = 0 :=
  (observe longGrid profileGrid).fullTurnReading_zero

end Purelib.Geometry.Space.Torus.QuarterCharts
