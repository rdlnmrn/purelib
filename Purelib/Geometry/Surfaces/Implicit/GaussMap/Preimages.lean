module

public import Purelib.Geometry.Surfaces.Implicit.PolynomialSystem.Secants
public import Purelib.Geometry.Surfaces.Implicit.Jet.Polynomial
public import Purelib.Geometry.Plane.Point.Basic
public import Purelib.Data.Rat.Interval.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
import Purelib.Polynomial.Multivariate.Rational.CoordinateDerivative.Linear
import Purelib.Tactic.Ring

/-! # Exact rational preimages of a direction under the original normal map -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap

open Purelib.Data.Rat
open Fraction (Rational)
open Interval.Arithmetic (constant)
open Fraction.Order.Arithmetic (mul_pos_direct mul_pos_of_neg_of_neg_direct
  mul_neg_of_neg_of_pos_direct mul_neg_of_pos_of_neg_direct)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 (Matrix3)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)

set_option genInjectivity false in
/-- The normal map's two ray equations and its original implicit equation, as a retained polynomial bank.

A chart direction `(u,v)` represents the pair of opposite rays through
`(u,v,1)`. The original third derivative is shared by both cleared equations.
-/
public structure NormalEquations (equation : Sparse Rational 3) (ray : Point Rational) where
  /-- The original third partial, shared by both equations. -/
  pivot : Sparse Rational 3
  /-- The pivot is the actual original partial. -/
  pivot_eq : pivot = equation.coordinateDerivative 2
  /-- The three equations in their original ambient coordinates. -/
  rows : Vector3 (Sparse Rational 3)
  /-- The first equation is the original surface equation. -/
  surface_eq : rows.t = equation
  /-- The second equation reads the original first normal ratio. -/
  first_eq : rows.r = (equation.coordinateDerivative 0).sub ((Sparse.constant ray.x).mul pivot)
  /-- The third equation reads the original second normal ratio. -/
  second_eq : rows.s = (equation.coordinateDerivative 1).sub ((Sparse.constant ray.y).mul pivot)

namespace NormalEquations

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}

/-- Build the original normal-map equations once for the chosen rational chart ray. -/
public def build (equation : Sparse Rational 3) (ray : Point Rational) : NormalEquations equation ray :=
  let pivot := equation.coordinateDerivative 2
  ⟨pivot, rfl, ⟨equation, (equation.coordinateDerivative 0).sub ((Sparse.constant ray.x).mul pivot),
    (equation.coordinateDerivative 1).sub ((Sparse.constant ray.y).mul pivot)⟩, rfl, rfl, rfl⟩

/-- The exact cofactor controlling the local orientation of the original normal map. -/
@[expose] public def cofactor {first : DerivativeRanges equation box} (jet : PolynomialJet first)
    (point : Vector3 Rational) : Rational :=
  let env := spatialCoordinate point
  let g := PolynomialJet.gradient first 2 env
  Graph.pairing (jet.hessian 2 env).adjugate g g

/-- A common zero lies on the original surface and the original gradient is on the specified line.

This relation still permits the zero gradient. An actual preimage also
needs a strict original pivot, which selects one of the two rays.
-/
public theorem readback (system : NormalEquations equation ray) (first : DerivativeRanges equation box)
    {point : Vector3 Rational} (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) :
    equation.eval (spatialCoordinate point) = 0 ∧
    PolynomialJet.gradient first 2 (spatialCoordinate point) =
      Vector3.scale (system.pivot.eval (spatialCoordinate point)) ⟨ray.x, ray.y, 1⟩ := by
  rw [PolynomialSystem.evaluate_eq] at zero
  have surface := congrArg Vector3.t zero
  have x := congrArg Vector3.r zero
  have y := congrArg Vector3.s zero
  let env := spatialCoordinate point
  change system.rows.t.eval env = (0 : Rational) at surface
  change system.rows.r.eval env = (0 : Rational) at x
  change system.rows.s.eval env = (0 : Rational) at y
  rw [system.surface_eq] at surface
  rw [system.first_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant] at x
  rw [system.second_eq, Sparse.eval_sub, Sparse.eval_mul, Sparse.eval_constant] at y
  refine ⟨surface, ?_⟩
  rw [PolynomialJet.gradient_original]
  apply Vector3.ext
  · change (equation.coordinateDerivative 0).eval env = system.pivot.eval env * ray.x
    calc
      _ = ((equation.coordinateDerivative 0).eval env - ray.x * system.pivot.eval env) +
          ray.x * system.pivot.eval env := by ring1
      _ = _ := by rw [x]; ring1
  · change (equation.coordinateDerivative 1).eval env = system.pivot.eval env * ray.y
    calc
      _ = ((equation.coordinateDerivative 1).eval env - ray.y * system.pivot.eval env) +
          ray.y * system.pivot.eval env := by ring1
      _ = _ := by rw [y]; ring1
  · change (equation.coordinateDerivative 2).eval env = system.pivot.eval env * 1
    rw [system.pivot_eq]
    ring1

/-- The cofactor reads the original cached ambient Hessian and gradient pairing. -/
public theorem cofactor_eq {first : DerivativeRanges equation box} (jet : PolynomialJet first)
    (point : Vector3 Rational) :
    cofactor jet point =
      Graph.pairing (jet.hessian 2 (spatialCoordinate point)).adjugate
        (PolynomialJet.gradient first 2 (spatialCoordinate point))
        (PolynomialJet.gradient first 2 (spatialCoordinate point)) := (rfl)

/-- A direction-aligned reading gives the same exact original cofactor and cleared Jacobian.

Only alignment of the actual gradient is needed for the algebraic
identity. The original level residual can be nonzero.
-/
public theorem cofactor_eq_pivot_mul_jacobian_of_aligned (system : NormalEquations equation ray)
    {first : DerivativeRanges equation box} (jet : PolynomialJet first) {point : Vector3 Rational}
    (aligned : PolynomialJet.gradient first 2 (spatialCoordinate point) =
      (Vector3.scale (system.pivot.eval (spatialCoordinate point)) ⟨ray.x, ray.y, 1⟩)) :
    cofactor jet point = system.pivot.eval (spatialCoordinate point) *
      (PolynomialSystem.jacobian system.rows point).determinant := by
  let env := spatialCoordinate point
  let p := system.pivot.eval env
  rw [PolynomialJet.gradient_original] at aligned
  have gx := congrArg Vector3.t aligned
  have gy := congrArg Vector3.r aligned
  have gz := congrArg Vector3.s aligned
  change (equation.coordinateDerivative 0).eval (spatialCoordinate point) = p * ray.x at gx
  change (equation.coordinateDerivative 1).eval (spatialCoordinate point) = p * ray.y at gy
  change (equation.coordinateDerivative 2).eval (spatialCoordinate point) = p * 1 at gz
  unfold cofactor
  change _ = p * (PolynomialSystem.jacobian system.rows point).determinant
  rw [PolynomialSystem.jacobian_eq, system.surface_eq, system.first_eq, system.second_eq]
  simp only [-eq_self, -iff_self, Sparse.eval_coordinateDerivative_sub, Sparse.eval_coordinateDerivative_constant_mul]
  rw [system.pivot_eq, PolynomialJet.hessian_original, PolynomialJet.gradient_original]
  have ax : (graphAxes 2).t = 0 := rfl
  have ay : (graphAxes 2).r = 1 := rfl
  simp only [-eq_self, -iff_self, ax, ay, Graph.pairing, Matrix3.rowMul,
    Matrix3.determinant, Matrix3.adjugate, Vector3.dot]
  simp only [-eq_self, -iff_self, gx, gy, gz]
  ring1

/-- The exact original constraint Jacobian gives the local signed Gaussian cofactor at a root.

The original third derivative multiplies the determinant to orient the
normal on its actual hemisphere. This corrects the sign for the opposite
ray while using the same cleared polynomial equations.
-/
public theorem cofactor_eq_pivot_mul_jacobian (system : NormalEquations equation ray)
    {first : DerivativeRanges equation box} (jet : PolynomialJet first) {point : Vector3 Rational}
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) :
    cofactor jet point = system.pivot.eval (spatialCoordinate point) *
      (PolynomialSystem.jacobian system.rows point).determinant :=
  system.cofactor_eq_pivot_mul_jacobian_of_aligned jet (system.readback first zero).2

end NormalEquations

set_option genInjectivity false in
/-- An exact rational normal preimage, regular and unique on its original closed box.

The determinant enclosure applies to the original three polynomial
constraints. Correcting its sign for the hemisphere gives the orientation
of the original normal at the witnessed point.
-/
public structure SignedPreimage {equation : Sparse Rational 3} {ray : Point Rational}
    (system : NormalEquations equation ray) (box : Box) where
  /-- The original ambient point, with exact rational coordinates. -/
  point : Vector3 Rational
  /-- The point is in the actual original box. -/
  inside : box.Contains (spatialCoordinate point)
  /-- All three original equations vanish exactly. -/
  zero : PolynomialSystem.evaluate system.rows point = Vector3.zero
  /-- The hemisphere of the original nonzero gradient. -/
  side : StrictSign (constant (system.pivot.eval (spatialCoordinate point)))
  /-- The original first-derivative cache at the same box. -/
  first : DerivativeRanges equation box
  /-- The original second derivatives at the same box. -/
  jet : PolynomialJet first
  /-- The orientation of the local normal map from the exact Gaussian cofactor. -/
  orientation : StrictSign (constant (NormalEquations.cofactor jet point))
  /-- The original secant banks for all three equations. -/
  secants : PolynomialSystem.Secants system.rows box
  /-- A strict determinant sign proves the three original equations isolate this root. -/
  isolated : StrictSign secants.determinantRange

namespace SignedPreimage

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

/-- Every rational root of the original system in the same closed box is the retained point. -/
public theorem unique (saved : SignedPreimage system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point))
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero) : point = saved.point :=
  saved.secants.injective_on saved.isolated inside saved.inside (zero.trans saved.zero.symm)

/-- The direction sign and surface equation read back at the same retained ambient point. -/
public theorem readback (saved : SignedPreimage system box) :
    equation.eval (spatialCoordinate saved.point) = 0 ∧
    PolynomialJet.gradient saved.first 2 (spatialCoordinate saved.point) =
      Vector3.scale (system.pivot.eval (spatialCoordinate saved.point)) ⟨ray.x, ray.y, 1⟩ :=
  system.readback saved.first saved.zero

/-- The signed local orientation counts only when the retained ray matches the selected hemisphere. -/
public def contribution (saved : SignedPreimage system box) (positiveRay : Bool) : Int :=
  let rayMatches := match saved.side with
    | .positive _ => positiveRay
    | .negative _ => !positiveRay
  if rayMatches then
    match saved.orientation with
    | .positive _ => 1
    | .negative _ => -1
  else 0

end SignedPreimage


set_option genInjectivity false in
/-- A strict sign excludes an original equation on the whole original box. -/
public inductive Exclusion {equation : Sparse Rational 3} {ray : Point Rational}
    (system : NormalEquations equation ray) (box : Box) where
  /-- The surface equation itself has a strict sign. -/
  | surface (range : ValueRange system.rows.t box) (sign : StrictSign range.range)
  /-- The first normal ratio is strictly separated from the requested ratio. -/
  | first (range : ValueRange system.rows.r box) (sign : StrictSign range.range)
  /-- The second normal ratio is strictly separated from the requested ratio. -/
  | second (range : ValueRange system.rows.s box) (sign : StrictSign range.range)

namespace Exclusion

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
variable {system : NormalEquations equation ray}

/-- Every point in an excluded box fails at least one of the original equations. -/
public theorem no_root (saved : Exclusion system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) : PolynomialSystem.evaluate system.rows point ≠ Vector3.zero := by
  intro zero
  rw [PolynomialSystem.evaluate_eq] at zero
  cases saved with
  | surface range sign => exact range.eval_ne_zero sign inside (congrArg Vector3.t zero)
  | first range sign => exact range.eval_ne_zero sign inside (congrArg Vector3.r zero)
  | second range sign => exact range.eval_ne_zero sign inside (congrArg Vector3.s zero)

/-- The retained distance from zero of the excluding original equation. -/
public def margin (saved : Exclusion system box) : Rational :=
  match saved with
  | .surface _ sign => sign.margin
  | .first _ sign => sign.margin
  | .second _ sign => sign.margin

/-- An excluding original range supplies a positive separation margin. -/
public theorem margin_pos (saved : Exclusion system box) : 0 < saved.margin := by
  cases saved <;> exact StrictSign.margin_pos _

/-- At least one original residual has absolute value at least the excluded interval's margin. -/
public theorem margin_le_residual (saved : Exclusion system box) {point : Vector3 Rational}
    (inside : box.Contains (spatialCoordinate point)) :
    ∃ axis : Fin 3, saved.margin ≤
      Fraction.abs (spatialCoordinate (PolynomialSystem.evaluate system.rows point) axis) := by
  rw [PolynomialSystem.evaluate_eq]
  cases saved with
  | surface range sign => exact ⟨0, sign.margin_le_abs (range.contains inside)⟩
  | first range sign => exact ⟨1, sign.margin_le_abs (range.contains inside)⟩
  | second range sign => exact ⟨2, sign.margin_le_abs (range.contains inside)⟩

end Exclusion

set_option genInjectivity false in
/-- Each of the three original value enclosures contains zero. -/
public structure Possible {equation : Sparse Rational 3} {ray : Point Rational}
    (system : NormalEquations equation ray) (box : Box) where
  /-- The actual original implicit equation interval. -/
  surface : ValueRange system.rows.t box
  /-- The original first ray equation interval. -/
  first : ValueRange system.rows.r box
  /-- The original second ray equation interval. -/
  second : ValueRange system.rows.s box
  /-- The original implicit equation interval contains zero. -/
  surface_zero : surface.range.Contains 0
  /-- The original first ray interval contains zero. -/
  first_zero : first.range.Contains 0
  /-- The original second ray interval contains zero. -/
  second_zero : second.range.Contains 0

set_option genInjectivity false in
/-- The original interval scan either excludes a box or retains all three ranges allowing zero. -/
public inductive ExclusionCheck {equation : Sparse Rational 3} {ray : Point Rational}
    (system : NormalEquations equation ray) (box : Box) where
  /-- An original equation excludes all common zeros throughout the box. -/
  | excluded (saved : Exclusion system box)
  /-- Every original equation interval separately allows zero. -/
  | possible (saved : Possible system box)

set_option genInjectivity false in
/-- An unresolved exact preimage check keeps its original geometric obstruction. -/
public inductive Unresolved {equation : Sparse Rational 3} {ray : Point Rational}
    (system : NormalEquations equation ray) (box : Box) where
  /-- No rational witness was provided for a box whose interval tests allow a root. -/
  | missingWitness
  /-- The proposed witness does not solve the exact original equations. -/
  | residual (point : {point : Vector3 Rational // box.Contains (spatialCoordinate point)})
      (nonzero : PolynomialSystem.evaluate system.rows point.val ≠ Vector3.zero)
  /-- A solution has zero third derivative, so its chosen chart ray is undefined. -/
  | zeroPivot (point : {point : Vector3 Rational // box.Contains (spatialCoordinate point)})
      (zero : PolynomialSystem.evaluate system.rows point.val = Vector3.zero)
      (pivot : (constant (system.pivot.eval (spatialCoordinate point.val))).Contains 0)
  /-- The retained enclosure has yet to certify a nonzero determinant on the whole box. -/
  | determinant (point : {point : Vector3 Rational // box.Contains (spatialCoordinate point)})
      (zero : PolynomialSystem.evaluate system.rows point.val = Vector3.zero)
      (secants : PolynomialSystem.Secants system.rows box) (possible : secants.determinantRange.Contains 0)

set_option genInjectivity false in
/-- The finite check either excludes the box, isolates a signed source point, or keeps a remaining obligation. -/
public inductive Check {equation : Sparse Rational 3} {ray : Point Rational}
    (system : NormalEquations equation ray) (box : Box) where
  /-- An original equation has strict sign throughout the box. -/
  | excluded (saved : Exclusion system box)
  /-- The unique original root in the box comes with its actual directional and curvature signs. -/
  | isolated (saved : SignedPreimage system box)
  /-- The available finite checks did not resolve the box. -/
  | unresolved (ranges : Possible system box) (saved : Unresolved system box)

namespace NormalEquations

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}

/-- The determinant sign and the original hemisphere together orient the normal map. -/
private def orientation (system : NormalEquations equation ray) {first : DerivativeRanges equation box}
    (jet : PolynomialJet first) {point : Vector3 Rational} (inside : box.Contains (spatialCoordinate point))
    (zero : PolynomialSystem.evaluate system.rows point = Vector3.zero)
    (side : StrictSign (constant (system.pivot.eval (spatialCoordinate point))))
    (secants : PolynomialSystem.Secants system.rows box) (sign : StrictSign secants.determinantRange) :
    StrictSign (constant (cofactor jet point)) := by
  rw [system.cofactor_eq_pivot_mul_jacobian jet zero]
  have enclosed := secants.jacobian_mem inside
  cases side with
  | positive before =>
    cases sign with
    | positive after => exact .positive (mul_pos_direct before (after.trans_le enclosed.1))
    | negative after => exact .negative (mul_neg_of_pos_of_neg_direct before (enclosed.2.trans_lt after))
  | negative before =>
    cases sign with
    | positive after => exact .negative (mul_neg_of_neg_of_pos_direct before (after.trans_le enclosed.1))
    | negative after => exact .positive (mul_pos_of_neg_of_neg_direct before (enclosed.2.trans_lt after))

/-- Check a proposed exact witness with the actual retained box and equations. -/
private def checkWitness (system : NormalEquations equation ray) (ranges : Possible system box)
    (point : {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) : Check system box :=
  if zero : PolynomialSystem.evaluate system.rows point.val = Vector3.zero then
    let env := spatialCoordinate point.val
    match StrictSign.check (constant (system.pivot.eval env)) with
    | .possible inside => .unresolved ranges (.zeroPivot point zero inside)
    | .signed side =>
      let secants := PolynomialSystem.Secants.build system.rows box
      match StrictSign.check secants.determinantRange with
      | .possible possible => .unresolved ranges (.determinant point zero secants possible)
      | .signed sign =>
        let first := DerivativeRanges.ofEquation equation box
        let jet := PolynomialJet.ofRanges first
        .isolated ⟨point.val, point.property, zero, side, first, jet,
          system.orientation jet point.property zero side secants sign, secants, sign⟩
  else .unresolved ranges (.residual point zero)

/-- Test the three original polynomial ranges in their original order. -/
public def checkExclusion (system : NormalEquations equation ray) (box : Box) : ExclusionCheck system box :=
  let surface := ValueRange.ofEquation system.rows.t box
  match StrictSign.check surface.range with
  | .signed sign => .excluded (.surface surface sign)
  | .possible surfaceZero =>
    let first := ValueRange.ofEquation system.rows.r box
    match StrictSign.check first.range with
    | .signed sign => .excluded (.first first sign)
    | .possible firstZero =>
      let second := ValueRange.ofEquation system.rows.s box
      match StrictSign.check second.range with
      | .signed sign => .excluded (.second second sign)
      | .possible secondZero =>
        .possible ⟨surface, first, second, surfaceZero, firstZero, secondZero⟩

/-- Check one original closed box for a chosen normal direction.

The checker first tries interval exclusion. Otherwise an optional original
rational point is checked against all three exact equations and selects its
actual ray. A strict determinant sign proves isolation and supplies the
local orientation after correction for that ray.
-/
public def check (system : NormalEquations equation ray) (box : Box)
    (candidate : Option {point : Vector3 Rational // box.Contains (spatialCoordinate point)}) : Check system box :=
  match system.checkExclusion box with
  | .excluded excluded => .excluded excluded
  | .possible ranges =>
    match candidate with
    | .none => .unresolved ranges .missingWitness
    | .some point => system.checkWitness ranges point

end NormalEquations

end Purelib.Geometry.Surfaces.Implicit.GaussMap
