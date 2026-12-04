module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
public import Purelib.Geometry.Space.Sphere.Stereographic.Transition
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Compact rational transitions between reflected stereographic triangles -/

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point Quadrant)
open Purelib.Geometry.Plane.Point (RationalMap environment)
open Purelib.Polynomial.Multivariate (Sparse)

/-- The shared radius numerator obtained after canceling one original forward denominator. -/
private def radiusNumerator (u v : Rational) : Rational :=
  let h := u * (1 + v)
  let q := 1 + v * v
  h * h + 2 * (v * v) * h + v * v * q

/-- The independent compact planar coordinates of the actual hemisphere switch after forward parameterization. -/
private def reflectedInput (u v : Rational) : Point Rational :=
  let h := u * (1 + v)
  let q := 1 + v * v
  let r := radiusNumerator u v
  ⟨v * (q + h) / r, h / r⟩

/-- The actual inverse denominator of a local sector point. -/
private def inverseDenominator (input : Point Rational) : Rational :=
  (1 + input.x) * (1 + input.x + input.y)

/-- The original two inverse quotients reduce to the same low-degree reflected transition. -/
private theorem reducedInverse (u v : Rational) (radiusNonzero : radiusNumerator u v ≠ 0)
    (originalNonzero : inverseDenominator (reflectedInput u v) ≠ 0) :
    let input := reflectedInput u v
    let s := u + v
    let first := v * (s * s + 1)
    let second := u * s
    let denominator := (second + first) * s
    denominator ≠ 0 ∧
      (input.x * ((1 + input.x) * (1 + input.x) + input.y * input.y) / inverseDenominator input =
        first / denominator) ∧
      (input.y * (1 + input.x + input.y) / inverseDenominator input = second / denominator) := by
  let q := 1 + v * v
  let h := u * (1 + v)
  let vertical := v * (q + h)
  let r := radiusNumerator u v
  let input := reflectedInput u v
  let a := 1 + input.x
  let b := a + input.y
  let s := u + v
  let first := v * (s * s + 1)
  let second := u * s
  let d := second + first
  let multiplier := r * r
  let common := (1 + v) * (1 + v) * (q + h)
  have firstRead : input.x * r = vertical := Field.div_mul_cancel_of_ne _ _ radiusNonzero
  have secondRead : input.y * r = h := Field.div_mul_cancel_of_ne _ _ radiusNonzero
  have aRead : a * r = r + vertical := by
    calc
      _ = r + input.x * r := by dsimp only [-eq_self, -iff_self, a]; ring1
      _ = _ := by rw [firstRead]
  have bRead : b * r = r + h + vertical := by
    calc
      _ = a * r + input.y * r := by dsimp only [-eq_self, -iff_self, b]; ring1
      _ = _ := by rw [aRead, secondRead]; ring1
  have square : (a * a + input.y * input.y) * r = r + 2 * vertical + q := by
    apply Field.mul_right_cancel_of_ne radiusNonzero
    calc
      _ = (a * r) * (a * r) + (input.y * r) * (input.y * r) := by ring1
      _ = (r + vertical) * (r + vertical) + h * h := by rw [aRead, secondRead]
      _ = _ := by dsimp only [-eq_self, -iff_self, r, radiusNumerator, vertical, h, q]; ring1
  have denominator : inverseDenominator input * multiplier = common * (d * s) := by
    calc
      _ = (a * r) * (b * r) := by dsimp only [-eq_self, -iff_self, inverseDenominator, a, b, multiplier]; ring1
      _ = (r + vertical) * (r + h + vertical) := by rw [aRead, bRead]
      _ = _ := by
        dsimp only [-eq_self, -iff_self, r, radiusNumerator, vertical, h, q, common, d, s, first, second]; ring1
  have firstNumerator : (input.x * (a * a + input.y * input.y)) * multiplier = common * first := by
    calc
      _ = (input.x * r) * ((a * a + input.y * input.y) * r) := by dsimp only [-eq_self, -iff_self, multiplier]; ring1
      _ = vertical * (r + 2 * vertical + q) := by rw [firstRead, square]
      _ = _ := by dsimp only [-eq_self, -iff_self, r, radiusNumerator, vertical, h, q, common, first, s]; ring1
  have secondNumerator : (input.y * b) * multiplier = common * second := by
    calc
      _ = (input.y * r) * (b * r) := by dsimp only [-eq_self, -iff_self, multiplier]; ring1
      _ = h * (r + h + vertical) := by rw [secondRead, bRead]
      _ = _ := by dsimp only [-eq_self, -iff_self, r, radiusNumerator, vertical, h, q, common, second, s]; ring1
  have multiplierNonzero : multiplier ≠ 0 := Field.mul_ne_zero_direct radiusNonzero radiusNonzero
  have finalNonzero : d * s ≠ 0 := by
    intro zero
    apply Field.mul_ne_zero_direct originalNonzero multiplierNonzero
    rw [denominator, zero, Field.mul_zero_direct]
  have quotient (original reduced : Rational) (numerator : original * multiplier = common * reduced) :
      original / inverseDenominator input = reduced / (d * s) := by
    apply Field.div_eq_div_of_cross_mul originalNonzero finalNonzero
    apply Field.mul_right_cancel_of_ne multiplierNonzero
    calc
      _ = (original * multiplier) * (d * s) := by ring1
      _ = (common * reduced) * (d * s) := by rw [numerator]
      _ = reduced * (common * (d * s)) := by ring1
      _ = reduced * (inverseDenominator input * multiplier) := by rw [denominator]
      _ = _ := by ring1
  exact ⟨finalNonzero, quotient _ _ firstNumerator, quotient _ _ secondNumerator⟩

/-- Divide both original planar coordinates by one rational denominator. -/
private def dividePoint (point : Point Rational) (denominator : Rational) : Point Rational :=
  ⟨point.x / denominator, point.y / denominator⟩

/-- Original quarter rotations are linear on a pair of quotients sharing one denominator. -/
private theorem rotate_divide (quarter : Quadrant) (point : Point Rational) (denominator : Rational) :
    Quadrant.rotate quarter (dividePoint point denominator) =
      dividePoint (Quadrant.rotate quarter point) denominator := by
  have negated (value : Rational) : -(value / denominator) = (-value) / denominator := by
    rw [Field.div_eq_mul_inv_direct, Field.div_eq_mul_inv_direct]
    ring1
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices quarter with rfl | rfl | rfl | rfl
  · rfl
  · exact Point.ext (negated point.y) rfl
  · exact Point.ext (negated point.x) (negated point.y)
  · exact Point.ext rfl (negated point.x)

/-- The actual reflected stereographic coordinates read the two scaled forward numerators in swapped order. -/
private theorem reflectedInput_read (quarter : Quadrant) (point : Point Rational)
    (overlap : Transition.Overlap ((toSector quarter).eval point)) :
    let parameter := Quadrant.unrotate quarter point
    radiusNumerator parameter.x parameter.y ≠ 0 ∧
      Quadrant.unrotate (Quadrant.reflected quarter) (Transition.map.eval ((toSector quarter).eval point)) =
        reflectedInput parameter.x parameter.y := by
  let parameter := Quadrant.unrotate quarter point
  let q := 1 + parameter.y * parameter.y
  let h := parameter.x * (1 + parameter.y)
  let v := parameter.y * (q + h)
  let r := radiusNumerator parameter.x parameter.y
  let normalized := dividePoint ⟨h, v⟩ q
  let native := (toSector quarter).eval point
  let rho := native.x * native.x + native.y * native.y
  have nativeCoordinates : Quadrant.unrotate quarter native = normalized := toSector_coordinates quarter point
  have nativeRead : native = Quadrant.rotate quarter normalized :=
    (Quadrant.rotate_unrotate quarter native).symm.trans (congrArg (Quadrant.rotate quarter) nativeCoordinates)
  have norm := Quadrant.rotate_radius quarter normalized
  rw [← nativeRead] at norm
  change rho = normalized.x * normalized.x + normalized.y * normalized.y at norm
  have qPositive : 0 < q :=
    Arithmetic.add_pos_of_pos_of_nonneg_direct (by decide)
      ((Arithmetic.sq_nonneg_direct parameter.y).trans_eq (by ring1))
  have qNonzero : q ≠ 0 := qPositive.ne'
  have rhoPositive : 0 < rho :=
    (show 0 < radiusSquared.eval (environment native) from overlap).trans_eq (radiusSquared_eval native)
  have rhoNonzero : rho ≠ 0 := rhoPositive.ne'
  have horizontal : normalized.x * q = h := Field.div_mul_cancel_of_ne _ _ qNonzero
  have vertical : normalized.y * q = v := Field.div_mul_cancel_of_ne _ _ qNonzero
  have radial : rho * q = r := by
    apply Field.mul_right_cancel_of_ne qNonzero
    calc
      _ = (normalized.x * q) * (normalized.x * q) + (normalized.y * q) * (normalized.y * q) := by
        rw [norm]
        ring1
      _ = h * h + v * v := by rw [horizontal, vertical]
      _ = _ := by dsimp only [-eq_self, -iff_self, h, v, q, r, radiusNumerator]; ring1
  have radialNonzero : r ≠ 0 := fun zero =>
    Field.mul_ne_zero_direct rhoNonzero qNonzero (radial.trans zero)
  have divided : dividePoint native rho = Quadrant.rotate quarter (dividePoint normalized rho) :=
    (congrArg (fun value => dividePoint value rho) nativeRead).trans (rotate_divide _ _ _).symm
  have switched := Transition.map_eval native overlap
  have image : Transition.map.eval native =
      Quadrant.rotate (Quadrant.reflected quarter)
        ⟨(dividePoint normalized rho).y, (dividePoint normalized rho).x⟩ := by
    rw [switched]
    change (⟨(dividePoint native rho).x, -(dividePoint native rho).y⟩ : Point Rational) = _
    rw [divided]
    exact (Quadrant.reflected_rotate quarter (dividePoint normalized rho)).symm
  have twice (numerator : Rational) : (numerator / q) / rho = numerator / r := by
    apply Field.div_eq_div_of_cross_mul rhoNonzero radialNonzero
    calc
      _ = (numerator / q) * (rho * q) := by rw [radial]
      _ = ((numerator / q) * q) * rho := by ring1
      _ = _ := by rw [Field.div_mul_cancel_of_ne _ _ qNonzero]
  refine ⟨radialNonzero, ?_⟩
  change Quadrant.unrotate (Quadrant.reflected quarter) (Transition.map.eval native) = _
  rw [image, Quadrant.unrotate_rotate]
  exact Point.ext (twice v) (twice h)

/-- Apply the actual quadrant rotation using its first unit axis. -/
private theorem rotate_axis (quarter : Quadrant) (point : Point Rational) :
    let axis := Quadrant.axis quarter
    Quadrant.rotate quarter point = ⟨axis.x * point.x - axis.y * point.y, axis.y * point.x + axis.x * point.y⟩ := by
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices quarter with rfl | rfl | rfl | rfl <;>
    apply Point.ext <;>
    simp only [-eq_self, -iff_self, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two,
      Quadrant.rotate_three] <;> ring1

/-- Apply the inverse actual quadrant rotation using its first unit axis. -/
private theorem unrotate_axis (quarter : Quadrant) (point : Point Rational) :
    let axis := Quadrant.axis quarter
    Quadrant.unrotate quarter point = ⟨axis.x * point.x + axis.y * point.y, -axis.y * point.x + axis.x * point.y⟩ := by
  have indices : ∀ index : Quadrant, index = 0 ∨ index = 1 ∨ index = 2 ∨ index = 3 := by decide
  rcases indices quarter with rfl | rfl | rfl | rfl <;>
    apply Point.ext <;>
    simp only [-eq_self, -iff_self, Quadrant.axis, Quadrant.rotate_zero, Quadrant.rotate_one, Quadrant.rotate_two,
      Quadrant.rotate_three, Quadrant.unrotate_zero, Quadrant.unrotate_one, Quadrant.unrotate_two,
      Quadrant.unrotate_three] <;> ring1

/-- Construct the actual compact transition to the reflected opposite stereographic triangle.

In the native unit axes, write `s = u + v`. The two numerators are
`v * (s * s + 1)` and `u * s` over the same degree-four denominator.
The original opposite stereographic change fixes the actual choice of quadrant.
-/
public def reflectedTransition (quarter : Quadrant) : RationalMap :=
  let source := Quadrant.axis quarter
  let target := Quadrant.axis (Quadrant.reflected quarter)
  let x : Sparse Rational 2 := Sparse.atom 0
  let y : Sparse Rational 2 := Sparse.atom 1
  let u := Sparse.add (Sparse.mul (Sparse.constant source.x) x) (Sparse.mul (Sparse.constant source.y) y)
  let v := Sparse.add (Sparse.mul (Sparse.constant (-source.y)) x) (Sparse.mul (Sparse.constant source.x) y)
  let s := Sparse.add u v
  let square := Sparse.add (Sparse.mul s s) (Sparse.constant 1)
  let second := Sparse.mul u s
  let first := Sparse.mul v square
  let denominator := Sparse.mul (Sparse.add second first) s
  let xNumerator := Sparse.sub
    (Sparse.mul (Sparse.constant target.x) first) (Sparse.mul (Sparse.constant target.y) second)
  let yNumerator := Sparse.add
    (Sparse.mul (Sparse.constant target.y) first) (Sparse.mul (Sparse.constant target.x) second)
  ⟨⟨xNumerator, denominator⟩, ⟨yNumerator, denominator⟩⟩

/-- The two compact coordinate expressions share their exact retained denominator. -/
public theorem reflectedTransition_denominators (quarter : Quadrant) :
    (reflectedTransition quarter).x.denominator = (reflectedTransition quarter).y.denominator := by
  unfold reflectedTransition
  rfl

/-- The compact map retains the algebraic numerator and denominator in the checked native axes. -/
private theorem reflectedTransition_readback (quarter : Quadrant) (point : Point Rational) :
    let parameter := Quadrant.unrotate quarter point
    let s := parameter.x + parameter.y
    let first := parameter.y * (s * s + 1)
    let second := parameter.x * s
    let denominator := (second + first) * s
    (reflectedTransition quarter).x.denominator.eval (environment point) = denominator ∧
      (reflectedTransition quarter).eval point =
        Quadrant.rotate (Quadrant.reflected quarter) (dividePoint ⟨first, second⟩ denominator) := by
  let parameter := Quadrant.unrotate quarter point
  let s := parameter.x + parameter.y
  let first := parameter.y * (s * s + 1)
  let second := parameter.x * s
  let denominator := (second + first) * s
  have firstAxis : parameter.x = (Quadrant.axis quarter).x * point.x + (Quadrant.axis quarter).y * point.y :=
    congrArg Point.x (unrotate_axis quarter point)
  have secondAxis : parameter.y = -(Quadrant.axis quarter).y * point.x + (Quadrant.axis quarter).x * point.y :=
    congrArg Point.y (unrotate_axis quarter point)
  have denominatorRead : (reflectedTransition quarter).x.denominator.eval (environment point) = denominator := by
    dsimp only [-eq_self, -iff_self, reflectedTransition]
    simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_atom, Sparse.eval_constant,
      Point.environment_zero, Point.environment_one]
    rw [← firstAxis, ← secondAxis]
  refine ⟨denominatorRead, ?_⟩
  change (reflectedTransition quarter).eval point =
    Quadrant.rotate (Quadrant.reflected quarter) (dividePoint ⟨first, second⟩ denominator)
  rw [rotate_divide]
  let numerators := (⟨first, second⟩ : Point Rational)
  have rotateFirst := congrArg Point.x (rotate_axis (Quadrant.reflected quarter) numerators)
  have rotateSecond := congrArg Point.y (rotate_axis (Quadrant.reflected quarter) numerators)
  apply Point.ext
  · change (reflectedTransition quarter).x.numerator.eval (environment point) /
      (reflectedTransition quarter).x.denominator.eval (environment point) =
        (Quadrant.rotate (Quadrant.reflected quarter) numerators).x / denominator
    rw [denominatorRead, rotateFirst]
    apply congrArg (fun scalar => scalar / denominator)
    dsimp only [-eq_self, -iff_self, reflectedTransition]
    simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_sub,
      Sparse.eval_constant, Sparse.eval_atom,
      Point.environment_zero, Point.environment_one]
    rw [← firstAxis, ← secondAxis]
  · change (reflectedTransition quarter).y.numerator.eval (environment point) /
      (reflectedTransition quarter).y.denominator.eval (environment point) =
        (Quadrant.rotate (Quadrant.reflected quarter) numerators).y / denominator
    rw [← reflectedTransition_denominators quarter, denominatorRead, rotateSecond]
    apply congrArg (fun scalar => scalar / denominator)
    dsimp only [-eq_self, -iff_self, reflectedTransition]
    simp only [-eq_self, -iff_self, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_constant, Sparse.eval_atom,
      Point.environment_zero, Point.environment_one]
    rw [← firstAxis, ← secondAxis]

/-- The compact map agrees with the original three maps on every actual reflected chart overlap.

The original hemisphere map must be defined and its actual image must
belong to the target sector. These original conditions also certify
the compact common denominator.
-/
public theorem reflectedTransition_read (quarter : Quadrant) (point : Point Rational)
    (overlap : Transition.Overlap ((toSector quarter).eval point))
    (target : Sector.Contains (Quadrant.reflected quarter) (Transition.map.eval ((toSector quarter).eval point))) :
    (reflectedTransition quarter).Defined point ∧
      (reflectedTransition quarter).eval point =
        (fromSector (Quadrant.reflected quarter)).eval (Transition.map.eval ((toSector quarter).eval point)) := by
  let parameter := Quadrant.unrotate quarter point
  let opposite := Quadrant.reflected quarter
  let image := Transition.map.eval ((toSector quarter).eval point)
  have input := reflectedInput_read quarter point overlap
  have originalNonzero : inverseDenominator (reflectedInput parameter.x parameter.y) ≠ 0 := by
    intro zero
    have defined := (fromSector_defined opposite image target).1
    apply defined
    exact (fromSector_denominator_eval opposite image).trans
      ((congrArg inverseDenominator input.2).trans zero)
  have reduced := reducedInverse parameter.x parameter.y input.1 originalNonzero
  have compact := reflectedTransition_readback quarter point
  have defined : (reflectedTransition quarter).x.Defined (environment point) :=
    fun zero => reduced.1 (compact.1.symm.trans zero)
  let s := parameter.x + parameter.y
  let first := parameter.y * (s * s + 1)
  let second := parameter.x * s
  let denominator := (second + first) * s
  have localRead : Quadrant.unrotate opposite ((fromSector opposite).eval image) =
      dividePoint ⟨first, second⟩ denominator := by
    rw [fromSector_coordinates, input.2]
    exact Point.ext reduced.2.1 reduced.2.2
  refine ⟨⟨defined, fun zero => defined ((congrArg (fun polynomial : Sparse Rational 2 =>
    polynomial.eval (environment point)) (reflectedTransition_denominators quarter)).trans zero)⟩, ?_⟩
  have transported := congrArg (Quadrant.rotate opposite) localRead
  rw [Quadrant.rotate_unrotate] at transported
  exact compact.2.trans transported.symm

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Triangle
