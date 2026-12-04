module

public import Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport
public import Purelib.Geometry.Rational.Plane.Turn.Lifted.Sum
import Purelib.Algebra.Quadratic.Pair.Basic
import Purelib.Data.Gaussian.Norm.Basic
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-!
# Algebraic octant parallel-transport holonomy on the round sphere

Proves purely rationally, with zero square roots, transcendental periods, or
`CoherentNamed` approximations, that parallel transport around any stereographic
octant boundary rotates every nonzero tangent vector by the exact lifted
quarter-turn in `Turn.Lifted 1` (`v ↦ (-v.im, v.re)`), with rational spread `1`
and cross `0`. Four octant holonomies compose to one exact full turn (hemisphere
Gauss–Bonnet) and eight octant holonomies compose to two exact full turns
(`χ(S²) = 2`).
-/

public section

namespace Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Algebra.Quadratic (Pair)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational.Plane.Turn
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.Transport (Fields)

/-- Positivity of the unit Euclidean turn parameter `1`. -/
theorem unitPositive : (0 : Rational) < 1 := by decide

/-- Convert a Gaussian rational tangent vector to its unit-parameter quadratic pair. -/
@[expose] def toPair (v : Canonical) : Pair Rational 1 := ⟨v.re, v.im⟩

/-- A nonzero Gaussian rational vector yields a nonzero quadratic pair. -/
theorem toPair_ne_zero {v : Canonical} (nonzero : v ≠ 0) : toPair v ≠ 0 := by
  intro zero
  apply nonzero
  exact Purelib.Data.Gaussian.Basic.ext (congrArg Pair.re zero) (congrArg Pair.im zero)

/-- The exact positive quarter-turn direction `(0, 1)` in `Turn.Direction 1`. -/
@[expose] def quarterTurnDirection : Direction 1 :=
  Direction.ofPair ⟨0, 1⟩ (by decide)

/-- The exact lifted positive quarter-turn in `Turn.Lifted 1`. -/
@[expose] def quarterTurn : Lifted 1 :=
  Lifted.positiveTurn unitPositive quarterTurnDirection

/-- Two octant quarter-turns compose to the exact positive half-turn. -/
theorem quarterTurn_compose_two :
    quarterTurn.compose quarterTurn = Lifted.halfTurn unitPositive := by
  apply Lifted.ext <;> decide

/-- Two positive half-turns compose to one exact full turn. -/
private theorem halfTurn_compose_two :
    (Lifted.halfTurn unitPositive).compose (Lifted.halfTurn unitPositive) =
      Lifted.fullTurn unitPositive := by
  apply Lifted.ext <;> decide

/-- Four octant quarter-turns compose to one exact full turn (hemisphere Gauss–Bonnet). -/
theorem quarterTurn_compose_four :
    Lifted.sum unitPositive (fun _ : Fin 4 => quarterTurn) (List.ofFn id) =
      Lifted.fullTurn unitPositive := by
  change quarterTurn.compose (quarterTurn.compose (quarterTurn.compose
    (quarterTurn.compose (Lifted.zero unitPositive)))) = Lifted.fullTurn unitPositive
  rw [Lifted.compose_zero, ← Lifted.compose_assoc, quarterTurn_compose_two,
    halfTurn_compose_two]

/-- Eight octant quarter-turns compose to two exact full turns (`χ(S²) = 2`). -/
theorem quarterTurn_compose_eight :
    Lifted.sum unitPositive (fun _ : Fin 8 => quarterTurn) (List.ofFn id) =
      Lifted.integerTurns unitPositive 2 := by
  change quarterTurn.compose (quarterTurn.compose (quarterTurn.compose (quarterTurn.compose
    (quarterTurn.compose (quarterTurn.compose (quarterTurn.compose
      (quarterTurn.compose (Lifted.zero unitPositive)))))))) = Lifted.integerTurns unitPositive 2
  have hFour : quarterTurn.compose (quarterTurn.compose (quarterTurn.compose quarterTurn)) =
      Lifted.fullTurn unitPositive := by
    rw [← Lifted.compose_assoc, quarterTurn_compose_two, halfTurn_compose_two]
  have hTwoFull : (Lifted.fullTurn unitPositive).compose (Lifted.fullTurn unitPositive) =
      Lifted.integerTurns unitPositive 2 := by
    apply Lifted.ext <;> decide
  have hSplit : quarterTurn.compose (quarterTurn.compose (quarterTurn.compose (quarterTurn.compose
      (quarterTurn.compose (quarterTurn.compose (quarterTurn.compose quarterTurn)))))) =
      (quarterTurn.compose (quarterTurn.compose (quarterTurn.compose quarterTurn))).compose
        (quarterTurn.compose (quarterTurn.compose (quarterTurn.compose quarterTurn))) := by
    symm
    rw [Lifted.compose_assoc, Lifted.compose_assoc, Lifted.compose_assoc]
  rw [Lifted.compose_zero, hSplit, hFour, hTwoFull]

/-- Multiplying a unit-parameter pair by `(0, 1)` performs the exact quarter-turn `⟨x, y⟩ ↦ ⟨-y, x⟩`. -/
theorem quarterPair_mul (v : Canonical) :
    (⟨0, 1⟩ : Pair Rational 1) * toPair v = toPair ⟨-v.im, v.re⟩ := by
  apply Pair.ext
  · rw [Pair.mul_re]
    change (0 : Rational) * v.re - 1 * 1 * v.im = -v.im
    ring1
  · rw [Pair.mul_im]
    change (0 : Rational) * v.im + 1 * v.re = v.re
    ring1

/-- The terminal parallel-transported vector of a nonzero initial vector is nonzero. -/
theorem terminal_ne_zero {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) (nonzero : initial ≠ 0) :
    (fields.curves.get 2).point 1 ≠ 0 := by
  rw [fields.terminal_value]
  intro zero
  apply nonzero
  have hRe := congrArg Canonical.re zero
  have hIm := congrArg Canonical.im zero
  change -initial.im = 0 at hRe
  change initial.re = 0 at hIm
  exact Purelib.Data.Gaussian.Basic.ext hIm (by
    calc initial.im = -(-initial.im) := by ring1
      _ = -0 := by rw [hRe]
      _ = 0 := by ring1)

/-- The canonical `Turn.Direction 1` of the initial parallel-transported vector. -/
@[expose] def initialDirection {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) (nonzero : initial ≠ 0) : Direction 1 :=
  Direction.ofPair (toPair ((fields.curves.get 0).point 0))
    (toPair_ne_zero (fields.initial_value.symm ▸ nonzero))

/-- The canonical `Turn.Direction 1` of the terminal parallel-transported vector. -/
@[expose] def terminalDirection {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) (nonzero : initial ≠ 0) : Direction 1 :=
  Direction.ofPair (toPair ((fields.curves.get 2).point 1))
    (toPair_ne_zero (terminal_ne_zero fields nonzero))

/-- **Algebraic octant parallel-transport holonomy (direction form)**:
for every stereographic quadrant and every nonzero initial tangent vector,
composing the initial direction with `quarterTurnDirection` equals the exact
parallel-transported terminal direction. -/
theorem holonomy_direction {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) (nonzero : initial ≠ 0) :
    Direction.multiply unitPositive quarterTurnDirection (initialDirection fields nonzero) =
      terminalDirection fields nonzero := by
  unfold quarterTurnDirection initialDirection terminalDirection
  rw [Direction.ofPair_mul]
  apply Direction.ofPair_congr
  rw [fields.initial_value, fields.terminal_value]
  exact quarterPair_mul initial

/-- **Algebraic octant parallel-transport holonomy (lifted-turn form)**:
composing any lifted turn whose direction is `initialDirection` with `quarterTurn`
projects to the exact parallel-transported `terminalDirection`. -/
theorem holonomy_lifted_direction {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) (nonzero : initial ≠ 0)
    (start : Lifted 1) (hStart : start.direction = initialDirection fields nonzero) :
    (quarterTurn.compose start).direction = terminalDirection fields nonzero := by
  rw [Lifted.compose_direction, hStart]
  exact holonomy_direction fields nonzero

/-- Starting along the positive real axis (`initial = 1`), the positive lifted turn
of the terminal parallel-transported vector is identically `quarterTurn`. -/
theorem holonomy_unit_axis {boundaries : Boundaries} {quarter : Quadrant}
    (fields : Fields boundaries quarter 1) :
    Lifted.positiveTurn unitPositive (terminalDirection fields (by decide)) = quarterTurn := by
  apply Lifted.ext
  · have hDir := holonomy_direction fields (by decide)
    have hInit : initialDirection fields (by decide) = Direction.one := by
      unfold initialDirection
      have hEq : toPair ((fields.curves.get 0).point 0) = (1 : Pair Rational 1) := by
        rw [fields.initial_value]; rfl
      exact (Direction.ofPair_congr _ (by decide) hEq).trans (by decide)
    rw [hInit, Direction.multiply_one] at hDir
    exact hDir.symm
  · rfl

/-- Exact Euclidean dot product vanishes between the initial and transported terminal vectors. -/
theorem holonomy_dot_zero {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) :
    let v := (fields.curves.get 0).point 0
    let w := (fields.curves.get 2).point 1
    v.re * w.re + v.im * w.im = 0 := by
  dsimp only
  rw [fields.initial_value, fields.terminal_value]
  change initial.re * (-initial.im) + initial.im * initial.re = 0
  ring1

/-- Exact rational quadrance of the transported terminal vector equals the initial quadrance. -/
theorem holonomy_quadrance_eq {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) :
    let v := (fields.curves.get 0).point 0
    let w := (fields.curves.get 2).point 1
    w.re ^ 2 + w.im ^ 2 = v.re ^ 2 + v.im ^ 2 := by
  dsimp only
  rw [fields.initial_value, fields.terminal_value]
  change (-initial.im) ^ 2 + initial.re ^ 2 = initial.re ^ 2 + initial.im ^ 2
  ring1

/-- Exact rational cross-product identity `(v × w)² = Q(v) · Q(w)` for octant holonomy. -/
theorem holonomy_cross_sq {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) :
    let v := (fields.curves.get 0).point 0
    let w := (fields.curves.get 2).point 1
    (v.re * w.im - v.im * w.re) ^ 2 = (v.re ^ 2 + v.im ^ 2) * (w.re ^ 2 + w.im ^ 2) := by
  dsimp only
  rw [fields.initial_value, fields.terminal_value]
  change (initial.re * initial.re - initial.im * (-initial.im)) ^ 2 =
    (initial.re ^ 2 + initial.im ^ 2) * ((-initial.im) ^ 2 + initial.re ^ 2)
  ring1

/-- Wildberger rational spread between the initial and parallel-transported terminal vectors is `1`. -/
theorem holonomy_spread_eq_one {boundaries : Boundaries} {quarter : Quadrant} {initial : Canonical}
    (fields : Fields boundaries quarter initial) (nonzero : initial ≠ 0) :
    let v := (fields.curves.get 0).point 0
    let w := (fields.curves.get 2).point 1
    (v.re * w.im - v.im * w.re) ^ 2 / ((v.re ^ 2 + v.im ^ 2) * (w.re ^ 2 + w.im ^ 2)) = 1 := by
  dsimp only
  rw [holonomy_cross_sq fields]
  have hQPos : 0 < initial.re ^ 2 + initial.im ^ 2 :=
    Purelib.Data.Gaussian.Norm.Basic.normSq_pos nonzero
  have hVPos : 0 < ((fields.curves.get 0).point 0).re ^ 2 + ((fields.curves.get 0).point 0).im ^ 2 := by
    rw [fields.initial_value]; exact hQPos
  have hWPos : 0 < ((fields.curves.get 2).point 1).re ^ 2 + ((fields.curves.get 2).point 1).im ^ 2 := by
    rw [holonomy_quadrance_eq fields]; exact hVPos
  have hProdNe : (((fields.curves.get 0).point 0).re ^ 2 + ((fields.curves.get 0).point 0).im ^ 2) *
      (((fields.curves.get 2).point 1).re ^ 2 + ((fields.curves.get 2).point 1).im ^ 2) ≠ 0 :=
    (Arithmetic.mul_pos_direct hVPos hWPos).ne'
  rw [Purelib.Data.Rat.Fraction.Field.div_eq_mul_inv_direct]
  exact Purelib.Data.Rat.Fraction.Field.mul_inv_cancel _ hProdNe

end Purelib.Geometry.Space.Sphere.Stereographic.Sector.Holonomy
