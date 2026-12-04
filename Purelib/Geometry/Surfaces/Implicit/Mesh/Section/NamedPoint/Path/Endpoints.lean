module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Path.Walk
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Cartesian
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Exact endpoint names of productive original level-set paths -/

namespace Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_of_nonnegative abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {equation : Sparse Rational 3}

/-- Read the supplied endpoint names at the original two closed unit clocks. -/
private def endpointPoint (path : Path box equation) (first last : PointApproximation box equation)
    (clock : Clock) : PointApproximation box equation :=
  if clock.val = 0 then first else if clock.val = 1 then last else path.point clock

/-- Use equivalent productive endpoint names without changing any interior path observation.

The original path modulus pays one third of the requested coordinate
tolerance. Two finite comparisons of the actual endpoint tails pay the
two possible endpoint changes with the same allowance.
-/
public def withEndpoints (path : Path box equation) (first last : PointApproximation box equation)
    (firstAgree : ∀ axis, Equivalent ((path.point Clock.first).realCoordinate axis).toApproximation
      (first.realCoordinate axis).toApproximation)
    (lastAgree : ∀ axis, Equivalent ((path.point Clock.last).realCoordinate axis).toApproximation
      (last.realCoordinate axis).toApproximation) : Path box equation where
  point := endpointPoint path first last
  control gap positive := by
    let share := gap / 3
    have sharePositive : 0 < share := Field.div_pos_direct positive (by decide +kernel)
    let base := path.control share sharePositive
    let start := GeometricApproximation.compareCartesianTails (path.point Clock.first).realCoordinate
      first.realCoordinate firstAgree share sharePositive 0 0
    let finish := GeometricApproximation.compareCartesianTails (path.point Clock.last).realCoordinate
      last.realCoordinate lastAgree share sharePositive 0 0
    let leftFloor := max start.val.1 start.val.2
    let rightFloor := max finish.val.1 finish.val.2
    let endpointFloor := max leftFloor rightFloor
    let floor := max base.val.2 endpointFloor
    refine ⟨(base.val.1, floor), ?_⟩
    intro source target clocks stage sufficient axis
    have baseReady : base.val.2 ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans sufficient
    have endpointsReady : endpointFloor ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans sufficient
    have leftReady : leftFloor ≤ stage := (Purelib.Data.Nat.Order.le_max_left _ _).trans endpointsReady
    have rightReady : rightFloor ≤ stage := (Purelib.Data.Nat.Order.le_max_right _ _).trans endpointsReady
    have corrected (clock : Clock) :
        ratAbs ((endpointPoint path first last clock).sample stage axis - (path.point clock).sample stage axis) ≤
          share := by
      unfold endpointPoint
      by_cases initial : clock.val = 0
      · rw [ite_eq_left initial]
        have same : clock = Clock.first := Subtype.ext initial
        rw [same]
        have nearby := start.property.2.2 ((Purelib.Data.Nat.Order.le_max_left _ _).trans leftReady)
          ((Purelib.Data.Nat.Order.le_max_right _ _).trans leftReady) axis
        change ratAbs ((realPoint (first.sample stage axis)).re -
          (realPoint ((path.point Clock.first).sample stage axis)).re) < share at nearby
        rw [realPoint_re, realPoint_re] at nearby
        exact nearby.le
      · rw [ite_eq_right initial]
        by_cases final : clock.val = 1
        · rw [ite_eq_left final]
          have same : clock = Clock.last := Subtype.ext final
          rw [same]
          have nearby := finish.property.2.2 ((Purelib.Data.Nat.Order.le_max_left _ _).trans rightReady)
            ((Purelib.Data.Nat.Order.le_max_right _ _).trans rightReady) axis
          change ratAbs ((realPoint (last.sample stage axis)).re -
            (realPoint ((path.point Clock.last).sample stage axis)).re) < share at nearby
          rw [realPoint_re, realPoint_re] at nearby
          exact nearby.le
        · rw [ite_eq_right final, sub_self, abs_of_nonnegative (Basic.le_refl _)]
          exact sharePositive.le
    let a := (path.point source).sample stage axis
    let b := (path.point target).sample stage axis
    let x := (endpointPoint path first last source).sample stage axis
    let y := (endpointPoint path first last target).sample stage axis
    change ratAbs (y - x) ≤ gap
    rw [show y - x = (y - b) + ((b - a) + (a - x)) by ring1]
    have initial : ratAbs (a - x) ≤ share := (abs_sub_comm_direct _ _).le.trans (corrected source)
    have near := base.property source target clocks stage baseReady axis
    have total : share + (share + share) = gap := by
      calc
        _ = share * 3 := by ring1
        _ = gap := Fraction.Field.div_mul_cancel_of_ne _ _ (by decide +kernel)
    exact (abs_add_le_direct _ _).trans ((Arithmetic.add_le_add_direct (corrected target)
      ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct near initial))).trans_eq total)

/-- The first exact endpoint keeps the supplied original point name. -/
public theorem withEndpoints_first (path : Path box equation) (first last : PointApproximation box equation)
    (firstAgree : ∀ axis, Equivalent ((path.point Clock.first).realCoordinate axis).toApproximation
      (first.realCoordinate axis).toApproximation)
    (lastAgree : ∀ axis, Equivalent ((path.point Clock.last).realCoordinate axis).toApproximation
      (last.realCoordinate axis).toApproximation) :
    (path.withEndpoints first last firstAgree lastAgree).point Clock.first = first := by
  change endpointPoint path first last Clock.first = first
  unfold endpointPoint
  rw [ite_eq_left (show Clock.first.val = 0 from rfl)]

/-- The last exact endpoint keeps the supplied original point name. -/
public theorem withEndpoints_last (path : Path box equation) (first last : PointApproximation box equation)
    (firstAgree : ∀ axis, Equivalent ((path.point Clock.first).realCoordinate axis).toApproximation
      (first.realCoordinate axis).toApproximation)
    (lastAgree : ∀ axis, Equivalent ((path.point Clock.last).realCoordinate axis).toApproximation
      (last.realCoordinate axis).toApproximation) :
    (path.withEndpoints first last firstAgree lastAgree).point Clock.last = last := by
  change endpointPoint path first last Clock.last = last
  unfold endpointPoint
  rw [ite_eq_right (by decide +kernel : Clock.last.val ≠ 0), ite_eq_left (show Clock.last.val = 1 from rfl)]

/-- Two original paths with a common named point join through the same exact endpoint observations. -/
public def Between.join {first middle last : PointApproximation box equation}
    (source : Between first middle) (target : Between middle last) : Between first last := by
  let seam := fun depth axis => (source.last_eq depth axis).trans (target.first_eq depth axis).symm
  let joined := source.path.join target.path seam
  refine ⟨joined, ?_, ?_⟩
  · intro depth axis
    exact (congrArg (fun point => point.sample depth axis)
      (join_first source.path target.path seam)).trans (source.first_eq depth axis)
  · intro depth axis
    exact (congrArg (fun point => point.sample depth axis)
      (join_last source.path target.path seam)).trans (target.last_eq depth axis)

/-- Reverse the original unit clock while retaining its checked domain. -/
@[expose] public def Clock.reverse (clock : Clock) : Clock :=
  ⟨1 - clock.val, Arithmetic.sub_nonneg_direct clock.property.2,
    (Arithmetic.sub_le_sub_left_direct clock.property.1 (1 : Rational)).trans_eq (by decide +kernel)⟩

/-- A path in reversed clock order retains the same requested clock and sample budgets. -/
public def reverse (path : Path box equation) : Path box equation where
  point clock := path.point clock.reverse
  control gap positive := by
    let paid := path.control gap positive
    refine ⟨paid.val, ?_⟩
    intro source target near stage enough axis
    apply paid.property source.reverse target.reverse _ stage enough axis
    change ratAbs ((1 - target.val) - (1 - source.val)) ≤ _
    rw [show (1 - target.val) - (1 - source.val) = source.val - target.val by ring1, abs_sub_comm_direct]
    exact near

/-- Reversal of an original path interchanges its two named endpoints. -/
public def Between.reverse {first last : PointApproximation box equation}
    (path : Between first last) : Between last first := by
  refine ⟨path.path.reverse, ?_, ?_⟩
  · intro depth axis
    have terminal : Clock.first.reverse = Clock.last := Subtype.ext (by decide +kernel)
    change (path.path.point Clock.first.reverse).sample depth axis = _
    rw [terminal]
    exact path.last_eq depth axis
  · intro depth axis
    have initial : Clock.last.reverse = Clock.first := Subtype.ext (by decide +kernel)
    change (path.path.point Clock.last.reverse).sample depth axis = _
    rw [initial]
    exact path.first_eq depth axis

end Purelib.Geometry.Surfaces.Implicit.PointApproximation.Path
