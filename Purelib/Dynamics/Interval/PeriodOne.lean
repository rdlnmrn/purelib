module

public import Purelib.Dynamics.Interval.ReturnSite
public import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Horner.Orbit
import Purelib.Approximation.Gaussian.Name.Coherent.RealOrder.Transport
meta import Purelib.Elab.ConstructiveInjectivity

/-!
# Fixed-point construction from a self-covering B interval

Selects an original admitted fixed point of `Q_1 = P - X` directly inside a
self-covering `B` interval via `SelectedReturnSite.select`, using `bToB`
directly as the opposite weak return-sign witness without any pullback step.
-/

public section
namespace Purelib.Dynamics.Interval

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Ascending.Rational.Iteration
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Dynamics.Interval.EndpointCover

variable {polynomial : Ascending.Rational.Basic.CoefficientPolynomial}

set_option genInjectivity false in
/-- Complete period-one fixed-point construction from a retained `B → B` self-cover. -/
structure PeriodOne (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (b : OwnedInterval)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (rootRequest : Option Rational) where
  /-- The selected return site of `Q_1 = P - X` inside `B`. -/
  selected : SelectedReturnSite polynomial 1 b.full
  /-- The retained one-step Horner evaluation orbit `[x_0, P(x_0)]`. -/
  orbit : Horner.Orbit (gaussianTable polynomial) selected.channel 1
  /-- The orbit is built directly from the original polynomial and admitted channel. -/
  orbit_eq : orbit = Horner.orbit (gaussianTable polynomial) selected.channel 1

constructive_injectivity PeriodOne

namespace PeriodOne

/-- Construct a certified period-one fixed point directly inside a self-covering `B` interval. -/
def build (polynomial : Ascending.Rational.Basic.CoefficientPolynomial)
    (b : OwnedInterval)
    (bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial)) b.left b.right b.left b.right)
    (degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree)
    (rootRequest : Option Rational) :
    PeriodOne polynomial b bToB degree rootRequest := by
  let selected := SelectedReturnSite.select (polynomial := polynomial) (count := 1) b.full degree (by decide)
    rootRequest fun () =>
      match bToB with
      | .inl ⟨loLe, hiGe⟩ => .inl ⟨loLe, hiGe⟩
      | .inr ⟨hiLe, loGe⟩ =>
        .inr ⟨(RealOrder.WeakThenWeak.build (.inl b.order) loGe).bound,
          (RealOrder.WeakThenWeak.build hiLe (.inl b.order)).bound⟩
  let orbit := Horner.orbit (gaussianTable polynomial) selected.channel 1
  exact ⟨selected, orbit, rfl⟩

variable {b : OwnedInterval}
variable {bToB : Covers (Map.Gaussian.gaussianPolynomial (Ascending.ofAscending polynomial))
  b.left b.right b.left b.right}
variable {degree : 2 ≤ (Ascending.ofAscending polynomial).natDegree}
variable {rootRequest : Option Rational}

/-- The retained return table `Q_1 = P - X`. -/
@[expose] def table (result : PeriodOne polynomial b bToB degree rootRequest) :
    ReturnTable polynomial 1 :=
  result.selected.table

/-- The admitted fixed-point channel. -/
@[expose] def channel (result : PeriodOne polynomial b bToB degree rootRequest) : CoherentNamed :=
  result.selected.channel

/-- Both orbit coordinates stay weakly inside `B`. -/
def inB (result : PeriodOne polynomial b bToB degree rootRequest)
    (position : Fin 2) :
    Weak b.left (result.orbit.read position) × Weak (result.orbit.read position) b.right := by
  refine Fin.cases ?_ (fun tail => ?_) position
  · have readZero : result.orbit.read ⟨0, by decide⟩ = result.selected.point.channel := by
      rw [result.orbit.read_zero, result.selected.point_channel]
      rfl
    let outer := result.selected.point.outer
    exact readZero.symm ▸ ⟨outer.lowerBound, outer.upperBound⟩
  · have zeroTail : tail = ⟨0, by decide⟩ := Fin.ext (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ tail.isLt))
    rw [zeroTail]
    have readOne : result.orbit.read ⟨1, by decide⟩ = iterateChannel polynomial 1 result.selected.channel :=
      result.orbit.read_eq_iterate ⟨1, by decide⟩
    let outer := result.selected.point.outer
    have lower0 : Weak b.left result.selected.channel := by
      change Weak b.left result.selected.admitted.channel
      rw [← result.selected.point_channel]
      exact outer.lowerBound
    have upper0 : Weak result.selected.channel b.right := by
      change Weak result.selected.admitted.channel b.right
      rw [← result.selected.point_channel]
      exact outer.upperBound
    have lower1 : Weak b.left (iterateChannel polynomial 1 result.selected.channel) :=
      (RealOrder.WeakThenWeak.build lower0 (.inr result.selected.returns.symm)).bound
    have upper1 : Weak (iterateChannel polynomial 1 result.selected.channel) b.right :=
      (RealOrder.WeakThenWeak.build (.inr result.selected.returns) upper0).bound
    exact readOne.symm ▸ ⟨lower1, upper1⟩

end PeriodOne

end Purelib.Dynamics.Interval
end
