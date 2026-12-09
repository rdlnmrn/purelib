module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Slopes
public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reading
import Purelib.NumberTheory.Dirichlet.ComplexLog.Positive
import Purelib.Approximation.Gaussian.Logarithm.Local.Primitive
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
import Purelib.Data.Gaussian.RationalEmbedding

/-! Rational linear enclosures for products of two principal unit-base slope charts. -/

namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Name.Coherent (CoherentNamed Cell)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent.Arithmetic.Sum.Congruence (coherentAdd_respects)
open Exponential.Progressive
open Enclosure (Ball)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open RationalEmbedding (realPoint)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Approximation.Rat.Logarithm.Reduction (reducedArgument squaredArgument_le_ninth)
open Purelib.NumberTheory.Dirichlet
open Logarithm.Real.Progressive.Positive.Coherent renaming exact -> realLog
open Reading

private theorem radial_disk {r : Rational} (lo : 1 / 2 ≤ r) (hi : r ≤ 2) :
    normSq (realPoint (reducedArgument r)) ≤ 1 / 9 := by
  rw [RationalEmbedding.normSq_realPoint]
  exact squaredArgument_le_ninth lo hi

private abbrev localRadial (r : Rational) (lo : 1 / 2 ≤ r) (hi : r ≤ 2) : CoherentNamed :=
  CoherentNamed.ofApproximation (Logarithm.Local.Primitive.source (realPoint (reducedArgument r))
    (radial_disk lo hi)).toApproximation

private def radial_equivalent (r : Rational) (pos : 0 < r) (lo : 1 / 2 ≤ r) (hi : r ≤ 2) :
    NamedEquivalent (realLog r pos).name (localRadial r lo hi).name :=
  (positiveLog_exact_local r pos (radial_disk lo hi)).equivalent

/-- The linear enclosure of the positive radial logarithm on the closed Cayley chart. -/
@[expose] public def radialBall (r : Rational) : Ball :=
  ⟨Logarithm.Local.Horner.Sample.outputFactor (realPoint (reducedArgument r)), (1 / 27 : Rational) ^ 2, by decide⟩

private theorem radial_inside {r : Rational} {lo : 1 / 2 ≤ r} {hi : r ≤ 2} {v : Canonical}
    (seen : (localRadial r lo hi).name.process.Possible (0 : Nat) v) : (radialBall r).Contains v := by
  obtain ⟨j, _, rfl⟩ := seen
  exact Logarithm.Local.Horner.Sample.sample_linear_bound (radial_disk lo hi) j

private def phaseReading {axis : AxisAngle} (north : Bool) (which : axis = if north then .quarter else .zero) :
    {s : axis.phase.name.process.State // ∀ {v}, axis.phase.name.process.Possible s v →
      (if north then quarterBall else Ball.point 0).Contains v} := by
  subst axis
  cases north with
  | false => exact ⟨(), fun h => (show _ = (0 : Canonical) from h) ▸ Ball.contains_point 0⟩
  | true => exact ⟨quarterState, fun h => quarter_inside h⟩

/-- Bound the product chart by its two slope steps, its positive radial step and its signed quarter phase. -/
@[expose] public def productBall (r k : Rational) (north : Bool) : Ball :=
  (unitSlopeBall k).add ((radialBall r).add (if north then quarterBall else Ball.point 0))

private abbrev BallReading (x : CoherentNamed) (b : Ball) :=
  {s : x.name.process.State // ∀ {v}, x.name.process.Possible s v → b.Contains v}

private def addReading {x y : CoherentNamed} {a b : Ball} (xs : BallReading x a) (ys : BallReading y b) :
    BallReading (x.add y) (a.add b) :=
  ⟨(xs.val, ys.val), by
    rintro v ⟨p, q, hp, hq, rfl⟩
    exact Ball.contains_add (xs.property hp) (ys.property hq)⟩

attribute [local irreducible] Range.Name.named

private def identifyReadings {x y : CoherentNamed} {a b : Ball} (xs : BallReading x a) (ys : BallReading y b)
    (small : a.radiusSq ≤ 1 / 4) (paid : 2 * (b.radiusSq + normSq (b.center - a.center)) ≤ 1 / 4)
    (exp : NamedEquivalent (Range.Name.named x.name) (Range.Name.named y.name)) : NamedEquivalent x.name y.name := by
  let cell : Cell := ⟨a.center, 1 / 4, by decide, by decide⟩
  exact identify_at cell le_rfl x y xs.val ys.val (fun h => LE.le.trans (xs.property h) small)
    (fun h => cell_contains cell b paid (ys.property h)) exp

private theorem pair_radius (s t : Rational) : ((unitSlopeBall s).add (unitSlopeBall t)).radiusSq ≤ 1 / 4 := by
  let step : Rational := (1 / 27) ^ 2
  let slope := 2 * (step + 2 * (step + 0))
  change 2 * (slope + slope) ≤ 1 / 4
  decide +kernel

/-- A single rational comparison identifies the original slope charts when the product chart points east or north.

All three slopes use the linear Cayley enclosure at depth zero. The product's radial logarithm uses
the same finite estimate, and the north chart reads the original eight-edge polygon phase. -/
public def of_slope_balls (s t : Rational) (bs : s ^ 2 ≤ 1) (bt : t ^ 2 ≤ 1)
    (north : Bool) :
    let a : Canonical := ⟨1, s⟩
    let b : Canonical := ⟨1, t⟩
    let nz (x : Rational) : (⟨1, x⟩ : Canonical) ≠ 0 :=
      fun h => (by decide : (1 : Rational) ≠ 0) (congrArg Basic.re h)
    let c := coordinates (a * b) (Canonical.mul_ne_zero (nz s) (nz t))
    let left := (unitSlopeBall s).add (unitSlopeBall t)
    let right := productBall c.radius c.slope north
    c.axis = (if north then .quarter else .zero) → 1 / 2 ≤ c.radius → c.radius ≤ 2 →
    RayCocycle.rayCocycle a b = 0 →
    2 * (right.radiusSq + normSq (right.center - left.center)) ≤ 1 / 4 → SlopeLaw s t := by
  intro a b nz c left right axis lo hi sheet paid
  let radial := localRadial c.radius lo hi
  let l := (unitSlope s bs).add (unitSlope t bt)
  let r := (unitSlope c.slope c.bounded).add (radial.add c.axis.phase)
  have lEq : NamedEquivalent ((chart a (nz s)).output.add (chart b (nz t)).output).name l.name :=
    coherentAdd_respects _ _ _ _ (unitSlope_equivalent s bs) (unitSlope_equivalent t bt)
  have rEq : NamedEquivalent (sheetOutput (RayCocycle.rayCocycle a b)
      (chart (a * b) (Canonical.mul_ne_zero (nz s) (nz t))).output).name r.name := by
    rw [sheet]
    exact c.slope_output.trans (coherentAdd_respects _ _ _ _ (NamedEquivalent.refl _)
      (coherentAdd_respects _ _ _ _ (radial_equivalent _ c.positive lo hi) (NamedEquivalent.refl _)))
  have exp := (Range.Congruence.automaticExp_respects _ _ lEq).symm.trans
    ((product_exponentials a b (nz s) (nz t)).trans (Range.Congruence.automaticExp_respects _ _ rEq))
  have ls : BallReading l left := addReading (x := unitSlope s bs) (y := unitSlope t bt)
    (unitSlopeReading s bs) (unitSlopeReading t bt)
  have ps : BallReading c.axis.phase (if north then quarterBall else Ball.point 0) := phaseReading north axis
  have rs : BallReading radial (radialBall c.radius) := ⟨(0 : Nat), fun h => radial_inside h⟩
  have out : BallReading r right := addReading (x := unitSlope c.slope c.bounded) (y := radial.add c.axis.phase)
    (unitSlopeReading c.slope c.bounded) (addReading rs ps)
  have leq := identifyReadings (x := l) (y := r) (a := left) (b := right) ls out (pair_radius s t) paid exp
  exact Name.Coherent.Law.Basic.BitLaw.ofEquivalent (lEq.trans (leq.trans rEq.symm))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
