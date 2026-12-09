module

public import Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Product
import Purelib.Approximation.Gaussian.Exponential.LocalInjectivity
import Purelib.Approximation.Gaussian.Exponential.Progressive.Range.Congruence
public import Purelib.Approximation.Gaussian.Logarithm.Chart.Anchored.Exact
import Purelib.Approximation.Gaussian.Name.Coherent.Based
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Approximation.Gaussian.Pi.Polygon
import Purelib.Data.Rat.Interval.Bounds
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! Finite rational enclosures of the principal logarithm slope and quarter-turn readings. -/

public section
namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reading

open Purelib.Approximation.Gaussian
open Exponential.Progressive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent (CoherentNamed Cell)
open Logarithm.Chart.Anchored (AnchoredChart)
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open Constants (imaginaryUnit)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Enclosure (Ball)

/-- An eight-edge polygon enclosure for the positive imaginary quarter turn. -/
@[expose] def quarterBall : Ball := ⟨⟨0, 101 / 64⟩, 1 / 128, by decide +kernel⟩

private theorem phase_bound {p : Rational} (lower : 3 ≤ p) (upper : p ≤ 53 / 16) :
    quarterBall.Contains (imaginaryUnit * (Constants.half * RationalEmbedding.realPoint p)) := by
  let f := fun x : Rational => (1 / 2) * x - 101 / 64
  have mono {a b : Rational} (h : a ≤ b) : f a ≤ f b :=
    Arithmetic.sub_le_sub_right_direct (Arithmetic.mul_le_mul_of_nonneg_left_direct h (by decide)) _
  have square := Purelib.Geometry.Rational.Box.sq_le_endpoint_max (mono lower) (mono upper)
  have distance : normSq (imaginaryUnit * (Constants.half * RationalEmbedding.realPoint p) - quarterBall.center) =
      (f p) ^ 2 := by
    change (0 * ((1/2) * p - 0 * 0) - 1 * ((1/2) * 0 + 0 * p) - 0) ^ 2 +
      (0 * ((1/2) * 0 + 0 * p) + 1 * ((1/2) * p - 0 * 0) - 101/64) ^ 2 = ((1/2) * p - 101/64) ^ 2
    ring1
  exact distance.trans_le (square.trans (by decide +kernel))

/-- The original polygon state at which all quarter-phase readings enter the enclosure. -/
@[expose] def quarterState : AxisAngle.quarter.phase.name.process.State := ⟨(), (), (3 : Nat)⟩

/-- All candidates retained by the eight-edge quarter-phase state lie in its rational enclosure. -/
theorem quarter_inside {v : Canonical} (h : AxisAngle.quarter.phase.name.process.Possible quarterState v) :
    quarterBall.Contains v := by
  rcases h with ⟨i, y, hi, ⟨k, p, hk, ⟨n, later, sample⟩, rfl⟩, rfl⟩
  change i = imaginaryUnit at hi
  change k = Constants.half at hk
  change p = Pi.Polygon.sample n at sample
  rw [hi, hk, sample, Pi.Polygon.sample_eq_area]
  have bounds := Pi.Polygon.area_bounds_from_eight later
  exact phase_bound bounds.1 bounds.2

/-- The two zero-depth Cayley readings enclose all later readings of a nonzero unit-base slope. -/
@[expose] def unitSlopeBall (t : Rational) : Ball :=
  let mid : Canonical := ⟨1, t / 2⟩
  (AnchoredChart.linearBall (mid⁻¹ * (⟨1, t⟩ : Canonical))).add ((AnchoredChart.linearBall mid).add (Ball.point 0))

/-- Read the original two-step chart in its linear enclosure from the initial local depths. -/
def unitSlopeReading (t : Rational) (bound : t ^ 2 ≤ 1) :
    {s : (unitSlope t bound).name.process.State //
      ∀ {x}, (unitSlope t bound).name.process.Possible s x → (unitSlopeBall t).Contains x} :=
  AnchoredChart.atSlopeLinearReading (by decide : (1 : Canonical) ≠ 0) (CoherentNamed.Coherence.exact 0)
    Range.Exact.automaticExp_zero t bound (Ball.point 0) () (by
      intro x h
      change x = 0 at h
      exact h ▸ Ball.contains_point 0)

/-- A rational payment places every candidate from the supplied ball in a common logarithm cell. -/
theorem cell_contains (cell : Cell) (ball : Ball) (paid : 2 * (ball.radiusSq + normSq (ball.center - cell.center))
    ≤ cell.radiusSq) {x : Canonical} (h : ball.Contains x) :
    normSq (x - cell.center) ≤ cell.radiusSq :=
  (Norm.Bounds.normSq_sub_le_via _ ball.center _).trans ((Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.add_le_add_right_direct h _) (by decide)).trans paid)

attribute [local irreducible] Range.Name.named

/-- Equal exponentials identify two logarithm readings confined to the same finite cell. -/
def identify_at (cell : Cell) (small : cell.radiusSq ≤ 1 / 4) (l r : CoherentNamed)
    (ls : l.name.process.State) (rs : r.name.process.State)
    (hl : ∀ {x}, l.name.process.Possible ls x → normSq (x - cell.center) ≤ cell.radiusSq)
    (hr : ∀ {x}, r.name.process.Possible rs x → normSq (x - cell.center) ≤ cell.radiusSq)
    (exp : NamedEquivalent (Range.Name.named l.name) (Range.Name.named r.name)) :
    NamedEquivalent l.name r.name := by
  let leq := l.basedEquivalent ls
  let req := r.basedEquivalent rs
  let inj := Exponential.LocalInjectivity.LocalExpInjectivity.ofCell (l.based ls) (r.based rs) cell
    small ⟨hl⟩ ⟨hr⟩
  exact leq.trans ((inj.identify ((Range.Congruence.automaticExp_respects _ _ leq).symm.trans
    (exp.trans (Range.Congruence.automaticExp_respects _ _ req)))).trans req.symm)

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm.Reading

namespace Purelib.Topology.Chern.Analytic.PrincipalLogarithm

open Purelib.Approximation.Gaussian
open Exponential.Progressive
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Name.Coherent (Cell)
open Reading
open Purelib.Data.Gaussian
open Basic (Canonical)
open Norm.Basic (normSq)
open Constants (imaginaryUnit)
open Enclosure (Ball)

private def diagonalCell : Cell := ⟨⟨1 / 3, 4 / 5⟩, 1 / 4, by decide, by decide⟩

private theorem plus_paid :
    let b := unitSlopeBall 1
    2 * (b.radiusSq + normSq (b.center - diagonalCell.center)) ≤ diagonalCell.radiusSq := by decide +kernel

private theorem minus_paid :
    let b := quarterBall.add (unitSlopeBall (-1))
    2 * (b.radiusSq + normSq (b.center - diagonalCell.center)) ≤ diagonalCell.radiusSq := by decide +kernel

attribute [local irreducible] Range.Name.named

private abbrev diagonalSource := AxisAngle.quarter.phase.add (unitSlope (-1) (by decide))
private abbrev diagonalTarget := unitSlope 1 (by decide)

private def diagonalLeft : NamedEquivalent
    ((chart imaginaryUnit (by decide)).output.add (chart ⟨1, -1⟩ (by decide)).output).name diagonalSource.name :=
  Name.Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects _ _ _ _
    (AxisAngle.quarter.unit_output _) (unitSlope_equivalent (-1) (by decide))

private def diagonalRight : NamedEquivalent
    (sheetOutput (RayCocycle.rayCocycle imaginaryUnit ⟨1, -1⟩)
      (chart (imaginaryUnit * ⟨1, -1⟩) (by decide)).output).name diagonalTarget.name := by
  rw [show RayCocycle.rayCocycle imaginaryUnit ⟨1, -1⟩ = 0 by decide,
    output_congr (by decide : imaginaryUnit * (⟨1, -1⟩ : Canonical) = ⟨1, 1⟩) _ (by decide)]
  exact unitSlope_equivalent 1 (by decide)

/-- Adding a quarter turn carries the negative unit slope to the positive unit slope.
Both finite chart readings occupy one exponential injectivity cell. -/
def diagonalSlope : NamedEquivalent
    (AxisAngle.quarter.phase.add (unitSlope (-1) (by decide))).name (unitSlope 1 (by decide)).name := by
  have exp := (Range.Congruence.automaticExp_respects _ _ diagonalLeft).symm.trans
    ((product_exponentials imaginaryUnit ⟨1, -1⟩ (by decide) (by decide)).trans
      (Range.Congruence.automaticExp_respects _ _ diagonalRight))
  let minus := unitSlopeReading (-1) (by decide)
  let plus := unitSlopeReading 1 (by decide)
  exact identify_at diagonalCell (by decide) diagonalSource diagonalTarget (quarterState, minus.val) plus.val (by
    intro x h
    rcases h with ⟨a, b, ha, hb, rfl⟩
    exact cell_contains diagonalCell _ minus_paid (Ball.contains_add (quarter_inside ha) (minus.property hb)))
    (fun h => cell_contains diagonalCell _ plus_paid (plus.property h)) exp

/-- The positive quarter-turn carries the principal chart at one minus i to the one at one plus i. -/
def diagonalQuarter : ProductLaw imaginaryUnit ⟨1, -1⟩ (by decide) (by decide) :=
  Name.Coherent.Law.Basic.BitLaw.ofEquivalent (diagonalLeft.trans (diagonalSlope.trans diagonalRight.symm))

end Purelib.Topology.Chern.Analytic.PrincipalLogarithm
