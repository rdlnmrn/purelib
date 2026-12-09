module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
public import Purelib.Approximation.Gaussian.Geometric.Apart
public import Purelib.Approximation.Gaussian.Geometric.Tail
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
public import Purelib.Data.Gaussian.Power.Residual.Bounds
import Purelib.Approximation.Rational.Geometric.Search

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Division preparation of original progressive power-sheet caches

The original polynomial observation bounds every retained parameter value
away from zero. One computed residual floor applies to all progressive
coordinate families on that same source region. A tail of each actual
cache family has a positive sample floor; its whole-ball preparation
preserves the original source, sample readings and operational value.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- A paid residual floor shared by the original parameter region's progressive power-sheet cache families. -/
@[expose] def ValuePreparation (_coordinates : Coordinates neighborhood) : Type :=
  { floor : Nat // quarterRadius 1 floor < site.denominatorValue / 16 }

/-- The original coordinate region retains one sixteenth of its observation quadrance after quarter scaling. -/
private theorem parameter_quarter_lower (coordinates : Coordinates neighborhood) {point : Gaussian.Basic.Canonical}
    (inside : coordinates.box.Contains point) :
    site.denominatorValue / 16 ≤ Gaussian.Norm.Basic.normSq (polynomial.eval point) / 4 := by
  have parameterLower := neighborhood.parameter_lower (coordinates.refines_original.contains inside)
  have quarterLower := Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_right_direct parameterLower
    (Fraction.Order.Field.inv_pos_direct (show (0 : Fraction.Rational) < 4 by decide)).le
  have scalar : (site.denominatorValue / 4) * (4 : Fraction.Rational)⁻¹ = site.denominatorValue / 16 := by
    rw [Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.mul_assoc]
    rw [show (4 : Fraction.Rational)⁻¹ * (4 : Fraction.Rational)⁻¹ = (16 : Fraction.Rational)⁻¹ by decide]
  exact scalar.symm.trans_le (quarterLower.trans_eq (Fraction.Field.div_eq_mul_inv_direct _ _).symm)

namespace ValuePreparation

variable {coordinates : Coordinates neighborhood} {input : GeometricApproximation}
  {inside : ∀ index, coordinates.box.Contains (input.sample index)}

/-- Compute one shared residual floor from the original observation's retained positive radicand quadrance. -/
@[expose] def ofCoordinates (coordinates : Coordinates neighborhood) : ValuePreparation coordinates :=
  ⟨Approximation.Rational.Geometric.Search.firstQuarterBelow 1 0 (site.denominatorValue / 16),
    Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate 1 (by decide) 0 (site.denominatorValue / 16)
      (Fraction.Order.Field.div_pos_direct site.denominatorValue_positive (by decide))⟩

/-- Retain the actual original progressive sample cache family with indices clamped to its stored residual floor. -/
@[expose] def retained (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside) :
    GeometricApproximation :=
  samples.geometric.tail preparation.val

/-- Every retained sample is exactly the same original cached reading at its stored maximum index. -/
theorem retained_sample (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside)
    (index : Nat) : (preparation.retained samples).sample index =
      samples.geometric.sample (max preparation.val index) :=
  rfl

/-- Every retained power sample pays a quarter of its same original parameter value's radicand quadrance. -/
theorem retained_residual (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside)
    (index : Nat) :
    Gaussian.Norm.Basic.normSq ((preparation.retained samples).sample index ^ degree.value -
      polynomial.eval (input.sample (max preparation.val index))) ≤
        Gaussian.Norm.Basic.normSq (polynomial.eval (input.sample (max preparation.val index))) / 4 := by
  have original := samples.sample_power_residual (max preparation.val index)
  have floorOrder : preparation.val ≤ max preparation.val index :=
    (Data.Nat.Order.max_eq_natMax preparation.val index).symm ▸ Data.Nat.Order.le_max_left preparation.val index
  have paid := (quarterRadius_antitone
    (show (0 : Fraction.Rational) ≤ 1 by decide) floorOrder).trans_lt preparation.property
  have bound := parameter_quarter_lower coordinates
    (inside (max preparation.val index))
  exact original.trans (paid.le.trans bound)

/-- The same original retained cache samples have a uniform positive clipped observation quadrance floor. -/
@[expose] def possibleApart (preparation : ValuePreparation coordinates)
    (samples : Progressive coordinates input inside) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation (preparation.retained samples).toApproximation).name.process :=
  (preparation.retained samples).possibleApart (min 1 (site.denominatorValue / 16))
    (Fraction.Order.Basic.lt_min (by decide)
      (Fraction.Order.Field.div_pos_direct site.denominatorValue_positive (by decide))) (by
      intro index
      have bound := parameter_quarter_lower coordinates
        (inside (max preparation.val index))
      exact (Fraction.Order.Basic.min_le_min (Fraction.Order.Basic.le_refl 1) bound).trans
        (Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive
          (preparation.retained_residual samples index)))

/-- Prepare the same original progressive cache tail for division using its retained positive sample floor. -/
@[expose] def value (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside) :
    CoherentNamed :=
  (preparation.retained samples).prepared (preparation.possibleApart samples)

/-- Whole-ball apartness belongs to the prepared value of those same original progressive caches. -/
@[expose] def apart (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside) :
    Name.Basic.Named.Apart (preparation.value samples).name :=
  (preparation.retained samples).preparedApart (preparation.possibleApart samples)

/-- The prepared value agrees operationally with its actual original progressive inverse-coordinate family. -/
@[expose] def equivalent (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside) :
    NamedEquivalent samples.value.name (preparation.value samples).name :=
  (Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (samples.geometric.tail_equivalent preparation.val)).trans
      ((preparation.retained samples).preparedEquivalent (preparation.possibleApart samples))

/-- The prepared value retains the original power equation at the same supplied coherent parameter stream. -/
@[expose] def equation (preparation : ValuePreparation coordinates) (samples : Progressive coordinates input inside) :
    NamedEquivalent (Name.Coherent.Power.positivePower (preparation.value samples) (degree.value - 1)).name
      (Horner.polynomialEval polynomial
        (CoherentNamed.ofApproximation input.toApproximation)).name :=
  (Name.Coherent.Power.positivePower_respects (preparation.value samples) samples.value
    (preparation.equivalent samples).symm (degree.value - 1)).trans samples.power_equation

/-- A fixed quotient of the original progressive value forces its actual denominator power to be operationally one.

The original value compares to the same retained division-prepared cache
tail. Quotient congruence transports the proposed fixed value, and its whole-
ball apartness cancels the original numerator without changing its source.
-/
@[expose] def unit_of_fixed_quotient (preparation : ValuePreparation coordinates)
    (samples : Progressive coordinates input inside) (denominator : CoherentNamed)
    (apart : Name.Basic.Named.Apart denominator.name) (count : Nat)
    (fixed : NamedEquivalent (CoherentNamed.divPower samples.value denominator apart count).name samples.value.name) :
    NamedEquivalent (Name.Coherent.Power.namedPower denominator count).name (CoherentNamed.Coherence.exact 1).name :=
  CoherentNamed.divPower.fixed_implies_unit_power (preparation.value samples) denominator
    (preparation.apart samples) apart count
    ((CoherentNamed.divPower.respects (preparation.value samples) samples.value denominator denominator apart apart
      (preparation.equivalent samples).symm (NamedEquivalent.refl _) count).trans
        (fixed.trans (preparation.equivalent samples)))

end ValuePreparation

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates.Progressive
