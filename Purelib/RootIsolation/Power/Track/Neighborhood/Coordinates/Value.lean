module

public import Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
public import Purelib.Approximation.Gaussian.Name.Coherent.Apart
public import Purelib.Approximation.Gaussian.Process.Apart.Preparation
public import Purelib.Approximation.Gaussian.Sequence.Tail
public import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Data.Nat.Order

open Purelib.Data.Rat.Geometric.QuarterRadius
/-!
# Division-safe values of original cached polynomial power-sheet coordinates

A finite residual floor makes a tail of the retained inverse coordinate's
own samples uniformly apart from zero. Whole-ball preparation consumes that
tail and preserves operational agreement with both original coordinate and
continued root names. It does not reconstruct a root sampling program.
-/

public section

namespace Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {degree : Nat.Positive.RootDegree} {count : Nat} {site : ObservationNeighborhood polynomial count}
  {ambient : Box} {track : Power.Track (polynomial.eval site.center) degree ambient}
  {neighborhood : Neighborhood polynomial degree site track}

/-- The original cached inverse track's residual scale for its actual displayed polynomial radicand. -/
@[expose] def valueResidualScale (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) : Fraction.Rational :=
  CoherentRoot.residualScale
    (Dense.Gaussian.Fibre.polynomial
      (Polynomial.Power.Gaussian.rootPolynomial (polynomial.eval site.center) degree)
      (polynomial.eval point - polynomial.eval site.center)) coordinates.inverse.state.box coordinate.source

/-- The original cached inverse track's value residual scale is nonnegative. -/
theorem valueResidualScale_nonneg (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) :
    0 ≤ coordinates.valueResidualScale point inside coordinate :=
  CoherentRoot.residualScale_nonneg _ _ coordinate.source

/-- A retained finite residual floor for division preparation of one original cached sheet coordinate.

The exact original coordinate and parameter region remain indices. The
floor pays a quarter of the actual nonzero polynomial radicand quadrance,
so every retained sample has a constructive positive lower quadrance.
-/
@[expose] def ValuePreparation (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) : Type :=
  { floor : Nat // quarterRadius
      (coordinates.valueResidualScale point inside coordinate) floor <
        Gaussian.Norm.Basic.normSq (polynomial.eval point) / 4 }

namespace ValuePreparation

variable {coordinates : Coordinates neighborhood} {point : Gaussian.Basic.Canonical}
  {inside : coordinates.box.Contains point} {coordinate : coordinates.Coordinate point inside}

/-- Compute and retain one residual floor using the same original cached inverse coordinate and actual radicand. -/
@[expose] def ofCoordinate (coordinates : Coordinates neighborhood) (point : Gaussian.Basic.Canonical)
    (inside : coordinates.box.Contains point) (coordinate : coordinates.Coordinate point inside) :
    ValuePreparation coordinates point inside coordinate :=
  let scale := coordinates.valueResidualScale point inside coordinate
  let target := Gaussian.Norm.Basic.normSq (polynomial.eval point) / 4
  ⟨Approximation.Rational.Geometric.Search.firstQuarterBelow scale 0 target,
    Approximation.Rational.Geometric.Search.firstQuarterBelow_accurate scale
      (coordinates.valueResidualScale_nonneg point inside coordinate) 0 target
      (Fraction.Order.Field.div_pos_direct
        (Gaussian.Norm.Basic.normSq_pos
          (neighborhood.parameter_nonzero (coordinates.refines_original.contains inside))) (by decide))⟩

/-- Retain the original cached coordinate samples, clamping only their indices to the stored residual floor. -/
@[expose] def input (preparation : ValuePreparation coordinates point inside coordinate) :
    Sequence.ApproximationData :=
  coordinate.input.toApproximation.tail preparation.val

/-- Every division-preparation sample is exactly the original cached sample at its retained maximum index. -/
theorem input_sample (preparation : ValuePreparation coordinates point inside coordinate) (index : Nat) :
    preparation.input.sample index = coordinate.input.sample (max preparation.val index) := rfl

/-- Every retained division-preparation sample pays the quarter-radicand power residual bound. -/
theorem input_residual (preparation : ValuePreparation coordinates point inside coordinate) (index : Nat) :
    Gaussian.Norm.Basic.normSq (preparation.input.sample index ^ degree.value - polynomial.eval point) <
      Gaussian.Norm.Basic.normSq (polynomial.eval point) / 4 :=
  (coordinates.input_power_residual point inside coordinate (max preparation.val index)).trans_lt
    ((quarterRadius_antitone
      (coordinates.valueResidualScale_nonneg point inside coordinate)
      ((Nat.Order.max_eq_natMax preparation.val index).symm ▸ Nat.Order.le_max_left preparation.val index)).trans_lt
        preparation.property)

/-- The same original cached sample tail has the clipped actual radicand quadrance as a positive candidate floor. -/
@[expose] def possibleApart (preparation : ValuePreparation coordinates point inside coordinate) :
    Process.Apart.Possible.PossibleApart preparation.input.toProcess where
  lowerSq := min 1 (Gaussian.Norm.Basic.normSq (polynomial.eval point) / 4)
  positive := Fraction.Order.Basic.lt_min (by decide)
    (Fraction.Order.Field.div_pos_direct
      (Gaussian.Norm.Basic.normSq_pos
        (neighborhood.parameter_nonzero (coordinates.refines_original.contains inside))) (by decide))
  lower := by
    intro state candidate possible
    rcases possible with ⟨later, _order, rfl⟩
    exact Gaussian.Power.Residual.Bounds.normSq_lower_of_power_residual degree.positive
      (preparation.input_residual later).le

/-- Read the original cached coordinate tail as a coherent persistent name. -/
@[expose] def raw (preparation : ValuePreparation coordinates point inside coordinate) : CoherentNamed :=
  CoherentNamed.ofApproximation preparation.input

/-- Prepare the original cached coordinate tail for whole-ball division using its retained positive floor. -/
@[expose] def value (preparation : ValuePreparation coordinates point inside coordinate) : CoherentNamed :=
  preparation.raw.apartify preparation.possibleApart

/-- Whole-ball apartness belongs to exactly the prepared name built from the original cached samples. -/
@[expose] def apart (preparation : ValuePreparation coordinates point inside coordinate) :
    Name.Basic.Named.Apart preparation.value.name :=
  { certificate := Process.Apart.Preparation.apartifyApart preparation.possibleApart }

/-- The prepared value's whole-ball floor retains one eighth of the clipped actual radicand floor. -/
theorem apart_lowerSq (preparation : ValuePreparation coordinates point inside coordinate) :
    preparation.apart.certificate.lowerSq = min 1 (Gaussian.Norm.Basic.normSq (polynomial.eval point) / 4) / 8 := rfl

/-- The whole-ball prepared value agrees operationally with its exact original inverse coordinate name. -/
@[expose] def coordinate_equivalent (preparation : ValuePreparation coordinates point inside coordinate) :
    NamedEquivalent coordinate.value.name preparation.value.name :=
  coordinate.value_equivalent_input.trans
    ((Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (coordinate.input.toApproximation.tail_equivalent preparation.val)).trans
        (preparation.raw.apartifyEquivalent preparation.possibleApart))

/-- The prepared cached value satisfies the original displayed polynomial power equation. -/
@[expose] def equation (preparation : ValuePreparation coordinates point inside coordinate) :
    NamedEquivalent (Name.Coherent.Power.positivePower preparation.value (degree.value - 1)).name
      (Name.Basic.Named.exact (polynomial.eval point)) :=
  (Name.Coherent.Power.positivePower_respects preparation.value coordinate.value
    preparation.coordinate_equivalent.symm (degree.value - 1)).trans
      (coordinates.power_equation point inside coordinate)

/-- The prepared cached value agrees with the same original continued neighborhood root throughout the parameter box. -/
@[expose] def original_equivalent (preparation : ValuePreparation coordinates point inside coordinate) :
    NamedEquivalent (neighborhood.value point (coordinates.refines_original.contains inside)).name
      preparation.value.name :=
  (coordinates.original_equivalent point inside coordinate).trans preparation.coordinate_equivalent

end ValuePreparation

end Purelib.RootIsolation.Power.Track.Neighborhood.Coordinates
