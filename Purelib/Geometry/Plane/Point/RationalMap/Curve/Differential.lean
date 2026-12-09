module

public import Purelib.Geometry.Plane.Point.RationalMap.Curve
import Purelib.Polynomial.Dense.Gaussian.Extensionality
import Purelib.Polynomial.Dense.Derivative

/-!
# Horizontal curve differential

The four derivatives are computed from the retained converted coordinate
tables. Their product-rule combinations are identified with the formal
derivatives of the original common-denominator curve.
-/

public section

namespace Purelib.Geometry.Plane.Point.RationalMap.Horizontal

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense
open Purelib.Polynomial.Dense.Basic (DensePolynomial)

/-- The finite Horner derivative state retains a normalized derivative component. -/
private theorem derivativeState_normalized (coefficients : List Canonical)
    (state : DensePolynomial Canonical × DensePolynomial Canonical)
    (normalized : state.2.normalize = state.2) :
    ((coefficients.foldl Derivative.derivativeStep state).2).normalize =
      (coefficients.foldl Derivative.derivativeStep state).2 := by
  induction coefficients generalizing state with
  | nil => exact normalized
  | cons coefficient tail ih =>
      change ((tail.foldl Derivative.derivativeStep (Derivative.derivativeStep state coefficient)).2).normalize = _
      apply ih
      exact DensePolynomial.normalize_add _ _

/-- The actual formal Gaussian derivative is a normalized dense table. -/
theorem derivative_normalized (polynomial : DensePolynomial Canonical) :
    (Gaussian.Derivative.derivative polynomial).normalize = Gaussian.Derivative.derivative polynomial := by
  change ((polynomial.coeffs.foldl Derivative.derivativeStep (0, 0)).2).normalize = _
  exact derivativeState_normalized _ _ DensePolynomial.normalize_zero

variable {map : RationalMap} {ordinate : Rational}

/-- The original curve numerator derivative is the exact table formed from the four original formal derivatives.

Finite coefficient extensionality uses the normalized tables and the formal
product, addition and scalar derivative laws. It proves table equality for
the same retained coordinate polynomials, including zero coefficients.
-/
theorem numerator_derivative_table (value : Horizontal map ordinate) :
    Gaussian.Derivative.derivative value.curve.numerator =
      (Gaussian.Derivative.derivative value.firstNumerator * value.secondDenominator +
        value.firstNumerator * Gaussian.Derivative.derivative value.secondDenominator) +
      DensePolynomial.scale (⟨0, 1⟩ : Canonical)
        (Gaussian.Derivative.derivative value.secondNumerator * value.firstDenominator +
          value.secondNumerator * Gaussian.Derivative.derivative value.firstDenominator) := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
  · exact derivative_normalized _
  · exact DensePolynomial.normalize_add _ _
  · intro point
    rewrite [value.curve_numerator]
    change (Derivative.derivative _).eval point = _
    rewrite [Derivative.eval_derivative_add, Derivative.eval_derivative_mul,
      Derivative.eval_derivative_scale, Derivative.eval_derivative_mul,
      DensePolynomial.eval_add, DensePolynomial.eval_add, DensePolynomial.eval_mul,
      DensePolynomial.eval_mul, DensePolynomial.eval_scale, DensePolynomial.eval_add,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    rfl

/-- The original product-denominator derivative is the exact product-rule table of its two retained factors. -/
theorem denominator_derivative_table (value : Horizontal map ordinate) :
    Gaussian.Derivative.derivative value.curve.denominator =
      Gaussian.Derivative.derivative value.firstDenominator * value.secondDenominator +
        value.firstDenominator * Gaussian.Derivative.derivative value.secondDenominator := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
  · exact derivative_normalized _
  · exact DensePolynomial.normalize_add _ _
  · intro point
    rewrite [value.curve_denominator]
    change (Derivative.derivative _).eval point = _
    rewrite [Derivative.eval_derivative_mul, DensePolynomial.eval_add,
      DensePolynomial.eval_mul, DensePolynomial.eval_mul]
    rfl

set_option genInjectivity false in
/-- Formal derivatives of one retained horizontal coordinate's converted numerator and denominator tables. -/
structure CoordinateDerivative {expression : Purelib.RationalFunctions.Multivariate.RationalFunction 2}
    {ordinate : Rational} (coord : Coordinate expression ordinate) where
  /-- Formal derivative of the retained numerator table. -/
  numerator : DensePolynomial Canonical
  /-- The numerator derivative retains its original table. -/
  numerator_eq : numerator = Gaussian.Derivative.derivative coord.numerator
  /-- Formal derivative of the retained denominator table. -/
  denominator : DensePolynomial Canonical
  /-- The denominator derivative retains its original table. -/
  denominator_eq : denominator = Gaussian.Derivative.derivative coord.denominator

set_option genInjectivity false in
/-- The original horizontal curve with all four actual converted-table derivatives and its combined differential.

Each derivative is tied to the same retained coordinate table. The curve
differential is indexed by the original curve and consumes those four caches
in its actual numerator and denominator derivative tables.
-/
structure Differential (value : Horizontal map ordinate) where
  /-- Formal derivatives of the retained first-coordinate tables. -/
  firstCoord : CoordinateDerivative value.firstCoord
  /-- Formal derivatives of the retained second-coordinate tables. -/
  secondCoord : CoordinateDerivative value.secondCoord
  /-- The actual original quotient curve differential. -/
  curve : value.curve.Differential
  /-- The curve numerator derivative consumes the four retained derivatives. -/
  curve_numerator : curve.numeratorDerivative =
    (firstCoord.numerator * value.secondDenominator + value.firstNumerator * secondCoord.denominator) +
      DensePolynomial.scale (⟨0, 1⟩ : Canonical)
        (secondCoord.numerator * value.firstDenominator + value.secondNumerator * firstCoord.denominator)
  /-- The curve denominator derivative consumes the retained denominator derivatives. -/
  curve_denominator : curve.denominatorDerivative =
    firstCoord.denominator * value.secondDenominator + value.firstDenominator * secondCoord.denominator

namespace Differential

/-- Formal derivative of the retained first numerator table. -/
abbrev firstNumerator {value : Horizontal map ordinate} (diff : Differential value) : DensePolynomial Canonical :=
  diff.firstCoord.numerator

/-- The first numerator derivative retains its original table. -/
theorem firstNumerator_eq {value : Horizontal map ordinate} (diff : Differential value) :
    diff.firstNumerator = Gaussian.Derivative.derivative value.firstNumerator :=
  diff.firstCoord.numerator_eq

/-- Formal derivative of the retained first denominator table. -/
abbrev firstDenominator {value : Horizontal map ordinate} (diff : Differential value) : DensePolynomial Canonical :=
  diff.firstCoord.denominator

/-- The first denominator derivative retains its original table. -/
theorem firstDenominator_eq {value : Horizontal map ordinate} (diff : Differential value) :
    diff.firstDenominator = Gaussian.Derivative.derivative value.firstDenominator :=
  diff.firstCoord.denominator_eq

/-- Formal derivative of the retained second numerator table. -/
abbrev secondNumerator {value : Horizontal map ordinate} (diff : Differential value) : DensePolynomial Canonical :=
  diff.secondCoord.numerator

/-- The second numerator derivative retains its original table. -/
theorem secondNumerator_eq {value : Horizontal map ordinate} (diff : Differential value) :
    diff.secondNumerator = Gaussian.Derivative.derivative value.secondNumerator :=
  diff.secondCoord.numerator_eq

/-- Formal derivative of the retained second denominator table. -/
abbrev secondDenominator {value : Horizontal map ordinate} (diff : Differential value) : DensePolynomial Canonical :=
  diff.secondCoord.denominator

/-- The second denominator derivative retains its original table. -/
theorem secondDenominator_eq {value : Horizontal map ordinate} (diff : Differential value) :
    diff.secondDenominator = Gaussian.Derivative.derivative value.secondDenominator :=
  diff.secondCoord.denominator_eq

/-- Adopt four supplied derivative tables for the original horizontal curve.

Each equality identifies a supplied table with the formal derivative of the
corresponding converted coordinate table. The curve differential combines the
supplied tables directly, retaining the original curve as its index.
-/
@[expose] def ofTables (value : Horizontal map ordinate)
    (firstNumerator firstDenominator secondNumerator secondDenominator : DensePolynomial Canonical)
    (firstNumerator_eq : firstNumerator = Gaussian.Derivative.derivative value.firstNumerator)
    (firstDenominator_eq : firstDenominator = Gaussian.Derivative.derivative value.firstDenominator)
    (secondNumerator_eq : secondNumerator = Gaussian.Derivative.derivative value.secondNumerator)
    (secondDenominator_eq : secondDenominator = Gaussian.Derivative.derivative value.secondDenominator) :
    Differential value :=
  ⟨⟨firstNumerator, firstNumerator_eq, firstDenominator, firstDenominator_eq⟩,
    ⟨secondNumerator, secondNumerator_eq, secondDenominator, secondDenominator_eq⟩,
    ⟨(firstNumerator * value.secondDenominator + value.firstNumerator * secondDenominator) +
        DensePolynomial.scale (⟨0, 1⟩ : Canonical)
          (secondNumerator * value.firstDenominator + value.secondNumerator * firstDenominator),
      by
        rw [firstNumerator_eq, firstDenominator_eq, secondNumerator_eq, secondDenominator_eq]
        exact value.numerator_derivative_table.symm,
      firstDenominator * value.secondDenominator + value.firstDenominator * secondDenominator,
      by
        rw [firstDenominator_eq, secondDenominator_eq]
        exact value.denominator_derivative_table.symm⟩,
    rfl, rfl⟩

/-- The adopted first numerator derivative is the supplied table. -/
theorem ofTables_firstNumerator (value : Horizontal map ordinate)
    (a b c d : DensePolynomial Canonical) (ha hb hc hd) :
    (ofTables value a b c d ha hb hc hd).firstNumerator = a := (rfl)

/-- The adopted first denominator derivative is the supplied table. -/
theorem ofTables_firstDenominator (value : Horizontal map ordinate)
    (a b c d : DensePolynomial Canonical) (ha hb hc hd) :
    (ofTables value a b c d ha hb hc hd).firstDenominator = b := (rfl)

/-- The adopted second numerator derivative is the supplied table. -/
theorem ofTables_secondNumerator (value : Horizontal map ordinate)
    (a b c d : DensePolynomial Canonical) (ha hb hc hd) :
    (ofTables value a b c d ha hb hc hd).secondNumerator = c := (rfl)

/-- The adopted second denominator derivative is the supplied table. -/
theorem ofTables_secondDenominator (value : Horizontal map ordinate)
    (a b c d : DensePolynomial Canonical) (ha hb hc hd) :
    (ofTables value a b c d ha hb hc hd).secondDenominator = d := (rfl)

end Differential

/-- The original curve numerator is the normalized first numerator when the second coordinate vanishes. -/
private theorem curve_numerator_normalized (value : Horizontal map ordinate)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    value.curve.numerator = value.firstNumerator.normalize := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
  · rw [value.curve_numerator]
    exact DensePolynomial.normalize_add _ _
  · exact DensePolynomial.normalize_normalize _
  · intro point
    rw [value.curve_numerator, zero, one,
      DensePolynomial.eval_add, DensePolynomial.eval_mul, DensePolynomial.eval_scale,
      DensePolynomial.eval_mul, DensePolynomial.eval_zero, DensePolynomial.eval_constant,
      DensePolynomial.eval_normalize, Purelib.Data.Gaussian.Basic.zero_mul, Purelib.Data.Gaussian.Basic.mul_one,
      Purelib.Data.Gaussian.Basic.mul_zero, Purelib.Data.Gaussian.Basic.add_zero]

/-- The original curve denominator is the normalized first denominator when the second denominator is one. -/
private theorem curve_denominator_normalized (value : Horizontal map ordinate)
    (one : value.secondDenominator = DensePolynomial.constant 1) :
    value.curve.denominator = value.firstDenominator.normalize := by
  apply Gaussian.Extensionality.gaussian_normalized_eq_of_eval_eq
  · rw [value.curve_denominator]
    exact DensePolynomial.normalize_mul _ _
  · exact DensePolynomial.normalize_normalize _
  · intro point
    rw [value.curve_denominator, one, DensePolynomial.eval_mul, DensePolynomial.eval_constant,
      DensePolynomial.eval_normalize, Purelib.Data.Gaussian.Basic.mul_one]

namespace Differential

/-- The saved curve numerator derivative is the first coordinate derivative for a zero second coordinate. -/
theorem firstNumerator_derivative (value : Horizontal map ordinate) (source : value.curve.Differential)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    source.numeratorDerivative = Gaussian.Derivative.derivative value.firstNumerator := by
  calc
    source.numeratorDerivative = Gaussian.Derivative.derivative value.curve.numerator :=
      source.numeratorDerivative_eq
    _ = Gaussian.Derivative.derivative value.firstNumerator.normalize :=
      congrArg Gaussian.Derivative.derivative (curve_numerator_normalized value zero one)
    _ = Gaussian.Derivative.derivative value.firstNumerator := Derivative.derivative_normalize _

/-- The saved curve denominator derivative is the first coordinate derivative when the second denominator is one. -/
theorem firstDenominator_derivative (value : Horizontal map ordinate) (source : value.curve.Differential)
    (one : value.secondDenominator = DensePolynomial.constant 1) :
    source.denominatorDerivative = Gaussian.Derivative.derivative value.firstDenominator := by
  calc
    source.denominatorDerivative = Gaussian.Derivative.derivative value.curve.denominator :=
      source.denominatorDerivative_eq
    _ = Gaussian.Derivative.derivative value.firstDenominator.normalize :=
      congrArg Gaussian.Derivative.derivative (curve_denominator_normalized value one)
    _ = Gaussian.Derivative.derivative value.firstDenominator := Derivative.derivative_normalize _

/-- Extract the four horizontal derivative tables from the saved original curve differential.

The actual second numerator is zero and its denominator is one. The first
coordinate tables are the supplied curve derivative caches; both second
coordinate derivatives are zero.
-/
@[expose] def ofCurve (value : Horizontal map ordinate) (source : value.curve.Differential)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    Differential value :=
  ofTables value source.numeratorDerivative source.denominatorDerivative 0 0
    (firstNumerator_derivative value source zero one) (firstDenominator_derivative value source one)
    (by rw [zero]; rfl) (by rw [one]; exact (Derivative.derivative_constant 1).symm)

/-- The extracted first numerator is the supplied curve numerator derivative cache. -/
theorem ofCurve_firstNumerator (value : Horizontal map ordinate) (source : value.curve.Differential)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    (ofCurve value source zero one).firstNumerator = source.numeratorDerivative := (rfl)

/-- The extracted first denominator is the supplied curve denominator derivative cache. -/
theorem ofCurve_firstDenominator (value : Horizontal map ordinate) (source : value.curve.Differential)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    (ofCurve value source zero one).firstDenominator = source.denominatorDerivative := (rfl)

/-- The extracted second numerator derivative is zero. -/
theorem ofCurve_secondNumerator (value : Horizontal map ordinate) (source : value.curve.Differential)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    (ofCurve value source zero one).secondNumerator = 0 := (rfl)

/-- The extracted second denominator derivative is zero. -/
theorem ofCurve_secondDenominator (value : Horizontal map ordinate) (source : value.curve.Differential)
    (zero : value.secondNumerator = 0) (one : value.secondDenominator = DensePolynomial.constant 1) :
    (ofCurve value source zero one).secondDenominator = 0 := (rfl)

end Differential

/-- Compute the original curve differential from its four converted-table derivatives. -/
@[expose] def differential (value : Horizontal map ordinate) : Differential value :=
  Differential.ofTables value
    (Gaussian.Derivative.derivative value.firstNumerator)
    (Gaussian.Derivative.derivative value.firstDenominator)
    (Gaussian.Derivative.derivative value.secondNumerator)
    (Gaussian.Derivative.derivative value.secondDenominator) rfl rfl rfl rfl

end Purelib.Geometry.Plane.Point.RationalMap.Horizontal
