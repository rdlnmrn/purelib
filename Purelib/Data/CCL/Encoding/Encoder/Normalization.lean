module
import Purelib.Data.Nat.Multiplication
import Purelib.Algebra.NatCast

public import Purelib.Data.CCL.Encoding.Block.Integral
public import Purelib.Data.CCL.Encoding.Encoder.Annulus
public import Purelib.Data.CCL.Encoding.Parser.Semantics.Basic
import Purelib.Data.GaussianInt.Fraction.Scale
import Purelib.Data.Gaussian.Power
import Purelib.Data.Gaussian.Field
import Purelib.Data.ComplexContinuedFraction.Encoding.Sector.Basic
import Purelib.Data.GaussianInt.Basic
import Purelib.Data.GaussianInt.Cancellation
import Purelib.Data.GaussianInt.Fraction.Basic
import Purelib.Data.List.BinaryPrefix.Basic
import Purelib.Data.Nat.BinaryNormalization
import Purelib.Data.Rat.Fraction.Basic
import Purelib.Data.Rat.Fraction.Cast.Order
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Projective.Line.Basic
import Purelib.Geometry.Projective.Line.Matrix
import Purelib.LinearAlgebra.Coordinates2.Matrix

import Purelib.Data.GaussianInt.Norm.Basic
import Purelib.Data.GaussianInt.Constants.Power
import Purelib.Data.GaussianInt.Power
import Purelib.Data.GaussianInt.Constants
import Purelib.Data.Rat.Fraction.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Gaussian.Norm.Basic
import Mathlib.Order.Basic
import Purelib.Tactic.Ring
public import Mathlib.Algebra.Field.Defs
meta import Purelib.Elab.ConstructiveInjectivity

section
public section
namespace Purelib.Data.CCL.Encoding.Encoder.Normalization

open Purelib.Algebra

open Purelib.Data
open Purelib.Data.CCL.Encoding
open Purelib.Data.GaussianInt.Fraction.Basic (SourceEncodingEncoderFracAlias)
open Purelib.Data.List
open Purelib.Geometry.Projective
open Purelib.LinearAlgebra.Coordinates2 renaming Matrix -> Matrix2

set_option genInjectivity false in
/-- Branch, header, radial-bracket, normalization and projective-reconstruction laws for an initial normalization
result. -/
structure InitialResultLaws (fraction : SourceEncodingEncoderFracAlias)
    (header : BinaryPrefix.Basic.SourceEncodingEncoderWordAlias)
    (kind : Parser.Syntax.BlockKind) (exponent : Nat)
    (radial : Matrix2.SourceEncodingEncoderIntegralMat2Alias) (annulus : Annulus) : Prop where
  /-- The initial header never uses the continuation-only loop branch. -/
  initial : kind = .initialHigh ∨ kind = .initialLow
  /-- The retained high exponent includes the initial high bit. -/
  highPositive : kind = .initialHigh → 1 ≤ exponent
  /-- The cached header is the exact original branch's unary word. -/
  headerSpec : header = kind.header exponent
  /-- The exact original fraction satisfies this retained half-open radial bracket. -/
  radialBracket : Parser.Semantics.Basic.radialBracket kind exponent fraction.value
  /-- The normalized value is the same retained annulus reading. -/
  normalizedValue : Parser.Semantics.Basic.normalizedValue kind exponent fraction.value = annulus.frac.value
  /-- The retained radial matrix maps this annulus pair to a point equivalent to the original source pair. -/
  radial_reconstruct :
    Line.Proj.Equivalent
      (Line.Matrix.act radial ⟨annulus.frac.numerator, annulus.frac.denominator⟩)
      ⟨fraction.numerator, fraction.denominator⟩
  /-- The denominator coordinate of that exact radial matrix image is nonzero. -/
  radial_den_ne :
    (Line.Matrix.act radial ⟨annulus.frac.numerator, annulus.frac.denominator⟩).q ≠ 0

set_option genInjectivity false in
/-- Retain an initial normalization header, integral radial matrix and exact annulus with reconstruction evidence.

The radial matrix sends the annulus's original displayed pair to a point equivalent to the input pair. Its retained
denominator coordinate is nonzero, preserving the same numerator, denominator and normalization witnesses. -/
structure InitialResult (fraction : SourceEncodingEncoderFracAlias) where
  /-- The exact initial high or low unary normalization word. -/
  header : BinaryPrefix.Basic.SourceEncodingEncoderWordAlias
  /-- The original high or low parser normalization branch. -/
  kind : Parser.Syntax.BlockKind
  /-- The cached original binary normalization exponent. -/
  exponent : Nat
  /-- The retained integral radial normalization matrix. -/
  radial : Matrix2.SourceEncodingEncoderIntegralMat2Alias
  /-- The exact normalized displayed fraction and closed annulus witness. -/
  annulus : Annulus
  /-- Branch, header, radial-bracket, normalization and projective-reconstruction laws. -/
  laws : InitialResultLaws fraction header kind exponent radial annulus

constructive_injectivity InitialResult

namespace InitialResult

/-- The initial header never uses the continuation-only loop branch. -/
theorem initial {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) : result.kind = .initialHigh ∨ result.kind = .initialLow :=
  result.laws.initial

/-- The retained high exponent includes the initial high bit. -/
theorem highPositive {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) : result.kind = .initialHigh → 1 ≤ result.exponent :=
  result.laws.highPositive

/-- The cached header is the exact original branch's unary word. -/
theorem headerSpec {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) : result.header = result.kind.header result.exponent :=
  result.laws.headerSpec

/-- The exact original fraction satisfies this retained half-open radial bracket. -/
theorem radialBracket {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) :
    Parser.Semantics.Basic.radialBracket result.kind result.exponent fraction.value :=
  result.laws.radialBracket

/-- The normalized value is the same retained annulus reading. -/
theorem normalizedValue {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) :
    Parser.Semantics.Basic.normalizedValue result.kind result.exponent fraction.value = result.annulus.frac.value :=
  result.laws.normalizedValue

/-- The retained radial matrix maps this annulus pair to a point equivalent to the original source pair. -/
theorem radial_reconstruct {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) :
    Line.Proj.Equivalent
      (Line.Matrix.act result.radial ⟨result.annulus.frac.numerator, result.annulus.frac.denominator⟩)
      ⟨fraction.numerator, fraction.denominator⟩ :=
  result.laws.radial_reconstruct

/-- The denominator coordinate of that exact radial matrix image is nonzero. -/
theorem radial_den_ne {fraction : SourceEncodingEncoderFracAlias}
    (result : InitialResult fraction) :
    (Line.Matrix.act result.radial ⟨result.annulus.frac.numerator, result.annulus.frac.denominator⟩).q ≠ 0 :=
  result.laws.radial_den_ne

end InitialResult

end Purelib.Data.CCL.Encoding.Encoder.Normalization

end

section
namespace Purelib.Data.CCL.Encoding.Encoder.Normalization

open Purelib.Algebra
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Data.Gaussian

/-- Natural high-scan bounds give the exact affine half-open radial bracket. -/
public theorem high_radial (fraction : GaussianInt.Fraction) (exponent : Nat)
    (lower : 2 ^ exponent * GaussianInt.normNat fraction.denominator ≤ GaussianInt.normNat fraction.numerator)
    (upper : GaussianInt.normNat fraction.numerator < 2 ^ (exponent + 1) * GaussianInt.normNat fraction.denominator) :
    Parser.Semantics.Basic.radialBracket .initialHigh exponent fraction.value := by
  have denominatorPositive := Fraction.Cast.Order.natCast_pos_direct
    (GaussianInt.normNat_pos fraction.denominatorNonzero)
  change (2 : Fraction.Rational) ^ exponent ≤ Basic.Canonical.normSq fraction.value ∧ _
  rewrite [← Norm.Basic.normSq_eq_canonical, GaussianInt.Fraction.normSq_value]
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos denominatorPositive).mpr
    have retained := Fraction.Cast.Order.natCast_le_direct lower
    simpa only [NatCast.mul, NatCast.pow, Nat.cast_ofNat, -eq_self, -iff_self] using retained
  · apply (Fraction.Order.Field.div_lt_iff_pos denominatorPositive).mpr
    have retained := Fraction.Cast.Order.natCast_lt_direct upper
    simpa only [NatCast.mul, NatCast.pow, Nat.cast_ofNat, -eq_self, -iff_self] using retained

/-- Natural low-scan bounds give the exact affine half-open radial bracket. -/
public theorem low_radial (fraction : GaussianInt.Fraction) (exponent : Nat)
    (lower : GaussianInt.normNat fraction.denominator ≤ 2 ^ exponent * GaussianInt.normNat fraction.numerator)
    (upper : 2 ^ exponent * GaussianInt.normNat fraction.numerator < 2 * GaussianInt.normNat fraction.denominator) :
    Parser.Semantics.Basic.radialBracket .initialLow exponent fraction.value := by
  have denominatorPositive := Fraction.Cast.Order.natCast_pos_direct
    (GaussianInt.normNat_pos fraction.denominatorNonzero)
  have scaled :
      (2 : Fraction.Rational) ^ exponent * Basic.Canonical.normSq fraction.value =
        ((2 ^ exponent * GaussianInt.normNat fraction.numerator : Nat) : Fraction.Rational) /
          (GaussianInt.normNat fraction.denominator : Fraction.Rational) := by
    rewrite [← Norm.Basic.normSq_eq_canonical, GaussianInt.Fraction.normSq_value,
      NatCast.mul, NatCast.pow, Nat.cast_ofNat,
      Fraction.Field.div_eq_mul_inv_direct, Fraction.Field.div_eq_mul_inv_direct]
    exact (Fraction.Field.mul_assoc _ _ _).symm
  change 1 ≤ (2 : Fraction.Rational) ^ exponent * Basic.Canonical.normSq fraction.value ∧ _
  rewrite [scaled]
  constructor
  · apply (Fraction.Order.Field.le_div_iff_pos denominatorPositive).mpr
    rewrite [Fraction.Field.one_mul]
    exact Fraction.Cast.Order.natCast_le_direct lower
  · apply (Fraction.Order.Field.div_lt_iff_pos denominatorPositive).mpr
    have retained := Fraction.Cast.Order.natCast_lt_direct upper
    simpa only [NatCast.mul, NatCast.pow, Nat.cast_ofNat, -eq_self, -iff_self] using retained

end Purelib.Data.CCL.Encoding.Encoder.Normalization
end

section
public section
namespace Purelib.Data.CCL.Encoding.Encoder.Normalization

open Purelib.Algebra

open Purelib.Data in
open Purelib.Data.CCL.Encoding in
open Purelib.Data.ComplexContinuedFraction.Encoding in
open Purelib.Data.Gaussian in
open Purelib.Data.GaussianInt.Fraction.Basic (SourceEncodingEncoderFracAlias) in
open Purelib.Data.Nat in
open Purelib.Data.Rat in
open Purelib.Geometry.Projective in
/-- Normalize a high-norm displayed fraction by scaling only its denominator by the retained integer gamma power.

The exact binary high scan chooses the exponent from the numerator and denominator norms. Store its unary header, scale
matrix, normalized annulus and reconstruction witnesses; the original numerator is unchanged. -/
@[expose] def initialHigh (fraction : SourceEncodingEncoderFracAlias) (_numeratorNonzero :
  fraction.numerator ≠ 0)
    (highBranch : 2 * GaussianInt.normNat fraction.denominator ≤ GaussianInt.normNat fraction.numerator) :
    Encoder.Normalization.InitialResult fraction := by
  let scan := BinaryNormalization.high
    (GaussianInt.normNat fraction.numerator) (GaussianInt.normNat fraction.denominator)
    (GaussianInt.normNat_pos fraction.denominatorNonzero) highBranch
  let denominator := GaussianInt.natPow GaussianInt.gammaInt scan.exponent * fraction.denominator
  have denominatorNonzero : denominator ≠ 0 :=
    GaussianInt.mul_ne_zero
      (GaussianInt.natPow_ne_zero GaussianInt.gammaInt (by decide) scan.exponent)
      fraction.denominatorNonzero
  let normalized : GaussianInt.Fraction := ⟨fraction.numerator, denominator, denominatorNonzero⟩
  have denominatorNorm :
      GaussianInt.normNat denominator = 2 ^ scan.exponent * GaussianInt.normNat fraction.denominator := by
    rw [show denominator = _ from rfl, GaussianInt.normNat_mul, GaussianInt.normNat_gammaInt_pow]
  have lower : GaussianInt.normNat normalized.denominator ≤ GaussianInt.normNat normalized.numerator := by
    dsimp only [normalized]
    rw [denominatorNorm]
    exact scan.lower
  have upper : GaussianInt.normNat normalized.numerator < 2 * GaussianInt.normNat normalized.denominator := by
    dsimp only [normalized]
    rw [denominatorNorm]
    calc
      GaussianInt.normNat fraction.numerator <
          2 ^ (scan.exponent + 1) * GaussianInt.normNat fraction.denominator := scan.upper
      _ = 2 * (2 ^ scan.exponent * GaussianInt.normNat fraction.denominator) := by
        rw [Nat.pow_succ, Nat.mul_comm (2 ^ scan.exponent) 2, Multiplication.mul_assoc]
  let entry : ComplexContinuedFraction.Encoding.Sector.Entry normalized.value := by
    rw [ComplexContinuedFraction.Encoding.Sector.Entry,
      ← Norm.Basic.normSq_eq_canonical, GaussianInt.Fraction.normSq_value]
    have denominatorPositive :
        (0 : Fraction.Basic.Rational) < (GaussianInt.normNat normalized.denominator : Nat) :=
      Fraction.Cast.Order.natCast_pos_direct
        (GaussianInt.normNat_pos normalized.denominatorNonzero)
    constructor
    · apply (Fraction.Order.Field.le_div_iff_pos denominatorPositive).2
      rw [Fraction.Field.one_mul]
      exact Fraction.Cast.Order.natCast_le_direct lower
    · apply (Fraction.Order.Field.div_lt_iff_pos denominatorPositive).2
      have castUpper := Fraction.Cast.Order.natCast_lt_direct upper
      simpa only [NatCast.mul, Nat.cast_ofNat] using castUpper
  refine
    { header := List.replicate scan.exponent true ++ [false]
      kind := .initialHigh
      exponent := scan.exponent
      radial := Line.Matrix.scale (GaussianInt.natPow GaussianInt.gammaInt scan.exponent)
      annulus := ⟨normalized, ⟨entry.1, entry.2.le⟩⟩
      laws :=
        { initial := .inl rfl
          highPositive := fun _ => scan.positive
          headerSpec := rfl
          radialBracket := high_radial fraction scan.exponent scan.lower scan.upper
          normalizedValue := ?_
          radial_reconstruct := ?_
          radial_den_ne := ?_ } }
  · change fraction.value * (Power.natPow Basic.Canonical.gamma scan.exponent)⁻¹ = normalized.value
    have scaled := GaussianInt.Fraction.Scale.value_of_scaled_den fraction normalized scan.exponent rfl rfl
    rewrite [← scaled]
    rewrite [Basic.mul_assoc, Basic.mul_comm normalized.value,
      ← Basic.mul_assoc, Basic.Canonical.mul_inv_cancel _
        (Power.natPow_ne_zero_direct Basic.Canonical.gamma (by decide) scan.exponent), Basic.one_mul]
    rfl
  · dsimp only [normalized, denominator, Line.Proj.Equivalent,
      Line.Matrix.act, Line.Matrix.scale]
    ring1
  · dsimp only [normalized, Line.Matrix.act, Line.Matrix.scale]
    rw [GaussianInt.zero_mul, GaussianInt.one_mul, GaussianInt.zero_add]
    exact denominatorNonzero
end Purelib.Data.CCL.Encoding.Encoder.Normalization

end

section
public section
namespace Purelib.Data.CCL.Encoding.Encoder.Normalization

open Purelib.Algebra

open Purelib.Data in
open Purelib.Data.CCL.Encoding in
open Purelib.Data.ComplexContinuedFraction.Encoding in
open Purelib.Data.Gaussian in
open Purelib.Data.GaussianInt.Fraction.Basic (SourceEncodingEncoderFracAlias) in
open Purelib.Data.Nat in
open Purelib.Data.Rat in
open Purelib.Geometry.Projective in
/-- Normalize a nonzero low-norm displayed fraction by scaling only its numerator by the retained integer gamma power.

The exact binary low scan chooses the exponent. Store the leading-false unary header, initial-low radial matrix and
normalized annulus with their original reconstruction and denominator witnesses. -/
@[expose] def initialLow (fraction : SourceEncodingEncoderFracAlias) (numeratorNonzero :
  fraction.numerator ≠ 0)
    (lowBranch : GaussianInt.normNat fraction.numerator < 2 * GaussianInt.normNat fraction.denominator) :
    Encoder.Normalization.InitialResult fraction := by
  let scan := BinaryNormalization.low
    (GaussianInt.normNat fraction.numerator) (GaussianInt.normNat fraction.denominator)
    (GaussianInt.normNat_pos numeratorNonzero) (GaussianInt.normNat_pos fraction.denominatorNonzero) lowBranch
  let numerator := GaussianInt.natPow GaussianInt.gammaInt scan.exponent * fraction.numerator
  let normalized : GaussianInt.Fraction := ⟨numerator, fraction.denominator, fraction.denominatorNonzero⟩
  have numeratorNorm :
      GaussianInt.normNat numerator = 2 ^ scan.exponent * GaussianInt.normNat fraction.numerator := by
    rw [show numerator = _ from rfl, GaussianInt.normNat_mul, GaussianInt.normNat_gammaInt_pow]
  have lower : GaussianInt.normNat normalized.denominator ≤ GaussianInt.normNat normalized.numerator := by
    dsimp only [normalized]
    rw [numeratorNorm]
    exact scan.lower
  have upper : GaussianInt.normNat normalized.numerator < 2 * GaussianInt.normNat normalized.denominator := by
    dsimp only [normalized]
    rw [numeratorNorm]
    exact scan.upper
  let entry : ComplexContinuedFraction.Encoding.Sector.Entry normalized.value := by
    rw [ComplexContinuedFraction.Encoding.Sector.Entry,
      ← Norm.Basic.normSq_eq_canonical, GaussianInt.Fraction.normSq_value]
    have denominatorPositive :
        (0 : Fraction.Basic.Rational) < (GaussianInt.normNat normalized.denominator : Nat) :=
      Fraction.Cast.Order.natCast_pos_direct
        (GaussianInt.normNat_pos normalized.denominatorNonzero)
    constructor
    · apply (Fraction.Order.Field.le_div_iff_pos denominatorPositive).2
      rw [Fraction.Field.one_mul]
      exact Fraction.Cast.Order.natCast_le_direct lower
    · apply (Fraction.Order.Field.div_lt_iff_pos denominatorPositive).2
      have castUpper := Fraction.Cast.Order.natCast_lt_direct upper
      simpa only [NatCast.mul, Nat.cast_ofNat] using castUpper
  refine
    { header := false :: List.replicate scan.exponent true ++ [false]
      kind := .initialLow
      exponent := scan.exponent
      radial := Block.Integral.lowScaleInt scan.exponent
      annulus := ⟨normalized, ⟨entry.1, entry.2.le⟩⟩
      laws :=
        { initial := .inr rfl
          highPositive := fun impossible => nomatch impossible
          headerSpec := rfl
          radialBracket := low_radial fraction scan.exponent scan.lower scan.upper
          normalizedValue := ?_
          radial_reconstruct := ?_
          radial_den_ne := ?_ } }
  · exact (GaussianInt.Fraction.Scale.value_of_scaled_num fraction normalized scan.exponent rfl rfl).symm
  · dsimp only [normalized, numerator, Block.Integral.lowScaleInt,
      Line.Proj.Equivalent, Line.Matrix.act]
    ring1
  · dsimp only [normalized, Block.Integral.lowScaleInt, Line.Matrix.act]
    rw [GaussianInt.zero_mul, GaussianInt.zero_add]
    exact GaussianInt.mul_ne_zero
      (GaussianInt.natPow_ne_zero GaussianInt.gammaInt (by decide) scan.exponent) fraction.denominatorNonzero
end Purelib.Data.CCL.Encoding.Encoder.Normalization

end
