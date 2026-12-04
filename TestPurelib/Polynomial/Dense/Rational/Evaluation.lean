module

import Purelib.Polynomial.Dense.Rational.Nonzero.Search.Interval
import Purelib.Polynomial.Dense.Rational.Nonzero.Search.List
import Purelib.Polynomial.Dense.Rational.Evaluation
import Purelib.Polynomial.Dense.Integer.Homogeneous
import Purelib.Polynomial.Dense.Rational.SignedRemainder.Variation
import Purelib.Polynomial.Elimination.Separated.Scalar
import scripts.checkpoint.Integration
import Init.Core
import Init.Data.Fin.Lemmas
import Purelib.Algebra.Modular.Fin
import Purelib.Algebra.Group.Basic
import Purelib.Algebra.Ring.Basic

namespace TestPurelib.Polynomial.Dense.Rational.Evaluation

open Purelib
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Polynomial.Dense.Rational.Basic (CoordinatePolynomial)
open Purelib.Polynomial.Dense.Rational
open Purelib.Polynomial.Dense.Rational.Evaluation
open IntegrationCheckpoint
open Purelib.Algebra.Modular.Fin (finCommRing)

example : (prepare ([1 / 2, -3 / 2, 1] : List Rational)).isZero 1 = true := by
  decide +kernel

example : (prepare ([1 / 2, -3 / 2, 1] : List Rational)).isZero 2 = true := by
  decide +kernel

example : (prepare ([1 / 2, -3 / 2, 1] : List Rational)).isZero 0 = false := by
  decide +kernel

example : Nonzero.Search.List.firstNonzeroPrepared
    (⟨[1 / 2, -3 / 2, 1]⟩ : CoordinatePolynomial) [1, 2, 2, 0] = some 0 := by
  decide +kernel

example : Nonzero.Search.List.firstNonzeroPrepared
    (⟨[0, 0]⟩ : CoordinatePolynomial) [1, -1, 0] = none := by
  decide +kernel

example : Nonzero.Search.List.firstNonzeroPrepared
    (⟨[]⟩ : CoordinatePolynomial) [] = none := by
  decide +kernel

/-- A small signed homogeneous residue remains reducible through the ordinary public imports. -/
example : (Polynomial.Dense.Integer.Homogeneous.modularEval 7 1 2
    (([1, -3, 2] : List Int).map fun value => (Fin.intCast value : Fin 7))).val = 3 := by
  decide +kernel

/-- The actual power field retains the original unit at exponent zero. -/
example {modulus : Nat} [NeZero modulus] (value : Fin modulus) :
    (finCommRing modulus).npow 0 value = (1 : Fin modulus) := rfl

/-- The actual power field multiplies its retained predecessor result by the same residue. -/
example {modulus : Nat} [NeZero modulus] (exponent : Nat) (value : Fin modulus) :
    (finCommRing modulus).npow (exponent + 1) value =
      Fin.mul ((finCommRing modulus).npow exponent value) value := rfl

/-- The actual scalar field retains the original zero at count zero. -/
example {modulus : Nat} [NeZero modulus] (value : Fin modulus) :
    (finCommRing modulus).nsmul 0 value = (0 : Fin modulus) := rfl

/-- The actual scalar field adds the same residue after its retained predecessor result. -/
example {modulus : Nat} [NeZero modulus] (count : Nat) (value : Fin modulus) :
    (finCommRing modulus).nsmul (count + 1) value =
      Fin.add ((finCommRing modulus).nsmul count value) value := rfl

/-- The actual power field returns the complete zero residue in the one-element carrier. -/
example : (finCommRing 1).npow 0 (0 : Fin 1) = (0 : Fin 1) := by decide +kernel

/-- The actual scalar field returns the complete zero residue in the one-element carrier. -/
example : (finCommRing 1).nsmul 5 (0 : Fin 1) = (0 : Fin 1) := by decide +kernel

/-- The actual power field retains the complete modular unit for a nontrivial carrier. -/
example : (finCommRing 7).npow 0 (3 : Fin 7) = (1 : Fin 7) := by decide +kernel

/-- The actual power field computes a complete nontrivial fifth-power residue. -/
example : (finCommRing 7).npow 5 (3 : Fin 7) = (5 : Fin 7) := by decide +kernel

/-- The actual scalar field computes a complete nontrivial repeated-sum residue. -/
example : (finCommRing 7).nsmul 4 (5 : Fin 7) = (6 : Fin 7) := by decide +kernel

/- Finite residue class fields consumed by the original modular evaluation operations. -/
namespace Residues

open Purelib.Algebra

/-- The original additive-group builder retains the finite residue operations. -/
@[reducible] def additiveGroup : AddGroup (Fin 17) :=
  Group.addGroupOfLeftAxioms Modular.Fin.fin_add_assoc Modular.Fin.fin_zero_add
    Modular.Fin.fin_neg_add_cancel

/-- The original ring builder retains its additive group and finite operations.

The existing modular laws supply the same original addition, multiplication,
zero, unit and negation. The supplied subtraction is addition after negation.
No local or global algebra instance is installed by this retained value. -/
@[reducible] def ring : CommRing (Fin 17) :=
  Ring.commRingOfAxioms Modular.Fin.fin_add_assoc Modular.Fin.fin_zero_add
    Modular.Fin.fin_neg_add_cancel Modular.Fin.fin_mul_assoc Modular.Fin.fin_mul_comm
    Modular.Fin.fin_one_mul Modular.Fin.fin_left_distrib
    (fun left right => left + -right) (fun _ _ => rfl)

/-- Scale a finite residue through the original additive-group scalar field. -/
public def groupScale (count : Nat) (value : Fin 17) : Fin 17 :=
  @NSMul.nsmul (Fin 17) additiveGroup.toSubNegMonoid.toAddMonoid.toNSMul count value

/-- Scale a finite residue through the ring's original retained additive parent. -/
public def ringScale (count : Nat) (value : Fin 17) : Fin 17 :=
  @NSMul.nsmul (Fin 17) ring.toRing.toSemiring.toAddCommMonoid.toAddMonoid.toNSMul
    count value

/-- Raise a finite residue through the ring's original multiplicative parent. -/
public def ringPower (exponent : Nat) (value : Fin 17) : Fin 17 :=
  @NPow.npow (Fin 17) ring.toRing.toSemiring.toMonoid.toNPow exponent value

/-- The additive-group field is the same original structural scalar procedure. -/
theorem groupScale_eq (count : Nat) (value : Fin 17) :
    groupScale count value =
      @nsmulRec (Fin 17) ⟨(0 : Fin 17)⟩ ⟨@Fin.add 17⟩ count value := (rfl)

/-- The ring's additive parent retains the same original structural procedure. -/
theorem ringScale_eq (count : Nat) (value : Fin 17) :
    ringScale count value =
      @nsmulRec (Fin 17) ⟨(0 : Fin 17)⟩ ⟨@Fin.add 17⟩ count value := (rfl)

/-- The ring's power field retains the original unit and multiplication. -/
theorem ringPower_eq (exponent : Nat) (value : Fin 17) :
    ringPower exponent value =
      @npowRec (Fin 17) ⟨(1 : Fin 17)⟩ ⟨@Fin.mul 17⟩ exponent value := (rfl)

/-- Three additions through the original additive-group field give fifteen. -/
theorem groupScale_three_five : groupScale 3 (5 : Fin 17) = (15 : Fin 17) := by
  decide

/-- Three additions through the retained ring parent give the same residue. -/
theorem ringScale_three_five : ringScale 3 (5 : Fin 17) = (15 : Fin 17) := by
  decide

/-- The original power field gives the residue of five cubed modulo seventeen. -/
theorem ringPower_three_five : ringPower 3 (5 : Fin 17) = (6 : Fin 17) := by
  decide

end Residues

/-- The public integer accumulator reduces at a signed input and zero denominator. -/
example : Polynomial.Dense.Integer.Homogeneous.homogeneousEval (-3) 0 [2, -7, 5] = 18 := by
  decide +kernel

/-- The public integer accumulator preserves leading zeros and a nontrivial denominator power. -/
example : Polynomial.Dense.Integer.Homogeneous.homogeneousEval (-3) 2 [0, 2, -7, 5] = 160 := by
  decide +kernel

/-- Expand the original homogeneous polynomial independently of its accumulator. -/
private def homogeneousExpansion (numerator : Int) (denominator : Nat) : List Int → Int
  | [] => 0
  | coefficient :: remaining =>
      coefficient * numerator ^ remaining.length +
        (denominator : Int) * homogeneousExpansion numerator denominator remaining

/-- A vanishing residue keeps exact fallback for a nonzero constant. -/
example : (match ((prepare ([7] : List Rational)).zeroTestUsing 7 [0] rfl 0).2 with
    | .isTrue _ => true
    | .isFalse _ => false) = false := by
  decide +kernel

/-- Read a retained numerator through an IO boundary so two forces stay separate native calls. -/
@[noinline] private def readCached (cached : Thunk Int) : IO Int := pure cached.get

/-- Check known complete residues from the actual returned finite-ring power and scalar fields.

The one-element carrier and nontrivial modulo-seven results are mathematical
expected values. The checks exercise the returned fields directly and supply
no native proof or execution-policy admission.
-/
private def checkFiniteRingFields : IO Unit := do
  unless (finCommRing 1).npow 0 (0 : Fin 1) = (0 : Fin 1) do
    throw (IO.userError "finite ring power at exponent zero changed the modulus-one residue")
  unless (finCommRing 1).nsmul 5 (0 : Fin 1) = (0 : Fin 1) do
    throw (IO.userError "finite ring scalar multiplication changed the modulus-one residue")
  unless (finCommRing 7).npow 0 (3 : Fin 7) = (1 : Fin 7) do
    throw (IO.userError "finite ring power at exponent zero changed the modulo-seven unit")
  unless (finCommRing 7).npow 5 (3 : Fin 7) = (5 : Fin 7) do
    throw (IO.userError "finite ring fifth power of three changed its modulo-seven residue")
  unless (finCommRing 7).nsmul 4 (5 : Fin 7) = (6 : Fin 7) do
    throw (IO.userError "finite ring fourfold sum of five changed its modulo-seven residue")

/-- Check exact rational values, ordered scans and endpoint sign variations.

Fixed fractional and nonmonic tables include leading and all-zero inputs,
repeated coordinates, empty scans and all three endpoint signs. Runtime checks
compare complete caches and original formulas without supplying native proofs.
-/
public def check : IO Unit := do
  checkFiniteRingFields
  let multiple := Data.Rat.Fraction.Cast.fromInt ((2147483647 : Int) * 2 ^ 256)
  for coefficients in ([[], [0, 0], [1 / 2, -3 / 2, 1], [0, 0, 1 / 2, -1],
      [-3 / 5, 0, 12 / 5], [multiple], [multiple, -multiple]] : List (List Rational)) do
    let p : CoordinatePolynomial := ⟨coefficients⟩
    let cached := prepare p.coeffs
    for points in ([[], [1, 2, 2, 0], [-2, 2, 3], [2, 2, 2], [-3, 0, 1, 3],
        [1 / 3, 1 / 2, -2 / 3]] : List (List Rational)) do
      for point in points do
        let originalValue := p.eval point
        let preparedValue := cached.evaluate point
        unless preparedValue = originalValue do
          throw (IO.userError "prepared homogeneous evaluation changed an exact original rational value")
        unless cached.isZero point = decide (originalValue = 0) do
          throw (IO.userError "integer zero classifier changed an original rational evaluation decision")
        let actualZero := match cached.zeroDecision point with
          | .isTrue _ => true
          | .isFalse _ => false
        unless actualZero = decide (originalValue = 0) do
          throw (IO.userError "modular zero decision changed an original rational evaluation predicate")
      let actual := Nonzero.Search.List.scanWithPrepared cached points
      let original := Nonzero.Search.List.scan p points
      unless actual.result = original.result do
        throw (IO.userError "prepared retained scan changed the original stopping result")
      unless actual.evaluations = original.evaluations do
        throw (IO.userError "prepared retained scan changed original ordered rational evaluations")
      unless Nonzero.Search.List.firstNonzeroWithPrepared cached points = Nonzero.Search.List.firstNonzero p points do
        throw (IO.userError "prepared scan changed an original ordered first-success or failure result")
      let table := fun index : Fin points.length => points[index.val]'index.isLt
      let indexed := Nonzero.Search.List.scanOfFn cached table
      unless indexed.result = original.result ∧ indexed.evaluations = original.evaluations do
        throw (IO.userError "indexed scan changed its original complete result or ordered rational cache")
      unless Nonzero.Search.List.firstNonzeroOfFn cached table = original.result do
        throw (IO.userError "projected indexed search changed its first hit or finite exhaustion")
    for modulus in ([1, 2, 7, 31, 2147483647] : List Nat) do
      if nonzero : modulus ≠ 0 then
        letI : NeZero modulus := ⟨nonzero⟩
        let residues : List (Fin modulus) := cached.cleared.coefficients.map Fin.intCast
        for point in ([0, 1, -1, 1 / 7, 1 / Data.Rat.Fraction.Cast.fromInt 2147483647] : List Rational) do
          let tested := cached.zeroTestUsing modulus residues rfl point
          let first ← readCached tested.1.val
          let second ← readCached tested.1.val
          let exact := cached.numerator point
          unless first = exact ∧ second = exact do
            throw (IO.userError "retained numerator forces changed the original exact integer")
          let actualZero := match tested.2 with
            | .isTrue _ => true
            | .isFalse _ => false
          unless actualZero = decide (p.eval point = 0) do
            throw (IO.userError "zero residue fallback changed the original exact polynomial decision")
      else throw (IO.userError "finite residue fixture supplied a zero modulus")
  for modulus in ([1, 2, 7, 31, 2147483647] : List Nat) do
    if nonzero : modulus ≠ 0 then
      letI : NeZero modulus := ⟨nonzero⟩
      for coefficients in ([[], [0], [1, -3, 2], [0, 0, -2, 7]] : List (List Int)) do
        let residues : List (Fin modulus) := coefficients.map Fin.intCast
        for numerator in ([-5, 0, 7] : List Int) do
          for denominator in ([0, 1, 2, 11] : List Nat) do
            let actual := Polynomial.Dense.Integer.Homogeneous.modularEval modulus numerator denominator residues
            let original := Polynomial.Dense.Integer.Homogeneous.homogeneousEval numerator denominator coefficients
            unless original = homogeneousExpansion numerator denominator coefficients do
              throw (IO.userError "homogeneous accumulator changed the original integer expansion")
            unless actual = (Fin.intCast original : Fin modulus) do
              throw (IO.userError "shared modular accumulator changed an original homogeneous integer residue")
    else throw (IO.userError "homogeneous residue fixture supplied a zero modulus")
  let fractional := (prepare ([-3 / 5, 0, 12 / 5] : List Rational)).evaluate (1 / 3)
  unless fractional.num = 7 ∧ fractional.den = 3 do
    throw (IO.userError "prepared nonzero homogeneous quotient lost its exact canonical numerator/denominator")
  let leading := (prepare ([0, 0, 1 / 2, -1] : List Rational)).evaluate (1 / 2)
  unless leading.num = -3 ∧ leading.den = 4 do
    throw (IO.userError "prepared leading-zero quotient lost its exact signed rational value")
  let empty := (prepare ([] : List Rational)).evaluate (-3 / 7)
  unless empty.num = 0 ∧ empty.den = 1 do
    throw (IO.userError "prepared empty-table zero fast path lost canonical zero")
  let polynomial : CoordinatePolynomial := ⟨[1 / 2, -3 / 2, 1]⟩
  let ordered := Nonzero.Search.List.scanPrepared polynomial [1, 2, 2, 0, 3]
  unless ordered.result = some 0 ∧ ordered.evaluations = [(1, 0), (2, 0), (2, 0), (0, 1)] do
    throw (IO.userError "prepared retained scan lost a missed occurrence or evaluated beyond its first hit")
  let exhausted := Nonzero.Search.List.scanPrepared polynomial [2, 1, 2]
  unless exhausted.result = none ∧ exhausted.evaluations = [(2, 0), (1, 0), (2, 0)] do
    throw (IO.userError "prepared exhausted scan dropped an original zero evaluation")
  let coefficientChains : List (List (List Rational)) :=
    [[], [[0, 0]], [[1], [-1], [0], [1]], [[1, 0], [-1, 0], [0, 0], [1, 0]],
      [[0, 1 / 2, -1], [1 / 2, -3 / 2, 1], [], [-3 / 5, 0, 12 / 5]]]
  for coefficients in coefficientChains do
    let chain : List CoordinatePolynomial := coefficients.map (fun values => ⟨values⟩)
    for point in ([-2, -1, 0, 1 / 3, 1 / 2, 1, 2, 3] : List Rational) do
      let original := Data.Rat.Sign.Variation.variation2 (chain.map fun polynomial => polynomial.eval point)
      let actual := SignedRemainder.Variation.Sturm.endpointVariation2 chain point
      unless actual = original do
        throw (IO.userError "integer endpoint signs changed the original doubled variation or zero transitions")
  System.IO.println "rational-zero: exact prepared values, retained ordered scans, roots and exhaustion checked"

/-- Check zero discrimination at one retained original Gaussian-polynomial axis coordinate.

The saved polynomial and rational coordinate are decoded from their actual
records. Its unchanged original scalar eliminant is constructed once; either
the shared projected scan or original rational discrimination is then evaluated
at that same coordinate in a separate measurable stage.
-/
public def checkStored (path : System.FilePath) (original : Bool) : IO Unit := do
  let raw : Data.Json ← loadJson path
  let coefficients : List GaussianData ← match raw.getObjValAs? (List GaussianData) "polynomial" with
    | .ok value => pure value
    | .error error => throw (IO.userError error)
  let parameterData : FractionData ← match raw.getObjValAs? FractionData "parameter" with
    | .ok value => pure value
    | .error error => throw (IO.userError error)
  let coefficients ← checked "original axis coefficients" (coefficients.mapM decodeGaussian)
  let point ← checked "original axis coordinate" (decodeFraction parameterData)
  let p : Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial := ⟨coefficients⟩
  let eliminated := Polynomial.Elimination.Separated.Scalar.scalarEliminant p
  System.IO.println s!"rational-zero: original scalar eliminant degree {eliminated.natDegree} retained"
  (← IO.getStdout).flush
  let answer ← if original then
      System.IO.println "rational-zero: original rational discrimination starts"
      (← IO.getStdout).flush
      pure (decide (eliminated.eval point = 0))
    else do
      let cached := prepare eliminated.coeffs
      System.IO.println s!"rational-zero: integer coefficient clearance complete; \
        {cached.cleared.coefficients.length} slots"
      (← IO.getStdout).flush
      let selected := Nonzero.Search.List.firstNonzeroOfFn cached (fun _ : Fin 1 => point)
      match selected with
      | none => pure true
      | some actual =>
          unless actual = point do
            throw (IO.userError "projected scan changed the retained original coordinate")
          pure false
  unless answer = false do
    throw (IO.userError "retained original safe coordinate became a zero")
  System.IO.println "rational-zero: retained original safe coordinate is nonzero"

end TestPurelib.Polynomial.Dense.Rational.Evaluation
