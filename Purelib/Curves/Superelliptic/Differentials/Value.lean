module

public import Purelib.Curves.Superelliptic.Differentials.Basic
public import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
public import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Laws
import Purelib.Tactic.QuotientFreeOmega

/-!
# Named monomial coefficients on the original power curve

The indexed coefficient is `x^i/y^j` at two coherent coordinates. Every denominator occurrence retains
an actual state of the same original sheet name and its uniform apartness
certificate. Path displacements belong to the integration model.
-/

public section

namespace Purelib.Curves.Superelliptic

open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Approximation.Gaussian.Name
open Purelib.Approximation.Gaussian.Name.Basic
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Name.Coherent.CoherentNamed
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Data

/-- Construct the named monomial coefficient at two original coherent curve coordinates.

The original differential index supplies both exponents. Repeated division
uses the same retained sheet owner and its original apartness certificate. -/
@[expose] def Differential.coefficient {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) (point : CoherentNamed)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name) : CoherentNamed :=
  CoherentNamed.divPower (Power.namedPower point differential.exponent)
    sheet apart differential.denominatorPower

/-- Equivalent original sheet names give operationally equivalent monomial coefficients. -/
@[expose] def Differential.coefficient_respects_sheet {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    (differential : Differential curve) (point : CoherentNamed)
    (first second : CoherentNamed) (firstApart : Named.Apart first.name)
    (secondApart : Named.Apart second.name) (equivalent : NamedEquivalent first.name second.name) :
    NamedEquivalent (differential.coefficient point first firstApart).name
      (differential.coefficient point second secondApart).name :=
  CoherentNamed.divPower.respects _ _ first second firstApart secondApart
    (NamedEquivalent.refl _) equivalent differential.denominatorPower

/-- The coefficient bound uses the original x process bound and sheet lower quadrance to their indexed powers. -/
theorem Differential.coefficient_centerBound {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) (point : CoherentNamed)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name) :
    (differential.coefficient point sheet apart).name.process.centerBound =
      point.name.process.centerBound ^ differential.exponent /
        apart.certificate.lowerSq ^ differential.denominatorPower := by
  unfold coefficient
  rw [CoherentNamed.divPower.centerBound, Power.namedPower_centerBound]

/-- Equivalent original x and y names preserve the indexed monomial coefficient with both denominator certificates. -/
@[expose] def Differential.coefficient_respects_coordinates {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    (differential : Differential curve) (firstPoint secondPoint firstSheet secondSheet : CoherentNamed)
    (firstApart : Named.Apart firstSheet.name) (secondApart : Named.Apart secondSheet.name)
    (points : NamedEquivalent firstPoint.name secondPoint.name)
    (sheets : NamedEquivalent firstSheet.name secondSheet.name) :
    NamedEquivalent (differential.coefficient firstPoint firstSheet firstApart).name
      (differential.coefficient secondPoint secondSheet secondApart).name :=
  CoherentNamed.divPower.respects _ _ firstSheet secondSheet firstApart secondApart
    (Power.namedPower_respects firstPoint secondPoint points differential.exponent) sheets differential.denominatorPower

/-- Every possible monomial coefficient reading retains an actual numerator-power reading and all denominator states. -/
theorem Differential.coefficient_possible_components {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) (point sheet : CoherentNamed)
    (apart : Named.Apart sheet.name) (state : (differential.coefficient point sheet apart).name.process.State)
    {candidate : Gaussian.Basic.Canonical}
    (possible : (differential.coefficient point sheet apart).name.process.Possible state candidate) :
    ∃ (numerator : Gaussian.Basic.Canonical)
      (denominators : Fin differential.denominatorPower → Gaussian.Basic.Canonical),
      (Power.namedPower point differential.exponent).name.process.Possible
        (CoherentNamed.divPower.numeratorState (Power.namedPower point differential.exponent)
          sheet apart differential.denominatorPower state) numerator ∧
      (∀ index, sheet.name.process.Possible
        (CoherentNamed.divPower.denominatorState (Power.namedPower point differential.exponent)
          sheet apart differential.denominatorPower state index) (denominators index)) ∧
      candidate = CoherentNamed.divPower.reading differential.denominatorPower numerator denominators :=
  CoherentNamed.divPower.possible_components (Power.namedPower point differential.exponent)
    sheet apart differential.denominatorPower state candidate possible

/-- A possible coefficient reading exposes every actual denominator occurrence.

The numerator is the exact Gaussian power at the displayed coordinate.
Denominator occurrences retain their original process states separately;
their successive quotient is the actual candidate of the coefficient name. -/
theorem Differential.coefficient_exact_possible_components {sheets : Nat}
    {DegreeShape : CoefficientPolynomial → Type} {curve : Curve sheets DegreeShape}
    (differential : Differential curve) (point : Gaussian.Basic.Canonical)
    (sheet : CoherentNamed) (apart : Named.Apart sheet.name)
    (state : (differential.coefficient (Coherence.exact point) sheet apart).name.process.State)
    {candidate : Gaussian.Basic.Canonical}
    (possible : (differential.coefficient (Coherence.exact point) sheet apart).name.process.Possible state candidate) :
    ∃ denominators : Fin differential.denominatorPower → Gaussian.Basic.Canonical,
      (∀ index, sheet.name.process.Possible
        (CoherentNamed.divPower.denominatorState
          (Power.namedPower (Coherence.exact point) differential.exponent)
          sheet apart differential.denominatorPower state index) (denominators index)) ∧
      candidate = CoherentNamed.divPower.reading differential.denominatorPower
        (point ^ differential.exponent) denominators := by
  rcases CoherentNamed.divPower.possible_components
      (Power.namedPower (Coherence.exact point) differential.exponent)
      sheet apart differential.denominatorPower state candidate possible with
    ⟨numerator, denominators, numeratorPossible, denominatorPossible, equal⟩
  have numeratorEqual := Power.namedPower_exact_possible_eq point differential.exponent
    (CoherentNamed.divPower.numeratorState
      (Power.namedPower (Coherence.exact point) differential.exponent)
      sheet apart differential.denominatorPower state) numeratorPossible
  rw [numeratorEqual] at equal
  exact ⟨denominators, denominatorPossible, equal⟩

/-- Multiplying one original monomial coefficient by the common sheet power clears its repeated denominator.

The original point, sheet and whole-ball apartness remain unchanged.
The indexed denominator bound pays the complementary natural power;
operational power splitting and repeated-division cancellation compare
these same process trees without identifying independent quotient readings.
-/
def Differential.coefficient_mul_power {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
    {curve : Curve sheets DegreeShape} (differential : Differential curve) (point sheet : CoherentNamed)
    (apart : Named.Apart sheet.name) :
    NamedEquivalent
      (CoherentNamed.mul (differential.coefficient point sheet apart) (Power.namedPower sheet (sheets - 1))).name
      (CoherentNamed.mul (Power.namedPower point differential.exponent)
        (Power.namedPower sheet (sheets - 1 - differential.denominatorPower))).name := by
  let numerator := Power.namedPower point differential.exponent
  let quotient := differential.coefficient point sheet apart
  let denominator := Power.namedPower sheet differential.denominatorPower
  let remainder := Power.namedPower sheet (sheets - 1 - differential.denominatorPower)
  have balance : differential.denominatorPower + (sheets - 1 - differential.denominatorPower) = sheets - 1 := by
    have bounded := differential.denominatorPower_bounds.2
    omega0
  let split := (Power.namedPower_add sheet differential.denominatorPower
    (sheets - 1 - differential.denominatorPower)).transport
      (congrArg (fun count => (Power.namedPower sheet count).name) balance) rfl
  let expanded := Congruence.coherentMul_respects quotient quotient (Power.namedPower sheet (sheets - 1))
    (CoherentNamed.mul denominator remainder) (NamedEquivalent.refl _) split
  let cancelled := Congruence.coherentMul_respects (CoherentNamed.mul quotient denominator) numerator
    remainder remainder (CoherentNamed.divPower.mul_cancel numerator sheet apart differential.denominatorPower)
    (NamedEquivalent.refl _)
  exact expanded.trans ((Laws.coherentMul_assoc quotient denominator remainder).symm.trans cancelled)

end Purelib.Curves.Superelliptic
