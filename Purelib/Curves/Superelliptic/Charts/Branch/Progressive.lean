module

public import Purelib.Curves.Superelliptic.Charts.Branch
public import Purelib.RootIsolation.Track.Inverse.CoordinateSamples
public import Purelib.Approximation.Gaussian.Geometric.Power
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric
import Purelib.Approximation.Gaussian.Arithmetic.Sampling
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Sum.Congruence
import Purelib.Geometry.Rational.Box.Basic
import Purelib.RootIsolation.Track.Basic
import Purelib.RootIsolation.Track.Inverse
import Purelib.Polynomial.Dense.Gaussian.Derivative.Separation.Basic
import Purelib.Polynomial.Dense.Gaussian.Roots.Linear.Coordinates

open Purelib.Approximation.Gaussian.Name
open Purelib.Polynomial.Dense.Gaussian
open Purelib.RootIsolation.Track

/-!
# Original branch coordinates over coherent parameter streams

The sheet power and inverse output are retained as executable geometric
data with their specification equalities. Higher-degree coordinates use
the same original inverse sample caches; the linear terminal applies its
retained affine inverse. Existing exact-point coordinates embed by retaining
their original root cache.
-/

public section

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation

variable {sheets : Nat}
  {DegreeShape : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape}

/-- Original inverse-coordinate samples over a retained sheet-power stream.

The affine terminal requires no further root data. Every higher-degree
entry retains the original inverse sample family for the same indexed
branch, with target containment transported by the scalar sample law.
Both cases cache their geometric output with its defining equality.
-/
@[expose] def ProgressiveData (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (input : GeometricApproximation) (inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage))
    (power : GeometricApproximation) (powerLaw : ∀ stage, power.sample stage = input.sample stage ^ sheets) :
    Type 1 := by
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          exact ULift.{1} { output : GeometricApproximation // output =
            (GeometricApproximation.exact terminal.point).add
              (power.mul (GeometricApproximation.exact realization.down.leading⁻¹)) }
      | higher _ _ =>
          let Samples := Inverse.Neighborhood.CoordinateSamples (realization.get index) power (by
            intro stage
            rw [powerLaw stage]
            exact (realization.get index).fibre.power_inside ⟨sheets, positive⟩ _ (inside stage))
          exact (original : Samples) × { output : GeometricApproximation // output = original.geometric }

/-- A retained sheet-power stream and its original branch inverse-coordinate caches.

The input, its coordinate-box witnesses and the original branch occurrence
remain indices. The executable power is a value, so consumers reuse its
stored arithmetic data rather than reconstructing a power through a type.
-/
@[expose] def Progressive (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (input : GeometricApproximation) (inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage)) :
    Type 1 :=
  (power : { value : GeometricApproximation // ∀ stage, value.sample stage = input.sample stage ^ sheets }) ×
    ProgressiveData neighborhoods index input inside power.val power.property

namespace Progressive

/-- The saved affine output has the original synchronized scalar samples. -/
private theorem affine_sample (center factor : Gaussian.Basic.Canonical)
    (input output : GeometricApproximation)
    (saved : output = (GeometricApproximation.exact center).add
      (input.mul (GeometricApproximation.exact factor))) (stage : Nat) :
    output.sample stage = center + input.sample stage * factor :=
  congrArg (fun value : GeometricApproximation => value.sample stage) saved

/-- A supplied synchronized affine output realizes the original named affine arithmetic.

The output is retained executable data. The comparison-side product is the
original arithmetic auxiliary; the final sum bridge consumes the supplied
output and its scalar sample law without constructing another sum cache.
-/
private def affine_named (center factor : Gaussian.Basic.Canonical)
    (input output : GeometricApproximation)
    (samples : ∀ stage, output.sample stage = center + input.sample stage * factor) :
    NamedEquivalent
      (CoherentNamed.add (CoherentNamed.Coherence.exact center)
        (CoherentNamed.mul (CoherentNamed.ofApproximation input.toApproximation)
          (CoherentNamed.Coherence.exact factor))).name
      output.toApproximation.toNamed := by
  let product := input.mul (GeometricApproximation.exact factor)
  let productName := CoherentNamed.mul (CoherentNamed.ofApproximation input.toApproximation)
    (CoherentNamed.Coherence.exact factor)
  have productComparison : NamedEquivalent productName.name product.toApproximation.toNamed :=
    (Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      (CoherentNamed.ofApproximation input.toApproximation) (CoherentNamed.ofApproximation input.toApproximation)
      (CoherentNamed.Coherence.exact factor)
      (CoherentNamed.ofApproximation (GeometricApproximation.exact factor).toApproximation)
      (NamedEquivalent.refl _) (Geometric.exact_equivalent factor)).trans
        (Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise input.toApproximation
          (GeometricApproximation.exact factor).toApproximation product.toApproximation (by intro stage; rfl))
  exact (Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (CoherentNamed.Coherence.exact center)
    (CoherentNamed.ofApproximation (GeometricApproximation.exact center).toApproximation)
    productName (CoherentNamed.ofApproximation product.toApproximation)
    (Geometric.exact_equivalent center) productComparison).trans
      (Arithmetic.Sampling.addToNamed_equivalent_pointwise
        (GeometricApproximation.exact center).toApproximation product.toApproximation
        output.toApproximation (by
          intro stage
          exact (GeometricApproximation.toApproximation_sample output stage).trans (samples stage)))

/-- Retain the affine output computed from the same exact center, leading coefficient and power stream. -/
@[expose] def terminalOutput {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (data : Roots.Linear.RootData polynomial) (center : Gaussian.Basic.Canonical)
    (power : GeometricApproximation) :
    {output : GeometricApproximation // output = (GeometricApproximation.exact center).add
      (power.mul (GeometricApproximation.exact data.leading⁻¹))} :=
  ⟨(GeometricApproximation.exact center).add (power.mul (GeometricApproximation.exact data.leading⁻¹)), rfl⟩

/-- The unrestricted terminal view retains the same original power and affine output caches.

The original linear polynomial and its exact source center remain indices.
No coordinate-box witness is needed for its globally defined affine inverse.
The tuple is exactly the terminal branch of the original progressive view.
-/
@[expose] def Terminal {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
    (data : Roots.Linear.RootData polynomial) (center : Gaussian.Basic.Canonical)
    (exponent : Nat) (input : GeometricApproximation) : Type 1 :=
  (power : {value : GeometricApproximation // ∀ stage, value.sample stage = input.sample stage ^ exponent}) ×
    ULift.{1} {output : GeometricApproximation // output = (GeometricApproximation.exact center).add
      (power.val.mul (GeometricApproximation.exact data.leading⁻¹))}

namespace Terminal

variable {polynomial : Dense.Gaussian.Basic.CanonicalCoefficients.CoefficientPolynomial}
  {data : Roots.Linear.RootData polynomial} {center : Gaussian.Basic.Canonical}
  {exponent : Nat} {input : GeometricApproximation}

/-- Construct the unrestricted terminal from the supplied complete power cache. -/
@[expose] def ofPower (data : Roots.Linear.RootData polynomial) (center : Gaussian.Basic.Canonical)
    (exponent : Nat) (input power : GeometricApproximation)
    (powerLaw : ∀ stage, power.sample stage = input.sample stage ^ exponent) :
    Terminal data center exponent input :=
  ⟨⟨power, powerLaw⟩, ⟨terminalOutput data center power⟩⟩

/-- Compute one power cache and its unrestricted terminal affine output. -/
def ofInput (data : Roots.Linear.RootData polynomial) (center : Gaussian.Basic.Canonical)
    (exponent : Nat) (input : GeometricApproximation) : Terminal data center exponent input :=
  ofPower data center exponent input (input.power exponent) (input.power_sample exponent)

/-- Read the supplied power cache without performing another power construction. -/
@[expose] def power (samples : Terminal data center exponent input) : GeometricApproximation := samples.1.val

/-- Read the same retained affine output. -/
@[expose] def geometric (samples : Terminal data center exponent input) : GeometricApproximation := samples.2.down.val

/-- Read the original coherent name of the retained terminal output. -/
@[expose] def value (samples : Terminal data center exponent input) : CoherentNamed :=
  CoherentNamed.ofApproximation samples.geometric.toApproximation

/-- The supplied-power constructor retains its complete original power cache. -/
theorem ofPower_power (data : Roots.Linear.RootData polynomial) (center : Gaussian.Basic.Canonical)
    (exponent : Nat) (input power : GeometricApproximation)
    (powerLaw : ∀ stage, power.sample stage = input.sample stage ^ exponent) :
    (ofPower data center exponent input power powerLaw).power = power := rfl

/-- Every retained power reading uses the original parameter and exponent. -/
theorem power_sample (samples : Terminal data center exponent input) (stage : Nat) :
    samples.power.sample stage = input.sample stage ^ exponent := samples.1.property stage

/-- The affine output cache has its original defining equality. -/
theorem geometric_eq (samples : Terminal data center exponent input) :
    samples.geometric = (GeometricApproximation.exact center).add
      (samples.power.mul (GeometricApproximation.exact data.leading⁻¹)) := samples.2.down.property

/-- Each affine output reading uses the same supplied power reading. -/
theorem geometric_sample (samples : Terminal data center exponent input) (stage : Nat) :
    samples.geometric.sample stage = data.inverseAt center (samples.power.sample stage) :=
  affine_sample center data.leading⁻¹ samples.power samples.geometric samples.geometric_eq stage

/-- The original polynomial of the retained affine output agrees with the supplied power program.

The source center is an exact root of the original linear polynomial.
Its affine inverse law identifies each geometric polynomial reading with
the same retained power sample, yielding the comparison of their actual names.
-/
def equation (samples : Terminal data center exponent input) (centerRoot : polynomial.eval center = 0) :
    NamedEquivalent (Horner.polynomialEval polynomial samples.value).name
      samples.power.toApproximation.toNamed := by
  refine (Geometric.polynomialEval_equivalent polynomial samples.value samples.geometric
    (NamedEquivalent.refl _)).trans ?_
  apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
  apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
  intro stage
  rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
    Geometric.polynomialEval_sample, samples.geometric_sample]
  exact data.eval_inverseAt center centerRoot (samples.power.sample stage)

/-- The retained power agrees with the actual named power of the original parameter. -/
def power_equivalent (samples : Terminal data center exponent input) :
    NamedEquivalent samples.power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation input.toApproximation) exponent).name :=
  input.power_equivalent_namedPower_of_samples exponent samples.power samples.power_sample

/-- Retain the unrestricted affine x channel and the same original parameter y channel. -/
@[expose] def image (samples : Terminal data center exponent input) : CoherentNamed × CoherentNamed :=
  (samples.value, CoherentNamed.ofApproximation input.toApproximation)

/-- Both original image programs satisfy the same polynomial power equation. -/
def image_equation (samples : Terminal data center exponent input) (centerRoot : polynomial.eval center = 0) :
    NamedEquivalent (Name.Coherent.Power.namedPower samples.image.2 exponent).name
      (Horner.polynomialEval polynomial samples.image.1).name :=
  samples.power_equivalent.symm.trans (samples.equation centerRoot).symm

/-- Any supplied original geometric solution of the same linear equation agrees with the retained affine inverse.

The comparison retains the supplied name and its actual geometric samples.
The stateful Horner comparison and the original affine arithmetic bridges
compose through the same saved power; no quotient readings are equated.
-/
def equivalent_of_equation (samples : Terminal data center exponent input)
    (centerRoot : polynomial.eval center = 0) (otherName : CoherentNamed) (other : GeometricApproximation)
    (readback : NamedEquivalent otherName.name other.toApproximation.toNamed)
    (equation : NamedEquivalent (Horner.polynomialEval polynomial otherName).name
      samples.power.toApproximation.toNamed) :
    NamedEquivalent samples.value.name otherName.name := by
  let evaluated := Geometric.polynomialEval polynomial other
  have original : NamedEquivalent evaluated.toApproximation.toNamed samples.power.toApproximation.toNamed :=
    (Geometric.polynomialEval_equivalent polynomial otherName other readback).symm.trans equation
  have arithmetic := Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
    (CoherentNamed.Coherence.exact center) (CoherentNamed.Coherence.exact center)
    (CoherentNamed.mul (CoherentNamed.ofApproximation samples.power.toApproximation)
      (CoherentNamed.Coherence.exact data.leading⁻¹))
    (CoherentNamed.mul (CoherentNamed.ofApproximation evaluated.toApproximation)
      (CoherentNamed.Coherence.exact data.leading⁻¹)) (NamedEquivalent.refl _)
    (Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      (CoherentNamed.ofApproximation samples.power.toApproximation)
      (CoherentNamed.ofApproximation evaluated.toApproximation)
      (CoherentNamed.Coherence.exact data.leading⁻¹) (CoherentNamed.Coherence.exact data.leading⁻¹)
      original.symm (NamedEquivalent.refl _))
  have recovered : ∀ stage, other.sample stage = center + evaluated.sample stage * data.leading⁻¹ := by
    intro stage
    exact (data.inverseAt_eval center centerRoot (other.sample stage)).symm.trans
      (congrArg (data.inverseAt center) (Geometric.polynomialEval_sample polynomial other stage)).symm
  exact (affine_named center data.leading⁻¹ samples.power samples.geometric samples.geometric_sample).symm.trans
    (arithmetic.trans ((affine_named center data.leading⁻¹ evaluated other recovered).trans readback.symm))

/-- Operationally equivalent inputs compare both channels of two retained affine terminals.

Each terminal supplies its original power and affine-output caches. The
input comparison is used once by the original named-power congruence and
is retained as the y-channel comparison; the original affine arithmetic
compares the x outputs with independent request and observation clocks.
-/
def equivalent_of_inputs (firstInput secondInput : GeometricApproximation)
    (first : Terminal data center exponent firstInput) (second : Terminal data center exponent secondInput)
    (equivalent : Equivalent firstInput.toApproximation secondInput.toApproximation) :
    NamedEquivalent first.image.1.name second.image.1.name ×
      NamedEquivalent first.image.2.name second.image.2.name := by
  let inputComparison := Sequence.Name.Equivalence.approximationEquivalent_toNamed equivalent
  have powerComparison := first.power_equivalent.trans
    ((Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation firstInput.toApproximation)
      (CoherentNamed.ofApproximation secondInput.toApproximation)
      inputComparison exponent).trans
        second.power_equivalent.symm)
  refine ⟨?_, inputComparison⟩
  exact (affine_named center data.leading⁻¹ first.power first.2.down.val
    (affine_sample center data.leading⁻¹ first.power first.2.down.val
      first.2.down.property)).symm.trans
    ((Coherent.Arithmetic.Sum.Congruence.coherentAdd_respects
      (CoherentNamed.Coherence.exact center) (CoherentNamed.Coherence.exact center)
      (CoherentNamed.mul (CoherentNamed.ofApproximation first.power.toApproximation)
        (CoherentNamed.Coherence.exact data.leading⁻¹))
      (CoherentNamed.mul (CoherentNamed.ofApproximation second.power.toApproximation)
        (CoherentNamed.Coherence.exact data.leading⁻¹)) (NamedEquivalent.refl _)
      (Coherent.Arithmetic.Product.Congruence.coherentMul_respects
        (CoherentNamed.ofApproximation first.power.toApproximation)
        (CoherentNamed.ofApproximation second.power.toApproximation)
        (CoherentNamed.Coherence.exact data.leading⁻¹)
        (CoherentNamed.Coherence.exact data.leading⁻¹) powerComparison
        (NamedEquivalent.refl _))).trans
          (affine_named center data.leading⁻¹ second.power second.2.down.val
            (affine_sample center data.leading⁻¹ second.power second.2.down.val
              second.2.down.property)))

end Terminal

variable {neighborhoods : Neighborhoods curve} {index : Fin curve.polynomial.natDegree}

section Streams

variable {input : GeometricApproximation}
  {inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage)}

/-- Construct original inverse samples using the supplied retained power stream and its exact scalar sample law.

The power is consumed as executable data. Its displayed law transports
parameter containment to the original inverse targets without rebuilding
the power or selecting another branch occurrence.
-/
@[expose] def ofPower (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (input : GeometricApproximation) (inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage))
    (power : GeometricApproximation) (powerLaw : ∀ stage, power.sample stage = input.sample stage ^ sheets) :
    Progressive neighborhoods index input inside := by
  let inverseData {ambient : Geometry.Rational.Box}
      {track : Track.Basic.WindingOneTrack curve.polynomial ambient}
      {separation : Dense.Gaussian.Derivative.Separation.Basic.Certificate curve.polynomial ambient}
      (neighborhood : Inverse.Neighborhood track separation) (power : GeometricApproximation)
      (contained : ∀ stage, neighborhood.fibre.box.Contains (power.sample stage)) :
      (original : Inverse.Neighborhood.CoordinateSamples neighborhood power contained) ×
        {output : GeometricApproximation // output = original.geometric} :=
    let original := Inverse.Neighborhood.CoordinateSamples.ofInput neighborhood power contained
    ⟨original, original.geometric, rfl⟩
  refine ⟨⟨power, powerLaw⟩, ?_⟩
  cases neighborhoods with
  | mk positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          exact ⟨terminalOutput realization.down terminal.point power⟩
      | higher _ _ =>
          let separation := preparation.2.val
          let prepare := preparation.1.property ▸
            (@inverseData preparation.1.val)
          have powerInside : ∀ stage, (realization.get index).fibre.box.Contains (power.sample stage) := by
            intro stage
            rw [powerLaw stage]
            exact (realization.get index).fibre.power_inside ⟨sheets, positive⟩ _ (inside stage)
          exact prepare (separation := separation) (realization.get index) power powerInside

/-- Construct branch inverse samples from one computed finite sheet power of the original input stream. -/
@[expose] def ofInput (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (input : GeometricApproximation) (inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage)) :
    Progressive neighborhoods index input inside :=
  ofPower neighborhoods index input inside (input.power sheets) (input.power_sample sheets)

/-- Read the stored sheet-power stream without rebuilding its arithmetic data. -/
@[expose] def power (samples : Progressive neighborhoods index input inside) : GeometricApproximation := samples.1.val

/-- The retained-power constructor preserves the supplied complete geometric power cache. -/
theorem ofPower_power (neighborhoods : Neighborhoods curve) (index : Fin curve.polynomial.natDegree)
    (input : GeometricApproximation) (inside : ∀ stage, (neighborhoods.box index).Contains (input.sample stage))
    (power : GeometricApproximation) (powerLaw : ∀ stage, power.sample stage = input.sample stage ^ sheets) :
    (ofPower neighborhoods index input inside power powerLaw).power = power := rfl

/-- Every stored power sample is the same original parameter sample raised to the original sheet count. -/
theorem power_sample (samples : Progressive neighborhoods index input inside) (stage : Nat) :
    samples.power.sample stage = input.sample stage ^ sheets := samples.1.property stage

/-- Read the stored original inverse output without rebuilding its derivative or geometric bounds. -/
@[expose] def geometric (samples : Progressive neighborhoods index input inside) : GeometricApproximation := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal _ _ => exact samples.2.down.val
      | higher _ _ => exact samples.2.2.val

/-- Read the original branch inverse output over its retained coherent parameter stream. -/
@[expose] def value (samples : Progressive neighborhoods index input inside) : CoherentNamed :=
  CoherentNamed.ofApproximation samples.geometric.toApproximation

/-- The retained branch inverse solves the original polynomial at its stored sheet-power stream. -/
@[expose] def equation (samples : Progressive neighborhoods index input inside) :
    NamedEquivalent (Horner.polynomialEval curve.polynomial samples.value).name
      samples.power.toApproximation.toNamed := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          refine (Geometric.polynomialEval_equivalent curve.polynomial samples.value samples.geometric
            (NamedEquivalent.refl _)).trans ?_
          apply Sequence.Name.Equivalence.approximationEquivalent_toNamed
          apply Sequence.Equivalence.approximationEquivalentOfSamplesEq
          intro stage
          rw [GeometricApproximation.toApproximation_sample, GeometricApproximation.toApproximation_sample,
            Geometric.polynomialEval_sample]
          change curve.polynomial.eval (samples.2.down.val.sample stage) = _
          rw [samples.2.down.property]
          exact realization.down.eval_inverseAt terminal.point terminal.eval_point (samples.power.sample stage)
      | higher _ _ =>
          change NamedEquivalent (Horner.polynomialEval curve.polynomial
            (CoherentNamed.ofApproximation samples.2.2.val.toApproximation)).name _
          rw [samples.2.2.property]
          exact Inverse.Neighborhood.CoordinateSamples.equation samples.2.1

/-- The stored power agrees operationally with the named power of the original parameter stream. -/
@[expose] def power_equivalent (samples : Progressive neighborhoods index input inside) :
    NamedEquivalent samples.power.toApproximation.toNamed
      (Name.Coherent.Power.namedPower (CoherentNamed.ofApproximation input.toApproximation) sheets).name :=
  input.power_equivalent_namedPower_of_samples sheets samples.power samples.power_sample

/-- Map a coherent branch parameter to the original inverse x program and that same original y program. -/
@[expose] def image (samples : Progressive neighborhoods index input inside) : CoherentNamed × CoherentNamed :=
  (samples.value, CoherentNamed.ofApproximation input.toApproximation)

/-- The coherent y channel is the original retained parameter program. -/
theorem image_second (samples : Progressive neighborhoods index input inside) :
    samples.image.2 = CoherentNamed.ofApproximation input.toApproximation := rfl

/-- Both actual coherent branch-image channels satisfy the original superelliptic curve equation. -/
@[expose] def image_equation (samples : Progressive neighborhoods index input inside) :
    NamedEquivalent (Name.Coherent.Power.positivePower samples.image.2 (sheets - 1)).name
      (Horner.polynomialEval curve.polynomial samples.image.1).name := by
  have positive := Name.Coherent.Power.positivePower_equivalent_namedPower samples.image.2 (sheets - 1)
  rw [Nat.sub_add_cancel (Nat.succ_le_of_lt neighborhoods.sheetsPositive)] at positive
  exact positive.trans (samples.power_equivalent.symm.trans samples.equation.symm)

/-- Transport the same complete inverse caches to an equal original neighborhood family.

The original input stream and branch index stay fixed. Equality changes
only the family view and containment proofs; every retained power sample,
inverse coordinate and geometric output comes from the supplied cache.
-/
@[expose] def castNeighborhoods (samples : Progressive neighborhoods index input inside)
    {other : Neighborhoods curve} (same : neighborhoods = other)
    (otherInside : ∀ stage, (other.box index).Contains (input.sample stage)) :
    Progressive other index input otherInside := by
  cases same
  exact samples

/-- Equal-family transport preserves both complete original coherent image programs. -/
theorem castNeighborhoods_image (samples : Progressive neighborhoods index input inside)
    {other : Neighborhoods curve} (same : neighborhoods = other)
    (otherInside : ∀ stage, (other.box index).Contains (input.sample stage)) :
    (samples.castNeighborhoods same otherInside).image = samples.image := by
  cases same
  rfl

/-- Equivalent parameter streams give equivalent original inverse readings in the same branch occurrence.

Both retained power streams are compared through their exact sample laws.
Higher degrees use the original inverse comparison and derivative margin;
the affine terminal transports the same comparison through its original
center and retained leading coefficient. Both branches consume their saved
geometric outputs; scalar cache laws preserve the original comparison
budgets and independent sampling stages.
-/
def equivalent_of_inputs {otherInput : GeometricApproximation}
    {otherInside : ∀ stage, (neighborhoods.box index).Contains (otherInput.sample stage)}
    (first : Progressive neighborhoods index input inside)
    (second : Progressive neighborhoods index otherInput otherInside)
    (equivalent : Equivalent input.toApproximation otherInput.toApproximation) :
    NamedEquivalent first.value.name second.value.name := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          change NamedEquivalent (CoherentNamed.ofApproximation first.2.down.val.toApproximation).name
            (CoherentNamed.ofApproximation second.2.down.val.toApproximation).name
          exact (Terminal.equivalent_of_inputs
            (data := realization.down) (center := terminal.point) (exponent := sheets)
            input otherInput first second equivalent).1
      | higher _ _ =>
          have powerComparison := first.power_equivalent.trans
            ((Name.Coherent.Power.namedPower_respects (CoherentNamed.ofApproximation input.toApproximation)
              (CoherentNamed.ofApproximation otherInput.toApproximation)
              (Sequence.Name.Equivalence.approximationEquivalent_toNamed equivalent) sheets).trans
                second.power_equivalent.symm)
          change NamedEquivalent (CoherentNamed.ofApproximation first.2.2.val.toApproximation).name
            (CoherentNamed.ofApproximation second.2.2.val.toApproximation).name
          exact Inverse.Neighborhood.CoordinateSamples.equivalent_of_inputs first.2.1 second.2.1
            (GeometricApproximation.equivalent_of_named first.power second.power powerComparison)
            (outputs := ⟨first.2.2, second.2.2⟩)

end Streams

/-- Embed an original exact-point coordinate while retaining its complete original inverse cache. -/
@[expose] def ofCoordinate {point : Gaussian.Basic.Canonical}
    {pointInside : (neighborhoods.box index).Contains point}
    (coordinate : Coordinate neighborhoods index point pointInside) :
    Progressive neighborhoods index (GeometricApproximation.exact point) (fun _ => pointInside) := by
  refine ⟨⟨GeometricApproximation.exact (point ^ sheets), fun _ => rfl⟩, ?_⟩
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          exact ⟨terminalOutput realization.down terminal.point (GeometricApproximation.exact (point ^ sheets))⟩
      | higher _ _ =>
          let original := Inverse.Neighborhood.CoordinateSamples.ofCoordinate
            (targetInside := (realization.get index).fibre.power_inside ⟨sheets, _positive⟩ point pointInside)
            coordinate.original
          exact ⟨original, ⟨original.geometric, rfl⟩⟩

/-- The stream embedding reads the same original exact-point inverse coordinate. -/
@[expose] def ofCoordinate_equivalent {point : Gaussian.Basic.Canonical}
    {pointInside : (neighborhoods.box index).Contains point}
    (coordinate : Coordinate neighborhoods index point pointInside) :
    NamedEquivalent (ofCoordinate coordinate).value.name coordinate.value.name := by
  cases neighborhoods with
  | mk _positive roots preparation realization =>
      cases roots with
      | terminal terminal _ =>
          exact (Sequence.Name.Equivalence.approximationEquivalent_toNamed
            (Sequence.Equivalence.approximationEquivalentOfSamplesEq (ofCoordinate coordinate).geometric.toApproximation
              (Sequence.Constant.constantApproximation (realization.down.inverseAt terminal.point (point ^ sheets)))
              (by
                intro stage
                exact (GeometricApproximation.toApproximation_sample (ofCoordinate coordinate).geometric stage).trans
                  (affine_sample terminal.point realization.down.leading⁻¹
                    (GeometricApproximation.exact (point ^ sheets)) (ofCoordinate coordinate).geometric
                    (ofCoordinate coordinate).2.down.property stage)))).trans
                (Sequence.Name.Exact.exact_toConstantNamed
                  (realization.down.inverseAt terminal.point (point ^ sheets))).symm
      | higher _ _ =>
          exact Inverse.Neighborhood.CoordinateSamples.ofCoordinate_equivalent
            (targetInside := (realization.get index).fibre.power_inside ⟨sheets, _positive⟩ point pointInside)
            coordinate.original

end Progressive

end Purelib.Curves.Superelliptic.Branches.Neighborhoods
