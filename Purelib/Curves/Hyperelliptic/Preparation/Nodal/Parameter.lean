module

public import Purelib.Approximation.Gaussian.Provenance.Algebraic.Polynomial
public import Purelib.Polynomial.Dense.Bivariate.Derivative
import Purelib.Polynomial.Dense.Gaussian.GCD
meta import Purelib.Elab.ConstructiveInjectivity

/-! # Local node conditions at an original named parameter and exact spatial point

Specializing the original spatial coordinate gives four finite parameter
polynomials. All exact values and zero decisions use one original named
parameter and its retained algebraic owner.
-/

public section

namespace Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter

open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Provenance
open Algebraic (Sidecar)
open Algebraic.Sidecar (PolynomialReading PolynomialTest)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Dense.Gaussian
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Bivariate
open Purelib.Polynomial.Dense.Bivariate.Basic (GaussianBivariate)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.FTA.Positive.Input (PositiveInput)

set_option genInjectivity false in
/-- Actual coefficient sections through one original exact spatial point.

The first two spatial derivatives specialize their original outer
derivative tables. The parameter derivative uses the same retained value
section and keeps its original parameter coefficients.
-/
structure Sections (family : GaussianBivariate) (point : Canonical) where
  /-- The exact value polynomial in the parameter. -/
  value : {polynomial : CoefficientPolynomial // polynomial = Specialization.atOuter point family}
  /-- The exact first spatial derivative polynomial in the parameter. -/
  first : {polynomial : CoefficientPolynomial //
    polynomial = Specialization.atOuter point (Derivative.outer family)}
  /-- The exact second spatial derivative polynomial in the parameter. -/
  second : {polynomial : CoefficientPolynomial //
    polynomial = Specialization.atOuter point (Derivative.outer (Derivative.outer family))}
  /-- The derivative of the same retained value polynomial. -/
  smoothing : {polynomial : CoefficientPolynomial // polynomial = GCD.derivative value.val}

constructive_injectivity Sections

namespace Sections

/-- Compute the point sections from the same coefficient family and spatial point. -/
def build (family : GaussianBivariate) (point : Canonical) : Sections family point :=
  let value := Specialization.atOuter point family
  let firstFamily := Derivative.outer family
  ⟨⟨value, rfl⟩, ⟨Specialization.atOuter point firstFamily, rfl⟩,
    ⟨Specialization.atOuter point (Derivative.outer firstFamily), rfl⟩, ⟨GCD.derivative value, rfl⟩⟩

/-- At an exact sample, the retained value section evaluates to the original bivariate value. -/
theorem value_eval {family : GaussianBivariate} {point : Canonical}
    (sections : Sections family point) (parameter : Canonical) :
    sections.value.val.eval parameter = Basic.eval family point parameter :=
  (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval parameter) sections.value.property).trans
    (Specialization.eval_atOuter family point parameter)

/-- At an exact sample, the retained first section evaluates to the original spatial derivative. -/
theorem first_eval {family : GaussianBivariate} {point : Canonical}
    (sections : Sections family point) (parameter : Canonical) :
    sections.first.val.eval parameter = Basic.eval (Derivative.outer family) point parameter :=
  (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval parameter) sections.first.property).trans
    (Specialization.eval_atOuter (Derivative.outer family) point parameter)

/-- At an exact sample, the retained second section evaluates to the original second spatial derivative. -/
theorem second_eval {family : GaussianBivariate} {point : Canonical}
    (sections : Sections family point) (parameter : Canonical) :
    sections.second.val.eval parameter = Basic.eval (Derivative.outer (Derivative.outer family)) point parameter :=
  (congrArg (fun polynomial : CoefficientPolynomial => polynomial.eval parameter) sections.second.property).trans
    (Specialization.eval_atOuter (Derivative.outer (Derivative.outer family)) point parameter)

/-- At an exact sample, the retained parameter section evaluates to the original parameter derivative. -/
theorem smoothing_eval {family : GaussianBivariate} {point : Canonical}
    (sections : Sections family point) (parameter : Canonical) :
    sections.smoothing.val.eval parameter = Basic.eval (Derivative.inner family) point parameter := by
  rewrite [sections.smoothing.property, sections.value.property]
  exact (Derivative.eval_inner family point parameter).symm

end Sections

set_option genInjectivity false in
/-- Exact local order-two conditions at the original named parameter and exact spatial point.

The first two spatial readings vanish and the second derivative has an
apart denominator. Each reading retains the same original parameter owner
and the matching coefficient section.
-/
structure LocalNode {parameter : CoherentNamed} (source : Sidecar parameter)
    {family : GaussianBivariate} {point : Canonical} (sections : Sections family point) where
  /-- The original family value is exactly zero. -/
  value : PolynomialReading.Zero source sections.value.val
  /-- The first spatial derivative is exactly zero. -/
  first : PolynomialReading.Zero source sections.first.val
  /-- The second spatial derivative is apart from zero. -/
  second : PolynomialReading.Nonzero source sections.second.val

constructive_injectivity LocalNode

set_option genInjectivity false in
/-- Exact local decisions on the retained sections and their one original named parameter. -/
inductive Outcome {parameter : CoherentNamed} (source : Sidecar parameter)
    {family : GaussianBivariate} {point : Canonical} (sections : Sections family point) where
  /-- The exact spatial point is not a root at the named parameter. -/
  | notRoot (value : PolynomialReading.Nonzero source sections.value.val)
  /-- The exact spatial point is a simple root at the named parameter. -/
  | simple (value : PolynomialReading.Zero source sections.value.val)
      (first : PolynomialReading.Nonzero source sections.first.val)
  /-- The value and both spatial derivatives vanish at the named parameter. -/
  | secondZero (value : PolynomialReading.Zero source sections.value.val)
      (first : PolynomialReading.Zero source sections.first.val)
      (second : PolynomialReading.Zero source sections.second.val)
  /-- The local order-two point has zero parameter derivative. -/
  | nontransverse (node : LocalNode source sections)
      (smoothing : PolynomialTest.Zero source sections.smoothing.val)
  /-- The local order-two point has an apart parameter derivative. -/
  | transverse (node : LocalNode source sections)
      (smoothing : PolynomialTest.Nonzero source sections.smoothing.val)

constructive_injectivity Outcome

/-- Resolve the original coefficient sections in derivative order on one admitted parameter. -/
private def inspectSections {parameter : CoherentNamed} (source : Sidecar parameter)
    {family : GaussianBivariate} {point : Canonical} (sections : Sections family point) :
    Outcome source sections :=
  match (source.readPolynomial sections.value.val).classify with
  | .inr value => .notRoot value
  | .inl value =>
    match (source.readPolynomial sections.first.val).classify with
    | .inr first => .simple value first
    | .inl first =>
      match (source.readPolynomial sections.second.val).classify with
      | .inl second => .secondZero value first second
      | .inr second =>
        let node := LocalNode.mk value first second
        match (source.testPolynomial sections.smoothing.val).classify with
        | .inl smoothing => .nontransverse node smoothing
        | .inr smoothing => .transverse node smoothing

/-- Retain the original coefficient sections and the corresponding named-parameter outcome. -/
abbrev Inspection (family : GaussianBivariate) (point : Canonical)
    {parameter : CoherentNamed} (source : Sidecar parameter) :=
  (sections : Sections family point) × Outcome source sections

/-- Inspect an exact spatial point using one retained algebraic parameter. -/
def inspect (family : GaussianBivariate) (point : Canonical)
    {parameter : CoherentNamed} (source : Sidecar parameter) : Inspection family point source :=
  let sections := Sections.build family point
  ⟨sections, inspectSections source sections⟩

/-- Retain the actual isolated parameter sidecar and the original point's local inspection. -/
abbrev NamedInspection (family : GaussianBivariate) (point : Canonical)
    {annihilator : CoefficientPolynomial} {ambient : CoherentRoot.Box}
    {track : CoherentRoot.WindingOneTrack annihilator ambient}
    (parameter : CoherentRoot.CertifiedName track) (input : PositiveInput annihilator) :=
  (source : {value : Sidecar parameter.value //
    value = Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated parameter input)}) ×
    Inspection family point source.val

/-- Inspect an exact spatial point along the original isolated parameter track.

The supplied track and its exact annihilator remain the source of every
finite decision. Acceptance gives the local derivative criterion and an
apart parameter derivative at that same retained point.
-/
def inspectNamed (family : GaussianBivariate) (point : Canonical)
    {annihilator : CoefficientPolynomial} {ambient : CoherentRoot.Box}
    {track : CoherentRoot.WindingOneTrack annihilator ambient}
    (parameter : CoherentRoot.CertifiedName track) (input : PositiveInput annihilator) :
    NamedInspection family point parameter input :=
  let source := Sidecar.ofRoot (PolynomialRoot.Sidecar.ofIsolated parameter input)
  ⟨⟨source, rfl⟩, inspect family point source⟩

end Purelib.Curves.Hyperelliptic.Preparation.Nodal.Parameter

end
