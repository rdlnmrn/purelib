module

meta import Purelib.Elab.ConstructiveInjectivity
public import Purelib.Curves.Superelliptic.Infinity.Coordinates.Powers
public import Purelib.Curves.Superelliptic.Infinity.Reciprocal
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Products
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.Curves.Superelliptic.Basic
import Purelib.RootIsolation.Power.Isolation
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.Approximation.Gaussian.Geometric.Apart
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction.Order.Basic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.RootIsolation.Exact.Basic
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Curves.Superelliptic.Charts.Infinity.Map
import Purelib.Approximation.Gaussian.Name.Coherent.Power
import Purelib.Approximation.Gaussian.Name.Coherent.Exact.Arithmetic
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Division.Cancellation
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Domain
import Purelib.Curves.Superelliptic.Infinity.Reciprocal.OuterRadius.Parameters

/-!
# Retained parameter-root banks

The original paid entries, flat complete bank, preparation and operational
comparisons retain their exact parents, caches and bounded indices.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Fraction.Order
open Purelib.Data.Vector (DependentVector)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Polynomial
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Track.Neighborhood (Coordinates)
open Purelib.RootIsolation.Progressive.Power.Frame
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {charts : ComponentCoordinates prepared} {coefficients : GaussianVector curve.differentialDimension}
  {rows : curve.RowPolynomials coefficients} {start : Nat}
  {retained : ReciprocalPreparation charts rows start}
  {extra : Option (List Fraction.Rational)}

namespace OuterRadius

/-- The common root-tail request pays both the saved domain and the original radicand apartness floor. -/
@[expose] def parameterTarget (payment : OuterRadius retained extra) (point : Canonical) : Fraction.Rational :=
  min payment.target.val (normSq point⁻¹ / 4)

/-- The same paid outer point makes the common parameter-root request strictly positive. -/
theorem parameterTarget_positive (payment : OuterRadius retained extra) {point : Canonical}
    (outside : payment.radius.val ^ 2 ≤ normSq point) : 0 < payment.parameterTarget point :=
  Basic.lt_min payment.target.property.2 (Field.div_pos_direct
    (Gaussian.Norm.Basic.normSq_pos (Gaussian.Field.inv_ne_zero_direct
      (payment.reciprocal_bound outside).1)) (by decide))

/-- One actual saved root-output tail, apartness and power equation at its original degree index. -/
abbrev ParameterEntry (payment : OuterRadius retained extra) (point : Canonical)
    (degree : RootDegree) (nonzero : point⁻¹ ≠ 0) (degreeTwo : 2 ≤ degree.value)
    (frame : Preparation.Prepared nonzero degree degreeTwo)
    (roots : CoherentRoot.Family frame.isolation.tracks) (outputs : frame.Outputs roots)
    (requested : Nat) (index : Fin degree.value) :=
  (tail : (frame.root roots index).Resampling (outputs.get index) (payment.parameterTarget point) requested) ×
    (_apart : Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation tail.samples.val.toApproximation).name.process) ×
      Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation tail.samples.val.toApproximation)
        degree.value point⁻¹

namespace ParameterEntry

variable {payment : OuterRadius retained extra} {point : Canonical}
  {degree : RootDegree} {nonzero : point⁻¹ ≠ 0} {degreeTwo : 2 ≤ degree.value}
  {frame : Preparation.Prepared nonzero degree degreeTwo}
  {roots : CoherentRoot.Family frame.isolation.tracks} {outputs : frame.Outputs roots}
  {requested : Nat} {index : Fin degree.value}

/-- Read the geometric stream stored in one original paid root entry. -/
@[expose] def parameter
    (entry : ParameterEntry payment point degree nonzero degreeTwo frame roots outputs requested index) :
    GeometricApproximation := entry.1.samples.val

/-- Read the stored apartness of the same entry's geometric stream. -/
@[expose] def apart
    (entry : ParameterEntry payment point degree nonzero degreeTwo frame roots outputs requested index) :
    Process.Apart.Possible.PossibleApart
      (CoherentNamed.ofApproximation entry.parameter.toApproximation).name.process := entry.2.1

/-- Read the stored power equation of the same entry's geometric stream. -/
@[expose] def equation
    (entry : ParameterEntry payment point degree nonzero degreeTwo frame roots outputs requested index) :
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation entry.parameter.toApproximation)
      degree.value point⁻¹ := entry.2.2

end ParameterEntry

namespace ParameterRoots

/-- The original positive divided-power degree and its defining equation. -/
@[expose] def Degree (curve : Curve sheets) : Type :=
  {value : RootDegree // value.value = curve.infinityBasePower}

/-- The original higher-power proof at the retained divided-power degree. -/
@[expose] def DegreeTwo {curve : Curve sheets} (degree : Degree curve) : Prop :=
  2 ≤ degree.val.value

/-- The same complete root preparation at the paid reciprocal radicand. -/
@[expose] def Frame (payment : OuterRadius retained extra) (point : Canonical)
    (outside : Outside payment point) (degree : Degree curve)
    (degreeTwo : DegreeTwo degree) : Type _ :=
  Preparation.Prepared (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
    degree.val degreeTwo

/-- The original root-certificate family over the supplied preparation's stored tracks. -/
@[expose] def Family {payment : OuterRadius retained extra} {point : Canonical}
    {outside : Outside payment point} {degree : Degree curve}
    {degreeTwo : DegreeTwo degree} (frame : Frame payment point outside degree degreeTwo) : Type _ :=
  CoherentRoot.Family frame.isolation.tracks

/-- The same complete geometric-output vector of the supplied original family. -/
@[expose] def Outputs {payment : OuterRadius retained extra} {point : Canonical}
    {outside : Outside payment point} {degree : Degree curve}
    {degreeTwo : DegreeTwo degree} (frame : Frame payment point outside degree degreeTwo)
    (family : Family frame) : Type _ :=
  Preparation.Prepared.Outputs frame family

/-- The original paid entry vector at every bounded index of the same root preparation. -/
@[expose] def Entries {payment : OuterRadius retained extra} {point : Canonical}
    {outside : Outside payment point} {degree : Degree curve}
    {degreeTwo : DegreeTwo degree} (frame : Frame payment point outside degree degreeTwo)
    (family : Family frame) (outputs : Outputs frame family) (requested : Nat) : Type _ :=
  DependentVector (ParameterEntry payment point degree.val
    (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
    degreeTwo frame family outputs requested)

end ParameterRoots

section ParameterMetadata

attribute [local irreducible] OuterRadius ParameterRoots.Degree ParameterRoots.DegreeTwo
  Outside ParameterRoots.Frame ParameterRoots.Family ParameterRoots.Outputs ParameterRoots.Entries

set_option genInjectivity false in
/-- The original complete divided-power root preparation and its actual retained paid outputs.

The original degree, input, elimination, isolation, Family and unresampled
outputs remain stored parents. Every new entry retains the actual tail,
apartness and power comparison computed at that same original root index.
-/
structure ParameterRoots (payment : OuterRadius retained extra) (point : Canonical)
    (outside : Outside payment point) (requested : Nat) : Type _ where
  /-- Read the same positive divided-power degree retained before root callbacks. -/
  degree : ParameterRoots.Degree curve
  /-- Read the actual higher-power proof selected by this branch. -/
  degreeTwo : ParameterRoots.DegreeTwo degree
  /-- Read the same original complete preparation with its input, elimination and isolation caches. -/
  frame : ParameterRoots.Frame payment point outside degree degreeTwo
  /-- Read the same original root Family over the preparation's actual stored tracks. -/
  family : ParameterRoots.Family frame
  /-- Read the actual original unresampled geometric output vector. -/
  outputs : ParameterRoots.Outputs frame family
  /-- The same materialized paid entries at the original bounded degree indices. -/
  entries : ParameterRoots.Entries frame family outputs requested

constructive_injectivity ParameterRoots

end ParameterMetadata

/-- Prepare one original complete parameter-root bank and pay each actual retained output once.

The radicand, degree, power polynomial and ambient are bound before the
original isolation and Family. All geometric views and paid tails are
materialized before component callbacks. No degree-two assertion is made
in the separate genuine reciprocal branch.
-/
def prepareParameterRoots (curve : Curve sheets) (prepared : RootProducts curve)
    (charts : ComponentCoordinates prepared) {coefficients : GaussianVector curve.differentialDimension}
    (rows : curve.RowPolynomials coefficients)
    (retained : ReciprocalPreparation charts rows start) (payment : OuterRadius retained extra)
    (point : Canonical) (outside : payment.radius.val ^ 2 ≤ normSq point)
    (degreeTwo : 2 ≤ payment.power.val) (requested : Nat) :
    payment.ParameterRoots point outside requested := by
  let parameter := point⁻¹
  have nonzero : parameter ≠ 0 := Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1
  let degree : RootDegree := ⟨payment.power.val, payment.power.property.2⟩
  let polynomial := Power.Gaussian.rootPolynomial parameter degree
  let ambient := Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox polynomial
  let input := Power.Isolation.isolationInput nonzero degree degreeTwo
  let localized := Residual.Global.Assignment.Preparation.ofInput input
  let frame := Preparation.fromCachedIsolation nonzero degree degreeTwo input rfl
    localized.elimination localized.elimination_eq localized.output localized.output_eq
  let roots : CoherentRoot.Family (polynomial := polynomial) (ambient := ambient) frame.isolation.tracks :=
    CoherentRoot.Family.ofTracks (polynomial := polynomial) (ambient := ambient)
      input.degreePositive frame.isolation.tracks
  let outputs := frame.prepareOutputs roots
  let target := payment.parameterTarget point
  have targetPositive : 0 < target := payment.parameterTarget_positive outside
  let entries := DependentVector.ofFn (fun index : Fin degree.value =>
    let certificate := frame.root roots index
    let output := outputs.get index
    let tail := CoherentRoot.CertifiedName.prepareResampling polynomial ambient (frame.track index).val
      certificate output target targetPositive requested
    let apart := tail.powerApart nonzero (Basic.min_le_right _ _)
    let equation := tail.power_equation
    (⟨tail, apart, equation⟩ :
      ParameterEntry payment point degree nonzero degreeTwo frame roots outputs requested index))
  exact ⟨⟨degree, payment.power.property.1⟩, degreeTwo, frame, roots, outputs, entries⟩

namespace ParameterRoots

variable {payment : OuterRadius retained extra} {point : Canonical}
  {outside : payment.radius.val ^ 2 ≤ normSq point} {requested : Nat}

/-- Read one same paid root entry without preparing its output, comparison or apartness again. -/
@[expose] def get (roots : payment.ParameterRoots point outside requested) (index : Fin roots.degree.val.value) :
    ParameterEntry payment point roots.degree.val
      (Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
      roots.degreeTwo roots.frame roots.family roots.outputs requested index :=
  roots.entries.get index

/-- Read the same actual paid parameter stream at its original root degree index. -/
@[expose] def parameter (roots : payment.ParameterRoots point outside requested)
    (index : Fin roots.degree.val.value) : GeometricApproximation :=
  ParameterEntry.parameter
    (payment := payment) (point := point) (degree := roots.degree.val)
    (nonzero := Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
    (degreeTwo := roots.degreeTwo) (frame := roots.frame) (roots := roots.family)
    (outputs := roots.outputs) (requested := requested) (index := index) (roots.get index)

/-- Read the saved apartness of the same actual parameter stream. -/
@[expose] def apart (roots : payment.ParameterRoots point outside requested) (index : Fin roots.degree.val.value) :=
  ParameterEntry.apart
    (payment := payment) (point := point) (degree := roots.degree.val)
    (nonzero := Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
    (degreeTwo := roots.degreeTwo) (frame := roots.frame) (roots := roots.family)
    (outputs := roots.outputs) (requested := requested) (index := index) (roots.get index)

/-- Read the saved actual parameter's complete original power comparison. -/
@[expose] def equation (roots : payment.ParameterRoots point outside requested) (index : Fin roots.degree.val.value) :
    Provenance.Power.PowerIdentity (CoherentNamed.ofApproximation (roots.parameter index).toApproximation)
      roots.degree.val.value point⁻¹ :=
  ParameterEntry.equation
    (payment := payment) (point := point) (degree := roots.degree.val)
    (nonzero := Gaussian.Field.inv_ne_zero_direct (payment.reciprocal_bound outside).1)
    (degreeTwo := roots.degreeTwo) (frame := roots.frame) (roots := roots.family)
    (outputs := roots.outputs) (requested := requested) (index := index) (roots.get index)

/-- The actual paid parameter power recovers the supplied outer affine base point.

The same saved power equation, division preparation and root apartness
clear the actual repeated quotient. Exact multiplication by the supplied
point's reciprocal supplies the other cancellation, with no replacement
root, inverse-coordinate bank or geometric parameter program.
-/
def base_equivalent (payment : OuterRadius retained extra) (point : Canonical)
    (outside : payment.radius.val ^ 2 ≤ normSq point) (requested : Nat)
    (roots : payment.ParameterRoots point outside requested) (index : Fin roots.degree.val.value) :
    NamedEquivalent
      (baseOfParameter curve ((roots.parameter index).prepared (roots.apart index))
        ((roots.parameter index).preparedApart (roots.apart index))).name
      (CoherentNamed.Coherence.exact point).name := by
  let source := roots.parameter index
  let raw := CoherentNamed.ofApproximation source.toApproximation
  let denominator := source.prepared (roots.apart index)
  let denominatorApart := source.preparedApart (roots.apart index)
  let quotient := baseOfParameter curve denominator denominatorApart
  let target := CoherentNamed.Coherence.exact point
  let inverse := CoherentNamed.Coherence.exact point⁻¹
  have equation : NamedEquivalent (Name.Coherent.Power.namedPower raw curve.infinityBasePower).name inverse.name :=
    Eq.mp (congrArg (fun exponent : Nat =>
      NamedEquivalent (Name.Coherent.Power.namedPower raw exponent).name inverse.name)
        roots.degree.property) (roots.equation index)
  have powered : NamedEquivalent
      (Name.Coherent.Power.namedPower denominator curve.infinityBasePower).name inverse.name :=
    (Name.Coherent.Power.namedPower_respects denominator raw
      (source.preparedEquivalent (roots.apart index)).symm curve.infinityBasePower).trans equation
  have exactProduct : NamedEquivalent (CoherentNamed.mul target inverse).name
      (CoherentNamed.Coherence.exact 1).name :=
    (Name.Coherent.Exact.Arithmetic.exact_mul point point⁻¹).transport rfl
      (congrArg (fun value : Canonical => (CoherentNamed.Coherence.exact value).name)
        (Gaussian.Basic.Canonical.mul_inv_cancel point (payment.reciprocal_bound outside).1))
  have cleared : NamedEquivalent
      (CoherentNamed.mul target (Name.Coherent.Power.namedPower denominator curve.infinityBasePower)).name
      (CoherentNamed.Coherence.exact 1).name :=
    (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects target target
      (Name.Coherent.Power.namedPower denominator curve.infinityBasePower) inverse
      (NamedEquivalent.refl target.name) powered).trans exactProduct
  have actual := CoherentNamed.divPower.mul_cancel (CoherentNamed.Coherence.exact 1)
    denominator denominatorApart curve.infinityBasePower
  exact Division.Cancellation.coherentMul_cancel_namedPower_right denominator quotient target denominatorApart
    curve.infinityBasePower (actual.trans cleared.symm)

/-- Equivalent retained parameter programs identify their original complete root-family indices. -/
theorem index_eq_of_equivalent (roots : payment.ParameterRoots point outside requested)
    (first last : Fin roots.degree.val.value)
    (same : NamedEquivalent (CoherentNamed.ofApproximation (roots.parameter first).toApproximation).name
      (CoherentNamed.ofApproximation (roots.parameter last).toApproximation).name) : first = last := by
  if equal : first = last then exact equal else
    exact (roots.frame.outputs_distinct roots.family first last equal
      (roots.outputs.get first) (roots.outputs.get last)
      ((roots.get first).1.equivalent.trans (same.trans (roots.get last).1.equivalent.symm))).elim

end ParameterRoots

end OuterRadius

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

end
