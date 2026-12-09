module

import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Transition
public import Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood
public import Purelib.RootIsolation.Power.Track.Neighborhood.Exact
public import Purelib.Approximation.Gaussian.Geometric.Reciprocal
public import Purelib.Curves.Superelliptic.Charts.Infinity.Jet
import Purelib.Tactic.QuotientFreeOmega
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge
import Purelib.Approximation.Gaussian.Name.Coherent.Division.Power
import Purelib.Approximation.Gaussian.Sequence.Name.Equivalence
import Purelib.Approximation.Gaussian.Sequence.Equivalence
import Purelib.Polynomial.Approximation.Gaussian.Evaluation.Geometric

open Purelib.RootIsolation.Power

/-!
# Retained inverse programs for ordinary/infinity transitions

The anchor parameter selects the root of its actual primitive power. The
same source occurrence is refined into the positive overlap region before
its radicand coordinates are prepared. Reciprocal ordinary x streams then
continue that original root. The original infinity caches reconstruct both
affine coordinates; forward x agreement and chart injectivity give the two
operational inverse laws on the retained sources.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate

variable {sheets : Nat} {curve : CoprimeCurve sheets} {sheet : Fin sheets}
  {point : Gaussian.Basic.Canonical}
  {pointInside : (curve.toCurve.infinityInverseCoordinates sheet).box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint curve.toCurve sheet point pointInside nonzero}

/-- The inverse root bank through the original anchor, retained inside its same positive overlap region.

For coprime sheet count and degree, the primitive base power is the original
sheet count. The exact anchor chooses one original occurrence of that power
root, whose paid radicand coordinates retain its source and refinement.
-/
@[expose] def Inverse (neighborhood : Neighborhood anchor) : Type :=
  Track.Neighborhood.ExactRoot point nonzero curve.toCurve.rootDegree neighborhood.box

namespace Inverse

variable {neighborhood : Neighborhood anchor}

/-- Compute the retained inverse root bank from the original anchor and positive overlap region. -/
def ofNeighborhood (neighborhood : Neighborhood anchor) : Inverse neighborhood :=
  Track.Neighborhood.ExactRoot.ofPoint point nonzero curve.toCurve.rootDegree curve.sheetsAtLeastTwo
    neighborhood.box neighborhood.center_strict

/-- The same retained root caches and original infinity/ordinary chart caches over an incoming x stream.

The inverse root reads the actual reciprocal x samples. Its source refines
the original overlap region, so the resulting parameter supplies both
original chart families without a new sheet choice or source owner.
-/
@[expose] def Result (inverse : Inverse neighborhood) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, inverse.coordinates.box.Contains ((input.reciprocal apart).sample index)) : Type 1 :=
  (coordinate : inverse.coordinates.Progressive (input.reciprocal apart) inside) ×
    Prepared anchor coordinate.geometric (fun index => neighborhood.refines_source.contains
      (inverse.source_refines.contains (coordinate.sample_inside_original index)))

namespace Result

variable {inverse : Inverse neighborhood} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {inside : ∀ index, inverse.coordinates.box.Contains ((input.reciprocal apart).sample index)}

/-- The original power-root inverse caches continuing the anchor over reciprocal x samples. -/
@[expose] def coordinate (result : Result inverse input apart inside) :
    inverse.coordinates.Progressive (input.reciprocal apart) inside := result.1

/-- The actual parameter sample program emitted by the same retained inverse-root caches. -/
@[expose] def parameter (result : Result inverse input apart inside) : GeometricApproximation :=
  result.coordinate.geometric

/-- Every emitted inverse parameter sample stays in the original positive overlap region. -/
theorem parameter_inside (result : Result inverse input apart inside) (index : Nat) :
    neighborhood.box.Contains (result.parameter.sample index) :=
  inverse.source_refines.contains (result.coordinate.sample_inside_original index)

/-- Both original chart cache families attached to the actual emitted inverse parameter. -/
@[expose] def charts (result : Result inverse input apart inside) :
    Prepared anchor result.parameter
      (fun index => neighborhood.refines_source.contains (result.parameter_inside index)) :=
  result.2

/-- Forward affine x reconstruction of the retained inverse agrees with the original incoming x program.

The actual power equation gives the reciprocal x name. The original
parameter preparation transports that equation, and multiplication
cancels both reciprocal x samples and the retained denominator power.
-/
def base_equivalent (result : Result inverse input apart inside) :
    NamedEquivalent (Infinity.progressiveBase curve.toCurve result.parameter result.charts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name := by
  let parameter := result.parameter
  let prepared := parameter.prepared result.charts.apart
  let original := CoherentNamed.ofApproximation parameter.toApproximation
  let reciprocal := input.reciprocal apart
  let reciprocalName := CoherentNamed.ofApproximation reciprocal.toApproximation
  let inputName := CoherentNamed.ofApproximation input.toApproximation
  have coordinateValues := Geometric.polynomialEval_equivalent
    coordinatePolynomial reciprocalName reciprocal (NamedEquivalent.refl _)
  have identity := Sequence.Name.Equivalence.approximationEquivalent_toNamed
    (Sequence.Equivalence.approximationEquivalentOfSamplesEq
      (Geometric.polynomialEval coordinatePolynomial reciprocal).toApproximation
      reciprocal.toApproximation (by
        intro index
        change (Geometric.polynomialEval coordinatePolynomial reciprocal).sample index = reciprocal.sample index
        rw [Geometric.polynomialEval_sample, coordinatePolynomial_eval]))
  have convention := Name.Coherent.Power.positivePower_equivalent_namedPower original (sheets - 1)
  rw [Nat.sub_add_cancel (Nat.le_trans (show (1 : Nat) ≤ 2 by decide) curve.sheetsAtLeastTwo)] at convention
  have powers : NamedEquivalent (Name.Coherent.Power.namedPower prepared sheets).name reciprocalName.name :=
    (Name.Coherent.Power.namedPower_respects prepared original
      (parameter.preparedEquivalent result.charts.apart).symm sheets).trans
        (convention.symm.trans (result.coordinate.power_equation.trans (coordinateValues.trans identity)))
  have pointwise := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
    input.toApproximation reciprocal.toApproximation (Sequence.Constant.constantApproximation 1) (by
      intro index
      change 1 = input.sample index * reciprocal.sample index
      rw [input.reciprocal_sample_inv apart index]
      exact (Gaussian.Basic.Canonical.mul_inv_cancel _ (input.sample_nonzero apart index)).symm)
  have products := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
    inputName inputName (Name.Coherent.Power.namedPower prepared sheets) reciprocalName
    (NamedEquivalent.refl _) powers).trans
      (pointwise.trans (Sequence.Name.Exact.exact_toConstantNamed 1).symm)
  have cancellation := CoherentNamed.divPower.mul_cancel (CoherentNamed.Coherence.exact 1) prepared
    (parameter.preparedApart result.charts.apart) curve.toCurve.infinityBasePower
  have powerSame := congrArg (fun count =>
    (CoherentNamed.mul inputName (Name.Coherent.Power.namedPower prepared count)).name) curve.infinityBasePower_eq
  have productsAtBase : NamedEquivalent
      (CoherentNamed.mul inputName (Name.Coherent.Power.namedPower prepared curve.toCurve.infinityBasePower)).name
      (CoherentNamed.Coherence.exact 1).name :=
    Eq.mpr (congrArg (fun name => NamedEquivalent name (CoherentNamed.Coherence.exact 1).name) powerSame) products
  have restored := Division.Cancellation.coherentMul_cancel_namedPower_right prepared
    (Infinity.baseOfParameter curve.toCurve prepared (parameter.preparedApart result.charts.apart)) inputName
    (parameter.preparedApart result.charts.apart) curve.toCurve.infinityBasePower
    (cancellation.trans productsAtBase.symm)
  exact (Infinity.preparedBase_equivalent curve.toCurve parameter result.charts.apart).symm.trans restored

/-- The inverse of an original parameter's affine x program recovers that same original coherent parameter.

Both parameter families belong to the same original positive region and
ordinary sheet. Forward agreement supplies equal actual x names; the
original chart injectivity compares their original unit caches internally.
-/
def parameter_equivalent (result : Result inverse input apart inside) (original : GeometricApproximation)
    (originalInside : ∀ index, neighborhood.box.Contains (original.sample index))
    (originalCharts : Prepared anchor original
      (fun index => neighborhood.refines_source.contains (originalInside index)))
    (base : NamedEquivalent (Infinity.progressiveBase curve.toCurve original originalCharts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name) :
    Equivalent original.toApproximation result.parameter.toApproximation :=
  Neighborhood.parameters_equivalent_of_base curve sheet neighborhood original result.parameter
    (firstInside := originalInside) (secondInside := result.parameter_inside)
    originalCharts result.charts (base.trans result.base_equivalent.symm)

end Result

/-- Continue the retained inverse root and construct both original chart caches over an incoming reciprocal x stream. -/
@[expose] def prepare (inverse : Inverse neighborhood) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, inverse.coordinates.box.Contains ((input.reciprocal apart).sample index)) :
    Result inverse input apart inside :=
  let coordinate := Track.Neighborhood.Coordinates.Progressive.ofInput inverse.coordinates
    (input.reciprocal apart) inside
  let contained := fun index => inverse.source_refines.contains (coordinate.sample_inside_original index)
  ⟨coordinate, neighborhood.prepare coordinate.geometric contained⟩

end Inverse

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood

namespace Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.AtCoordinates

open Purelib
open Purelib.Data
open Purelib.Geometry.Rational
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Name.Coherent
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Polynomial.Approximation.Gaussian.Evaluation
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
open Purelib.Riemann.RootContinuation
open Purelib.Riemann.Readings.PreparedObservationNeighborhoods

variable {sheets : Nat} {curve : Curve sheets} {count : Nat}
  {site : ObservationNeighborhood (curve.infinityPolynomial curve.infinityBasePower) count}
  {ambient : Box}
  {track : Power.Track ((curve.infinityPolynomial curve.infinityBasePower).eval site.center) curve.rootDegree ambient}
  {sourceNeighborhood : Track.Neighborhood (curve.infinityPolynomial curve.infinityBasePower)
    curve.rootDegree site track}
  {coordinates : Track.Neighborhood.Coordinates sourceNeighborhood}
  {point : Gaussian.Basic.Canonical} {pointInside : coordinates.box.Contains point} {nonzero : point ≠ 0}
  {anchor : AtPoint.PreparedCoordinates curve coordinates point pointInside nonzero}

/-- The reciprocal branch or original selected primitive-power root on one actual saved overlap region.

Base power one retains its exact equality and performs no root isolation.
Every larger primitive power retains the original ExactRoot realization
through the displayed anchor, refined into the same parameter region.
-/
@[expose] def Inverse (region : AtCoordinates curve coordinates anchor) : Type :=
  Sum (PLift (curve.infinityBasePower = 1))
    (Track.Neighborhood.ExactRoot point nonzero (Infinity.baseDegree curve) region.box)

namespace Inverse

variable {region : AtCoordinates curve coordinates anchor}

/-- Select the genuine reciprocal or original primitive-power inverse automatically from the computed curve power. -/
def ofRegion (region : AtCoordinates curve coordinates anchor) : Inverse region :=
  if same : curve.infinityBasePower = 1 then .inl ⟨same⟩
  else
    have multiple : 2 ≤ curve.infinityBasePower := by
      have positive := curve.infinityBasePower_pos
      omega0
    .inr (Track.Neighborhood.ExactRoot.ofPoint point nonzero (Infinity.baseDegree curve)
      multiple region.box region.center_strict)

/-- The actual reciprocal-input box belonging to the selected primitive inverse branch. -/
@[expose] def radicandBox (inverse : Inverse region) : Box :=
  match inverse with
  | .inl _ => region.box
  | .inr root => root.coordinates.box

/-- The actual ordinary affine x observation belonging to this saved parameter anchor. -/
@[expose] def center (_inverse : Inverse region) : Gaussian.Basic.Canonical :=
  (point ^ curve.infinityBasePower)⁻¹

/-- The retained ordinary affine x observation is nonzero. -/
theorem center_nonzero (inverse : Inverse region) : inverse.center ≠ 0 :=
  Gaussian.Field.inv_ne_zero_direct (Gaussian.Power.pow_ne_zero_direct point nonzero curve.infinityBasePower)

/-- The original root-family output required by the selected primitive inverse branch. -/
@[expose] def RootOutput (inverse : Inverse region) (reciprocal : GeometricApproximation)
    (inside : ∀ index, inverse.radicandBox.Contains (reciprocal.sample index)) : Type 1 :=
  match inverse with
  | .inl _ => ULift.{1} Unit
  | .inr root => root.coordinates.Progressive reciprocal inside

/-- Read the actual parameter from the reciprocal or same selected original root output. -/
@[expose] def parameterOf (inverse : Inverse region) (reciprocal : GeometricApproximation)
    (inside : ∀ index, inverse.radicandBox.Contains (reciprocal.sample index)) :
    inverse.RootOutput reciprocal inside → GeometricApproximation :=
  match inverse with
  | .inl _ => fun _ => reciprocal
  | .inr _ => fun output =>
    Track.Neighborhood.Coordinates.Progressive.geometric (inside := inside) output

/-- Every actual emitted parameter remains in the same saved moving overlap region. -/
theorem parameterOf_inside (inverse : Inverse region) (reciprocal : GeometricApproximation)
    (inside : ∀ index, inverse.radicandBox.Contains (reciprocal.sample index))
    (output : inverse.RootOutput reciprocal inside) (index : Nat) :
    region.box.Contains ((inverse.parameterOf reciprocal inside output).sample index) := by
  cases inverse with
  | inl same =>
    change region.box.Contains (reciprocal.sample index)
    exact inside index
  | inr root =>
    change region.box.Contains
      ((Track.Neighborhood.Coordinates.Progressive.geometric (inside := inside) output).sample index)
    exact root.source_refines.contains (output.sample_inside_original index)

/-- Transport reciprocal-domain containment to the same explicitly retained reciprocal sample program. -/
theorem reciprocal_inside (inverse : Inverse region) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, inverse.radicandBox.Contains ((input.reciprocal apart).sample index))
    (reciprocal : {value : GeometricApproximation // value = input.reciprocal apart}) (index : Nat) :
    inverse.radicandBox.Contains (reciprocal.val.sample index) :=
  Eq.mpr (congrArg (fun value : GeometricApproximation => inverse.radicandBox.Contains (value.sample index))
    reciprocal.property) (inside index)

/-- Transport the original output containment to its same explicitly retained parameter stream. -/
theorem parameter_inside (inverse : Inverse region) (reciprocal : GeometricApproximation)
    (inside : ∀ index, inverse.radicandBox.Contains (reciprocal.sample index))
    (output : inverse.RootOutput reciprocal inside)
    (parameter : {value : GeometricApproximation // value = inverse.parameterOf reciprocal inside output})
    (index : Nat) : region.box.Contains (parameter.val.sample index) :=
  Eq.mpr (congrArg (fun value : GeometricApproximation => region.box.Contains (value.sample index))
    parameter.property) (inverse.parameterOf_inside reciprocal inside output index)

/-- The same reciprocal, original root output, actual parameter and retained component/ordinary caches.

Each numerical stream is materialized once before the next producer uses
it. The dependent identities retain its original input/output parent;
no selected label, action or containment certificate is supplied.
-/
@[expose] def Input (inverse : Inverse region) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, inverse.radicandBox.Contains ((input.reciprocal apart).sample index)) : Type 1 :=
  (reciprocalStream : {value : GeometricApproximation // value = input.reciprocal apart}) ×
  (output : inverse.RootOutput reciprocalStream.val (inverse.reciprocal_inside input apart inside reciprocalStream)) ×
  ((parameterStream : {value : GeometricApproximation // value = inverse.parameterOf reciprocalStream.val
      (inverse.reciprocal_inside input apart inside reciprocalStream) output}) ×
    PreparedCoordinates curve coordinates anchor parameterStream.val
      (fun index => region.refines_source.contains
        (inverse.parameter_inside reciprocalStream.val
          (inverse.reciprocal_inside input apart inside reciprocalStream) output parameterStream index)))

/-- Prepare one original root-output family and its actual geometric program over supplied source values. -/
private def prepareRootPair
    {degree : Nat.Positive.RootDegree} {rootCount : Nat}
    {rootSite : ObservationNeighborhood coordinatePolynomial rootCount} {rootAmbient : Box}
    {rootTrack : Power.Track (coordinatePolynomial.eval rootSite.center) degree rootAmbient}
    {rootNeighborhood : Track.Neighborhood coordinatePolynomial degree rootSite rootTrack}
    (rootCoordinates : Track.Neighborhood.Coordinates rootNeighborhood) (reciprocal : GeometricApproximation)
    (inside : ∀ index, rootCoordinates.box.Contains (reciprocal.sample index)) :
    (output : rootCoordinates.Progressive reciprocal inside) ×
      {parameter : GeometricApproximation // parameter = output.geometric} :=
  let output := Track.Neighborhood.Coordinates.Progressive.ofInput rootCoordinates reciprocal inside
  let parameter := output.geometric
  ⟨output, ⟨parameter, rfl⟩⟩

/-- Construct one actual inverse parameter and the same original moving-region caches from an ordinary x stream. -/
def prepareInput (inverse : Inverse region) (input : GeometricApproximation)
    (apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process)
    (inside : ∀ index, inverse.radicandBox.Contains ((input.reciprocal apart).sample index)) :
    inverse.Input input apart inside := by
  let reciprocal : {value : GeometricApproximation // value = input.reciprocal apart} :=
    ⟨input.reciprocal apart, rfl⟩
  cases inverse with
  | inl same =>
    let contained := Inverse.reciprocal_inside (.inl same) input apart inside reciprocal
    let output : RootOutput (.inl same) reciprocal.val contained := ⟨()⟩
    let parameter : {value : GeometricApproximation //
        value = parameterOf (.inl same) reciprocal.val contained output} := ⟨reciprocal.val, rfl⟩
    let parameterInside := Inverse.parameter_inside (.inl same) reciprocal.val contained output parameter
    exact ⟨reciprocal, output, ⟨parameter, AtCoordinates.prepare curve region parameter.val parameterInside⟩⟩
  | inr root =>
    let contained := Inverse.reciprocal_inside (.inr root) input apart inside reciprocal
    let rootSite := Track.Neighborhood.exactRootObservation point nonzero (Infinity.baseDegree curve)
    let pair := prepareRootPair (degree := Infinity.baseDegree curve) (rootSite := rootSite)
      (rootAmbient := root.source.1) (rootTrack := root.source.2.1) (rootNeighborhood := root.source.2.2)
      root.coordinates reciprocal.val contained
    let parameter : {value : GeometricApproximation //
        value = parameterOf (.inr root) reciprocal.val contained pair.1} := pair.2
    let parameterInside := Inverse.parameter_inside (.inr root) reciprocal.val contained pair.1 parameter
    exact ⟨reciprocal, pair.1, ⟨parameter, AtCoordinates.prepare curve region parameter.val parameterInside⟩⟩

namespace Input

variable {inverse : Inverse region} {input : GeometricApproximation}
  {apart : Process.Apart.Possible.PossibleApart (CoherentNamed.ofApproximation input.toApproximation).name.process}
  {inside : ∀ index, inverse.radicandBox.Contains ((input.reciprocal apart).sample index)}

/-- The retained reciprocal stream of the incoming ordinary x program. -/
@[expose] def reciprocalStream (result : inverse.Input input apart inside) :
    {value : GeometricApproximation // value = input.reciprocal apart} := result.1

/-- The primitive-root continuation output on the retained reciprocal stream. -/
@[expose] def output (result : inverse.Input input apart inside) :
    inverse.RootOutput result.reciprocalStream.val
      (inverse.reciprocal_inside input apart inside result.reciprocalStream) := result.2.1

/-- The emitted infinity parameter stream obtained from the root output. -/
@[expose] def parameterStream (result : inverse.Input input apart inside) :
    {value : GeometricApproximation // value = inverse.parameterOf result.reciprocalStream.val
      (inverse.reciprocal_inside input apart inside result.reciprocalStream) result.output} := result.2.2.1

/-- The retained component and ordinary overlap coordinate caches on the emitted parameter. -/
@[expose] def preparedCharts (result : inverse.Input input apart inside) :
    PreparedCoordinates curve coordinates anchor result.parameterStream.val
      (fun index => region.refines_source.contains
        (inverse.parameter_inside result.reciprocalStream.val
          (inverse.reciprocal_inside input apart inside result.reciprocalStream)
          result.output result.parameterStream index)) := result.2.2.2

/-- Read the same reciprocal stream retained before inverse-root continuation. -/
@[expose] def reciprocal (result : inverse.Input input apart inside) : GeometricApproximation :=
  result.reciprocalStream.val

/-- Read the same reciprocal or continued primitive-root parameter stream. -/
@[expose] def parameter (result : inverse.Input input apart inside) : GeometricApproximation :=
  result.parameterStream.val

/-- Every retained parameter sample lies in the original moving region. -/
theorem parameter_inside (result : inverse.Input input apart inside) (index : Nat) :
    region.box.Contains (result.parameter.sample index) :=
  inverse.parameter_inside result.reciprocalStream.val
    (inverse.reciprocal_inside input apart inside result.reciprocalStream)
    result.output result.parameterStream index

/-- Read the same actual component output, apartness, affine streams and ordinary output caches. -/
@[expose] def charts (result : inverse.Input input apart inside) :
    PreparedCoordinates curve coordinates anchor result.parameter
      (fun index => region.refines_source.contains (result.parameter_inside index)) := result.preparedCharts

/-- The retained inverse parameter reconstructs the same incoming ordinary x program in either primitive branch.

The reciprocal branch uses its exact primitive-power-one identity. The
root branch consumes the same original Progressive power equation and
saved reciprocal/parameter streams before original division cancellation.
-/
def base_equivalent (result : inverse.Input input apart inside) :
    NamedEquivalent (Infinity.progressiveBase curve result.parameter result.charts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name := by
  cases inverse with
  | inl same =>
    apply Infinity.base_equivalent_of_reciprocal curve same.down input
      result.parameter result.charts.apart
    intro index
    have retained := congrArg (fun stream : GeometricApproximation => stream.sample index)
      result.parameterStream.property
    change result.parameter.sample index = result.reciprocal.sample index at retained
    have reciprocal := congrArg (fun stream : GeometricApproximation => stream.sample index)
      result.reciprocalStream.property
    exact retained.trans (reciprocal.trans (input.reciprocal_sample apart index))
  | inr root =>
    let parameter := result.parameter
    let prepared := parameter.prepared result.charts.apart
    let original := CoherentNamed.ofApproximation parameter.toApproximation
    let reciprocal := result.reciprocal
    let reciprocalName := CoherentNamed.ofApproximation reciprocal.toApproximation
    let inputName := CoherentNamed.ofApproximation input.toApproximation
    have coordinateValues := Geometric.polynomialEval_equivalent
      coordinatePolynomial reciprocalName reciprocal (NamedEquivalent.refl _)
    have identity := Sequence.Name.Equivalence.approximationEquivalent_toNamed
      (Sequence.Equivalence.approximationEquivalentOfSamplesEq
        (Geometric.polynomialEval coordinatePolynomial reciprocal).toApproximation
        reciprocal.toApproximation (by
          intro index
          change (Geometric.polynomialEval coordinatePolynomial reciprocal).sample index = reciprocal.sample index
          rw [Geometric.polynomialEval_sample, coordinatePolynomial_eval]))
    have convention := Name.Coherent.Power.positivePower_equivalent_namedPower original (curve.infinityBasePower - 1)
    rw [Nat.sub_add_cancel (Nat.succ_le_of_lt curve.infinityBasePower_pos)] at convention
    have outputSame := congrArg (fun stream : GeometricApproximation =>
      (Name.Coherent.Power.positivePower (CoherentNamed.ofApproximation stream.toApproximation)
        (curve.infinityBasePower - 1)).name) result.parameterStream.property
    have equation : NamedEquivalent
        (Name.Coherent.Power.positivePower original (curve.infinityBasePower - 1)).name
        (Horner.polynomialEval coordinatePolynomial reciprocalName).name :=
      (Track.Neighborhood.Coordinates.Progressive.power_equation
        (inside := Inverse.reciprocal_inside (.inr root) input apart inside result.reciprocalStream)
        result.output).transport outputSame.symm rfl
    have powers : NamedEquivalent
        (Name.Coherent.Power.namedPower prepared curve.infinityBasePower).name reciprocalName.name :=
      (Name.Coherent.Power.namedPower_respects prepared original
        (parameter.preparedEquivalent result.charts.apart).symm curve.infinityBasePower).trans
          (convention.symm.trans (equation.trans (coordinateValues.trans identity)))
    have pointwise := Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      input.toApproximation reciprocal.toApproximation (Sequence.Constant.constantApproximation 1) (by
        intro index
        change 1 = input.sample index * reciprocal.sample index
        have retained : reciprocal.sample index = (input.reciprocal apart).sample index :=
          congrArg (fun stream : GeometricApproximation => stream.sample index) result.reciprocalStream.property
        rw [retained, input.reciprocal_sample_inv apart index]
        exact (Gaussian.Basic.Canonical.mul_inv_cancel _ (input.sample_nonzero apart index)).symm)
    have products := (Name.Coherent.Arithmetic.Product.Congruence.coherentMul_respects
      inputName inputName (Name.Coherent.Power.namedPower prepared curve.infinityBasePower) reciprocalName
      (NamedEquivalent.refl _) powers).trans
        (pointwise.trans (Sequence.Name.Exact.exact_toConstantNamed 1).symm)
    have cancellation := CoherentNamed.divPower.mul_cancel (CoherentNamed.Coherence.exact 1) prepared
      (parameter.preparedApart result.charts.apart) curve.infinityBasePower
    have restored := Division.Cancellation.coherentMul_cancel_namedPower_right prepared
      (Infinity.baseOfParameter curve prepared (parameter.preparedApart result.charts.apart)) inputName
      (parameter.preparedApart result.charts.apart) curve.infinityBasePower
      (cancellation.trans products.symm)
    exact (Infinity.preparedBase_equivalent curve parameter result.charts.apart).symm.trans restored

/-- Forward x agreement recovers the same original parameter through its retained component and ordinary banks. -/
def parameter_equivalent (result : inverse.Input input apart inside) (original : GeometricApproximation)
    (originalInside : ∀ index, region.box.Contains (original.sample index))
    (originalCharts : PreparedCoordinates curve coordinates anchor original
      (fun index => region.refines_source.contains (originalInside index)))
    (base : NamedEquivalent (Infinity.progressiveBase curve original originalCharts.apart).name
      (CoherentNamed.ofApproximation input.toApproximation).name) :
    Equivalent original.toApproximation result.parameter.toApproximation :=
  PreparedCoordinates.parameters_equivalent_of_base original result.parameter originalCharts result.charts
    (base.trans result.base_equivalent.symm)

end Input

end Inverse

end Purelib.Curves.Superelliptic.Charts.Infinity.Overlap.Neighborhood.AtCoordinates
