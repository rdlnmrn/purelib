module

public import Purelib.RootIsolation.Progressive.Power.Unit.Owner.Preparation
public import Purelib.RootIsolation.Progressive.Power.Frame.Preparation.Localization
public import Purelib.Riemann.RootContinuation.CoherentRoot.Polynomial
import Purelib.RootIsolation.Power.Unit.Source.Refinement
import Purelib.RootIsolation.Track.Comparison.Refinement
public import Purelib.RootIsolation.Power.Localization
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product.Congruence
import Purelib.Approximation.Gaussian.Sequence.Arithmetic.Multiplication.Bridge

/-!
# Robust and canonical root readings at one retained unit-frame occurrence

The robust owner's saved source state refines both original initial boxes.
The supplied root tracks and their actual CertifiedNames remain the two
reading owners. Products use the same supplied factor, and their original
root selections belong to one retained complete localization.
-/

public section

namespace Purelib.RootIsolation.Progressive.Power.Unit.Frame

open Purelib
open Purelib.Data
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Geometry.Rational
open Purelib.Riemann.RootContinuation
open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic.Product
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.RootIsolation.Progressive.Power.Frame.Preparation (Prepared)

variable {parameter : Canonical} {nonzero : parameter ≠ 0} {unit : normSq parameter = 1}
  {degree : RootDegree} {degreeTwo : 2 ≤ degree.value} {index : Fin degree.value}

/-- Compare saved robust and canonical root outputs at their same original unit occurrence.

The prepared robust owner supplies its already retained source state. Both
initial-box refinements follow from that state's original readbacks; no
robust-source, isolation, owner or CertifiedName producer is executed.
The existing comparison provider retains its own finite refinement requests.
-/
def outputs_equivalent
    (frame : Prepared nonzero degree degreeTwo)
    (robustOwner : Unit.Owner.Preparation.Prepared nonzero unit degree degreeTwo index)
    {robustAmbient : Box}
    (robustTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree) robustAmbient)
    (robustInitial : robustTrack.initial.box = robustOwner.owner.owner.box)
    (robustProgram : CoherentRoot.CertifiedName robustTrack)
    (robustOutput : {value : GeometricApproximation // value = robustProgram.geometric})
    (canonicalTrack : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)))
    (canonical_eq : canonicalTrack = (frame.track index).val)
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric}) :
    NamedEquivalent robustOutput.val.toApproximation.toNamed canonicalOutput.val.toApproximation.toNamed := by
  let saved := robustOwner.source.val
  let common := canonicalTrack.startingAt saved
  have canonicalReadback : canonicalTrack = Power.Isolation.Track.isolatedTrack nonzero degree degreeTwo index :=
    canonical_eq.trans (frame.track index).property
  have sourceInitial : saved.box.Refines
      (Power.Isolation.Track.isolatedTrack nonzero degree degreeTwo index).initial.box :=
    Eq.mpr (congrArg (fun state : Power.Unit.Source.Preparation.State parameter degree =>
      state.box.Refines (Power.Isolation.Track.isolatedTrack nonzero degree degreeTwo index).initial.box)
      robustOwner.source.property)
      (Power.Unit.Source.Refinement.unitRobustSourceState_refinesInitial nonzero unit degree degreeTwo index)
  have canonicalRefines : common.initial.box.Refines canonicalTrack.initial.box :=
    Eq.mpr (congrArg (fun track : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox
        (Power.Gaussian.rootPolynomial parameter degree)) => saved.box.Refines track.initial.box)
      canonicalReadback) sourceInitial
  have sourceRobust : saved.box.Refines (Power.Unit.Box.unitRobustBox nonzero unit degree degreeTwo index) :=
    Eq.mpr (congrArg (fun state : Power.Unit.Source.Preparation.State parameter degree =>
      state.box.Refines (Power.Unit.Box.unitRobustBox nonzero unit degree degreeTwo index))
      robustOwner.source.property)
      (Power.Unit.Source.Refinement.unitRobustSourceState_refinesBox nonzero unit degree degreeTwo index)
  have robustReadback : robustTrack.initial.box =
      Power.Unit.Box.unitRobustBox nonzero unit degree degreeTwo index :=
    robustInitial.trans (congrArg (fun owner : Owner.Local.Basic.LocalOwner
      (Power.Gaussian.rootPolynomial parameter degree) => owner.box) robustOwner.owner.owner_eq)
  have robustRefines : common.initial.box.Refines robustTrack.initial.box :=
    Eq.mpr (congrArg (fun box => saved.box.Refines box) robustReadback) sourceRobust
  let localized := frame.localization
  let first := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines
    (Power.Isolation.isolationInput nonzero degree degreeTwo) localized.elimination
    (.canonical localized.elimination) robustTrack common robustRefines
  let second := RootIsolation.Track.Comparison.namedEquivalent_of_initial_refines
    (Power.Isolation.isolationInput nonzero degree degreeTwo) localized.elimination
    (.canonical localized.elimination) canonicalTrack common canonicalRefines
  let programs := (first.trans second.symm).transport
    (congrArg CoherentNamed.name robustProgram.value_eq.symm)
    (congrArg CoherentNamed.name canonicalProgram.value_eq.symm)
  let firstOutput := robustProgram.geometric_agreesWith robustOutput.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) robustOutput.property)
  let lastOutput := canonicalProgram.geometric_agreesWith canonicalOutput.val (fun stage =>
    congrArg (fun value : GeometricApproximation => value.sample stage) canonicalOutput.property)
  exact firstOutput.symm.trans (programs.trans lastOutput)

/-- Multiplication preserves the normalization of the same saved robust and canonical outputs.

Both products are supplied actual values. Their complete multiplication
readbacks preserve the common factor and the original sample programs;
the operation constructs comparisons without preparing another product.
-/
def products_equivalent
    (frame : Prepared nonzero degree degreeTwo)
    (robustOwner : Unit.Owner.Preparation.Prepared nonzero unit degree degreeTwo index)
    {robustAmbient : Box}
    (robustTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree) robustAmbient)
    (robustInitial : robustTrack.initial.box = robustOwner.owner.owner.box)
    (robustProgram : CoherentRoot.CertifiedName robustTrack)
    (robustOutput : {value : GeometricApproximation // value = robustProgram.geometric})
    (canonicalTrack : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)))
    (canonical_eq : canonicalTrack = (frame.track index).val)
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    (factor : GeometricApproximation)
    (robustProduct : {value : GeometricApproximation // value = robustOutput.val.mul factor})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor}) :
    NamedEquivalent robustProduct.val.toApproximation.toNamed canonicalProduct.val.toApproximation.toNamed := by
  let first := CoherentNamed.ofApproximation robustOutput.val.toApproximation
  let second := CoherentNamed.ofApproximation canonicalOutput.val.toApproximation
  let multiplier := CoherentNamed.ofApproximation factor.toApproximation
  let roots := outputs_equivalent frame robustOwner robustTrack robustInitial robustProgram robustOutput
    canonicalTrack canonical_eq canonicalProgram canonicalOutput
  let firstProduct : NamedEquivalent (CoherentNamed.mul first multiplier).name
      robustProduct.val.toApproximation.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      robustOutput.val.toApproximation factor.toApproximation robustProduct.val.toApproximation (by
        intro stage
        exact (congrArg (fun value : GeometricApproximation => value.sample stage) robustProduct.property).trans
          (GeometricApproximation.mul_sample robustOutput.val factor stage))
  let secondProduct : NamedEquivalent (CoherentNamed.mul second multiplier).name
      canonicalProduct.val.toApproximation.toNamed :=
    Sequence.Arithmetic.Multiplication.Bridge.mulToNamed_equivalent_pointwise
      canonicalOutput.val.toApproximation factor.toApproximation canonicalProduct.val.toApproximation (by
        intro stage
        exact (congrArg (fun value : GeometricApproximation => value.sample stage) canonicalProduct.property).trans
          (GeometricApproximation.mul_sample canonicalOutput.val factor stage))
  exact firstProduct.symm.trans
    ((Congruence.coherentMul_respects first second multiplier multiplier roots (NamedEquivalent.refl _)).trans
      secondProduct)

/-- Robust and canonical product readings select the same original owner in their common retained localization.

The selections retain their actual products and independent localization
requests. Their whole-program comparison identifies the stored original
owner indices; no root-selection search or matching is performed here.
-/
theorem product_ownerIndex
    (frame : Prepared nonzero degree degreeTwo)
    (robustOwner : Unit.Owner.Preparation.Prepared nonzero unit degree degreeTwo index)
    {robustAmbient : Box}
    (robustTrack : Track.Basic.WindingOneTrack
      (Power.Gaussian.rootPolynomial parameter degree) robustAmbient)
    (robustInitial : robustTrack.initial.box = robustOwner.owner.owner.box)
    (robustProgram : CoherentRoot.CertifiedName robustTrack)
    (robustOutput : {value : GeometricApproximation // value = robustProgram.geometric})
    (canonicalTrack : Track.Basic.WindingOneTrack (Power.Gaussian.rootPolynomial parameter degree)
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox (Power.Gaussian.rootPolynomial parameter degree)))
    (canonical_eq : canonicalTrack = (frame.track index).val)
    (canonicalProgram : CoherentRoot.CertifiedName canonicalTrack)
    (canonicalOutput : {value : GeometricApproximation // value = canonicalProgram.geometric})
    (factor : GeometricApproximation)
    (robustProduct : {value : GeometricApproximation // value = robustOutput.val.mul factor})
    (canonicalProduct : {value : GeometricApproximation // value = canonicalOutput.val.mul factor})
    (robustSelection : frame.localization.RootSelection robustProduct.val)
    (canonicalSelection : frame.localization.RootSelection canonicalProduct.val) :
    Power.Localization.ownerIndex robustSelection = Power.Localization.ownerIndex canonicalSelection := by
  let comparison := products_equivalent frame robustOwner robustTrack robustInitial robustProgram robustOutput
    canonicalTrack canonical_eq canonicalProgram canonicalOutput factor robustProduct canonicalProduct
  have owners := robustSelection.owner_eq_of_equivalent canonicalSelection
    (GeometricApproximation.equivalent_of_named robustProduct.val canonicalProduct.val comparison)
  have scalar := congrArg Fin.val owners
  apply Fin.ext
  exact scalar

end Purelib.RootIsolation.Progressive.Power.Unit.Frame
