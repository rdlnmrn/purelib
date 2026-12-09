module

import Purelib.Polynomial.Dense.Gaussian.Constants

public import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation
public import Purelib.Polynomial.Winding.Polygon.Comparison
import Purelib.RootIsolation.Progressive.Power.Unit.Vertex.Preparation.Bounds
import Purelib.RootIsolation.Progressive.Power.Unit.Frame.Comparison
import Purelib.Approximation.Gaussian.Geometric.Equivalence
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Riemann.RootContinuation.RootOwnerCommonRefinement
import Purelib.Riemann.RootContinuation.CoherentRoot
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Geometry.Gaussian.UnitCircle.Basic
import Purelib.RootIsolation.Power.Unit.Box
import Purelib.RootIsolation.Power.Unit.Box.Residual
import Purelib.Data.Gaussian.Sign.CauchyComparison
import Purelib.RootIsolation.Power.Unit.Segment.Homotopy
import Purelib.RootIsolation.Power.Unit.Segment.Clearance
import Purelib.RootIsolation.Power.Unit.Move.Budget
import Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate
import Purelib.Polynomial.Dense.Gaussian.Power.Coordinate
import Purelib.Geometry.Rational.Affine
import Purelib.Data.Rat.Fraction.Order.Arithmetic

/-!
# Paid comparison of canonical and robust unit-vertex readings

The original canonical and robust outputs retain their prepared frames.
A finite comparison with the saved strictly interior robust state gives
all later canonical readings the same original robust-box membership.
-/

public section

namespace Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex.Prepared

open Purelib
open Purelib.Data.Nat.Positive (RootDegree)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Sign
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational
open Purelib.Geometry.Gaussian.UnitCircle.Basic (UnitVertex)
open Purelib.RootIsolation
open Purelib.RootIsolation.Progressive.Power.Unit
open Purelib.Data.Gaussian.Norm.Nonzero (nonzero_of_normSq_eq_one)
open Purelib.Approximation.Gaussian

variable {degree : RootDegree} {degreeTwo : 2 ≤ degree.value}

open Purelib.Data.Rat
open Purelib.Data.Gaussian.Norm.Basic (normSq normSq_eq_canonical)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Riemann.RootContinuation
open Purelib.RootIsolation.Power.Unit.Move.Budget (UnitMoveSmall)
open Purelib.Polynomial.Dense.Gaussian.Monomial.Coordinate (coordinatePolynomial)
open Purelib.Polynomial.Dense.Gaussian.Constants (gaussianConstant)
open Purelib.Polynomial.Dense.Gaussian.Power.Coordinate (coordinatePositivePower)

/-- Compare one retained robust output with a supplied canonical output at the same unit-vertex occurrence. -/
def output_equivalent {vertex : UnitVertex}
    (source reference : UnitVertex.Prepared vertex degree degreeTwo) (index : Fin degree.value)
    (output : {value : Geometric.GeometricApproximation // value =
      (reference.canonical.root reference.roots index).geometric}) :
    NamedEquivalent
      (CoherentNamed.ofApproximation (source.robustRoots.get index).output.val.toApproximation).name
      (CoherentNamed.ofApproximation output.val.toApproximation).name := by
  let entry := source.robustRoots.get index
  let track := (reference.canonical.track index).val
  have trackRead : track = (source.canonical.track index).val :=
    (reference.canonical.track index).property.trans (source.canonical.track index).property.symm
  exact Frame.outputs_equivalent source.canonical entry.owned.1 entry.owned.2.val
    (Frame.Preparation.OwnerTrack.initial_box entry.owned) entry.program entry.output
    track trackRead (reference.canonical.root reference.roots index) output

/-- The exact original canonical root-output field at one retained unit-vertex occurrence.

This view keeps the same saved frame, Family and root index in the output
identity. It adds no data and prepares no replacement root or owner.
-/
@[expose] def CanonicalOutput {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) : Type :=
  {value : GeometricApproximation // value = (saved.canonical.root saved.roots index).geometric}

namespace OutputInterior

/-- The exact all-later sample-containment field at one original robust occurrence.

The retained comparison supplies its actual left observation index. This
named proposition keeps that scalar bound separate from the complete
radius and comparison tuple during construction.
-/
@[expose] def TailInside (vertex : UnitVertex) (index : Fin degree.value)
    (output : GeometricApproximation) (firstStage : Nat) : Prop :=
  ∀ stage, firstStage ≤ stage →
    (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit
      degree degreeTwo index).Contains (output.sample stage)

end OutputInterior

/-- One paid original-output comparison with an all-later reading in the same robust owner box.

The retained positive radius and original Comparison refer to the supplied
output and the same saved robust stream. The erased readback gives box
membership beyond the actual selected left index; no new root owner is added.
-/
@[expose] def OutputInterior {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) (output : GeometricApproximation) (start : Nat) : Type :=
  (radius : {value : Fraction.Rational // 0 < value}) ×
    {paid : Equivalence.Comparison output.toApproximation
      (saved.robustRoots.get index).output.val.toApproximation start 1 (radius.val ^ 2) //
      OutputInterior.TailInside (degreeTwo := degreeTwo) vertex index output paid.leftIndex}

namespace OutputInterior

/-- A paid comparison enters the same outer box when its retained right stream stays in the inner box.

Both geometric streams, both boxes and the Comparison are supplied values.
Scalar sample readbacks identify its close bound before the original
nearby-point law is applied with explicit points. No stream is resampled.
-/
private theorem inside_of_comparison (inner outer : Box) (left right : GeometricApproximation)
    (start : Nat) (strict : inner.StrictInterior outer)
    (paid : Equivalence.Comparison left.toApproximation right.toApproximation
      start 1 ((RootOwnerCommonRefinement.interiorRadius inner outer) ^ 2))
    (rightInside : ∀ stage, 1 ≤ stage → inner.Contains (right.sample stage)) :
    ∀ stage, paid.leftIndex ≤ stage → outer.Contains (left.sample stage) := by
  intro stage later
  have close : normSq (left.sample stage - right.sample paid.rightIndex) <
      (RootOwnerCommonRefinement.interiorRadius inner outer) ^ 2 :=
    Eq.mp (congrArg₂ (fun first last => normSq (first - last) <
      (RootOwnerCommonRefinement.interiorRadius inner outer) ^ 2)
        (left.toApproximation_sample stage) (right.toApproximation_sample paid.rightIndex))
          (paid.close later (Nat.le_refl paid.rightIndex))
  have canonicalClose := Eq.mp (congrArg (fun reading : Fraction.Rational =>
    reading < (RootOwnerCommonRefinement.interiorRadius inner outer) ^ 2)
      (normSq_eq_canonical (left.sample stage - right.sample paid.rightIndex))) close
  have near := RootOwnerCommonRefinement.nearby_inside (inner := inner) (outer := outer)
    (point := right.sample paid.rightIndex) (nearby := left.sample stage) strict
    (rightInside paid.rightIndex paid.right_ge) canonicalClose
  exact near.contains

/-- Pack the same retained radius, comparison and scalar containment proof as the original exact tuple. -/
private def ofData {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value) (output : GeometricApproximation) (start : Nat)
    (radius : {value : Fraction.Rational // 0 < value})
    (paid : Equivalence.Comparison output.toApproximation
      (saved.robustRoots.get index).output.val.toApproximation start 1 (radius.val ^ 2))
    (inside : TailInside (degreeTwo := degreeTwo) vertex index output paid.leftIndex) :
    OutputInterior saved index output start := ⟨radius, paid, inside⟩

end OutputInterior

/-- Pay the original canonical output's entry into its same retained robust box.

The actual robust certificate already contains its strictly interior state
at index one. Its four-side margin selects one comparison on the two saved
streams. Pointwise input readback retains the requested original output,
both selected indices and all later readings without preparing a root or frame.
-/
def prepareOutputInterior {vertex : UnitVertex} (saved : UnitVertex.Prepared vertex degree degreeTwo)
    (index : Fin degree.value)
    (canonical : CanonicalOutput saved index)
    (output : GeometricApproximation) (samples : ∀ stage, output.sample stage = canonical.val.sample stage)
    (start : Nat) : OutputInterior saved index output start := by
  let entry := saved.robustRoots.get index
  let inner := entry.program.stateAt 1
  let outer := entry.owned.2.val.initial.box
  have strict : inner.box.StrictInterior outer :=
    Eq.mp (congrArg (fun box : Box => inner.box.StrictInterior box) entry.program.stateAt_zero_box)
      (entry.program.stateAt_succ_strict 0)
  let radius := RootOwnerCommonRefinement.interiorRadius inner.box outer
  have positive : 0 < radius := RootOwnerCommonRefinement.interiorRadius_positive strict
  let original := (GeometricApproximation.equivalent_of_named canonical.val entry.output.val
    (saved.output_equivalent saved index canonical).symm).compare start 1 (radius ^ 2)
      (Fraction.Order.Arithmetic.pow_pos_direct positive 2)
  let paid := original.withSamples output.toApproximation entry.output.val.toApproximation samples (fun _ => rfl)
  have rightInside (stage : Nat) (later : 1 ≤ stage) : inner.box.Contains (entry.output.val.sample stage) := by
    have sampleRead : entry.output.val.sample stage = entry.program.approximation.sample stage :=
      congrArg (fun value : GeometricApproximation => value.sample stage) entry.output.property
    exact Eq.mpr (congrArg inner.box.Contains sampleRead) (entry.program.sample_inside_stateAt later)
  have inside : OutputInterior.TailInside (degreeTwo := degreeTwo) vertex index output paid.leftIndex := by
    have contained := OutputInterior.inside_of_comparison inner.box outer output entry.output.val start
      strict paid rightInside
    intro stage later
    exact Eq.mp (congrArg (fun box : Box => box.Contains (output.sample stage))
    (Frame.Preparation.OwnerTrack.initial_box_original entry.owned)) (contained stage later)
  exact OutputInterior.ofData saved index output start ⟨radius, positive⟩ paid inside

namespace OutputInterior

open Purelib.Polynomial.Winding

variable {vertex : UnitVertex} {saved : UnitVertex.Prepared vertex degree degreeTwo}
  {index : Fin degree.value} {output : GeometricApproximation} {start : Nat}

/-- Read the same paid Comparison and its original selected observation indices. -/
@[expose] def comparison (paid : OutputInterior saved index output start) :
    Equivalence.Comparison output.toApproximation (saved.robustRoots.get index).output.val.toApproximation
      start 1 (paid.1.val ^ 2) := paid.2.val

/-- Every later reading of the supplied original output lies in its same indexed robust box. -/
theorem inside (paid : OutputInterior saved index output start) (stage : Nat)
    (later : paid.comparison.leftIndex ≤ stage) :
    (Power.Unit.Box.unitRobustBox (nonzero_of_normSq_eq_one vertex.unit) vertex.unit
      degree degreeTwo index).Contains (output.sample stage) := paid.2.property stage later

/-- A paid original reading joins its same robust owner's rational anchor with the positive quarter floor.

The all-later membership and original anchor readback supply both endpoints
of the existing robust-box homotopy. The actual reading index remains the
chosen original source stage, and the anchor is not asserted to be an exact root.
-/
theorem join (paid : OutputInterior saved index output start) (stage : Nat)
    (later : paid.comparison.leftIndex ≤ stage) :
    Polygon.Comparison.SegmentHomotopyFormula (coordinatePositivePower (degree.value - 1)) coordinatePolynomial
      (output.sample stage) (saved.robustRoots.get index).owned.1.owner.owner.box.anchor
      vertex.value vertex.value ∧
    ∀ time, 0 ≤ time ∧ time ≤ 1 → (1 / 4 : Fraction.Rational) ≤ normSq
      (Affine.line (output.sample stage)
        ((saved.robustRoots.get index).owned.1.owner.owner.box.anchor - output.sample stage) time) := by
  have first := paid.inside stage later
  have last := saved.anchor_inside index
  exact ⟨Power.Unit.Segment.Homotopy.unitRobustSegmentConstantTargetHomotopy vertex.unit vertex.unit
    degree degreeTwo (UnitMoveSmall.reflexive vertex.unit degree degreeTwo) index first last,
    fun time unit => Power.Unit.Segment.Clearance.unitRobustSegment_coordinate_lower
      (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index first last unit⟩

/-- A common nonzero factor compares the paid original output reading with its same retained owner anchor.

The supplied comparison retains its selected stage floor and both original
streams. The existing all-later box readback supplies the same robust
residual margin for the two multiplied polynomial images.
-/
theorem join_mul (paid : OutputInterior saved index output start) (stage : Nat)
    (later : paid.comparison.leftIndex ≤ stage)
    (factor : Data.Gaussian.Basic.Canonical) (nonzero : factor ≠ 0) :
    Polygon.Comparison.SegmentHomotopyFormula
      (gaussianConstant factor * coordinatePositivePower (degree.value - 1))
      (gaussianConstant factor * coordinatePolynomial)
      (output.sample stage) (saved.robustRoots.get index).owned.1.owner.owner.box.anchor
      vertex.value vertex.value := by
  have first := paid.inside stage later
  have last := saved.anchor_inside index
  exact Power.Unit.Segment.Homotopy.unitRobustSegmentConstantTargetHomotopy_mul vertex.unit vertex.unit
    degree degreeTwo (UnitMoveSmall.reflexive vertex.unit degree degreeTwo) index first last factor nonzero

/-- Every paid all-later reading has endpoint correction two under the same common factor at an axis vertex.

The original comparison's selected source floor supplies containment in
the same indexed robust box. Its actual output sample and vertex parameter
remain the two original endpoint observations.
-/
theorem common_correction (paid : OutputInterior saved index output start) (stage : Nat)
    (later : paid.comparison.leftIndex ≤ stage)
    (realSquare : (((⟨1, 1⟩ : Canonical) * vertex.value).re) ^ 2 = (1 : Rational))
    (imaginarySquare : (((⟨1, 1⟩ : Canonical) * vertex.value).im) ^ 2 = (1 : Rational)) :
    CauchyComparison.vertexHomotopyCorrection2
      ((⟨1, 1⟩ : Canonical) * output.sample stage ^ degree.value)
      ((⟨1, 1⟩ : Canonical) * vertex.value) = 2 :=
  Power.Unit.Box.Residual.unitRobustBox_common_correction
    (nonzero_of_normSq_eq_one vertex.unit) vertex.unit degree degreeTwo index
    (paid.inside stage later) realSquare imaginarySquare

end OutputInterior

end Purelib.Geometry.Gaussian.UnitCircle.Basic.UnitVertex.Prepared

end
