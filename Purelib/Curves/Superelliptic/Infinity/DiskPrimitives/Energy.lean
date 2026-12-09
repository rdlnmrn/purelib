module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Integration.Energy.AffineTriangle
public import Purelib.Algebra.FiniteSum.Fin
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
import Purelib.Integration.Energy.AffineTriangle.PrimitiveBox
import Purelib.Algebra.FiniteSum.Rational.Order
import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Geometry.Rational.Affine.Segment.Directions
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Signed energy and physical loss of the original installed infinity disk -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Data
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Fin.Cyclic.Successor (cyclicSuccessor)
open Rat.Fraction (Rational)
open Rat.Fraction.Order
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_cast sumFin_congr sumFin_neg)
open Purelib.Algebra.FiniteSum.Rational.Order.Positivity (sumFin_mono)
open Purelib.Integration.Energy
open Purelib.Geometry.Rational.Affine.Segment.ForwardDirection
  (coordinateLength coordinateLength_nonnegative normSq_le_coordinateLength_sq)
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box (denseLipschitzBound)
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

namespace DiskRimPreparation

variable {retained : ReciprocalPreparation charts rows start}
  {chart : Fin prepared.components.components.length} {disk : Disk component word}
  {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}

/-- The cyclic successor face is the next original start in the retained rim word. -/
private def nextFace (disk : Disk component word) (face : Fin disk.1.length) : Fin disk.1.length :=
  let position := Fin.cast disk.word_length face
  Fin.cast disk.word_length.symm (cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position)

/-- Centering the primitive and moving the first corner cyclically preserves signed energy. -/
private theorem centered_energy_eq (origin next current : Canonical) :
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint 0)
      (Polygon.energyPrimitivePoint (next - origin)) (Polygon.energyPrimitivePoint (current - origin)) =
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint next)
      (Polygon.energyPrimitivePoint current) (Polygon.energyPrimitivePoint origin) := by
  rw [AffineTriangle.primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy,
    AffineTriangle.primitiveTriangleEnergy_energyPrimitivePoint_eq_crossEnergy]
  unfold AffineTriangle.crossEnergy Gaussian.Basic.conj
  simp only [Gaussian.Basic.sub_zero, Gaussian.Basic.sub_re, Gaussian.Basic.sub_im,
    Gaussian.Basic.mul_im, Rat.Fraction.Field.div_eq_mul_inv_direct]
  ring1

/-- The disk signed energy reads every original face from its saved ordered corner table. -/
@[expose] public def signedEnergy (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    Rational :=
  sumFin (fun face =>
    let corners := saved.2.2.2.val face
    AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
      (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2)))

/-- The physical loss of the original disk is the sum of its actual chord and radial products.

Each face reads its two original observations. The mixed primitive's
domain ceiling scales their coordinate lengths, with the chord read
between the two consecutive rim starts and the radius from their
original chart center.
-/
public def signedEnergyLoss (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    Rational :=
  let polynomial := saved.2.2.1.1.val.primitive.value
  let slope := denseLipschitzBound polynomial (retained.seed chart).domain
  let origin := charts.site.val.center
  let points := saved.2.1.val
  slope * sumFin (fun face =>
    let next := (points (nextFace disk face)).val
    let current := (points face).val
    coordinateLength (current - next) * coordinateLength (origin - next))

/-- The ordered centered values pay the actual physical chord and radial spans. -/
private theorem oriented_sample_energy_lower (value : CoefficientPolynomial) (domain : Box)
    (origin next current : Canonical) (corners : PrimitiveValues 3)
    (centerInside : domain.Contains origin) (nextInside : domain.Contains next)
    (currentInside : domain.Contains current) (centerRead : corners 0 = 0)
    (nextRead : corners 1 = value.eval next - value.eval origin)
    (currentRead : corners 2 = value.eval current - value.eval origin) :
    -(denseLipschitzBound value domain *
        (coordinateLength (current - next) * coordinateLength (origin - next))) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
        (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2)) := by
  have retainedOrder := centered_energy_eq (value.eval origin) (value.eval next) (value.eval current)
  have bound := AffineTriangle.polynomial_energy_lower_of_squared_spans value domain
    nextInside currentInside centerInside
    (coordinateLength_nonnegative (current - next)) (coordinateLength_nonnegative (origin - next))
    (normSq_le_coordinateLength_sq (current - next)) (normSq_le_coordinateLength_sq (origin - next))
  have association : -(denseLipschitzBound value domain *
      (coordinateLength (current - next) * coordinateLength (origin - next))) =
    -(denseLipschitzBound value domain * coordinateLength (current - next) * coordinateLength (origin - next)) := by
    ring1
  rw [centerRead, nextRead, currentRead]
  exact association.trans_le (bound.trans_eq retainedOrder.symm)

set_option cleanup.letToHave false in
/-- Each original signed face is bounded below by its own physical chord and radius loss. -/
private theorem face_energy_lower (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (face : Fin disk.1.length) :
    let value := saved.2.2.1.1.val.primitive.value
    let origin := charts.site.val.center
    let next := (saved.2.1.val (nextFace disk face)).val
    let current := (saved.2.1.val face).val
    let corners := saved.2.2.2.val face
    show Prop from -(denseLipschitzBound value (retained.seed chart).domain *
        (coordinateLength (current - next) * coordinateLength (origin - next))) ≤
      AffineTriangle.primitiveTriangleEnergy (Polygon.energyPrimitivePoint (corners 0))
        (Polygon.energyPrimitivePoint (corners 1)) (Polygon.energyPrimitivePoint (corners 2)) := by
  intro value origin next current corners
  let nextIndex := nextFace disk face
  have read := face_readings saved face
  have nextRead : corners 1 = value.eval next - value.eval origin :=
    read.2.1.trans (saved.2.2.1.2.property nextIndex)
  have currentRead : corners 2 = value.eval current - value.eval origin :=
    read.2.2.trans (saved.2.2.1.2.property face)
  exact oriented_sample_energy_lower value (retained.seed chart).domain origin next current corners
    (retained.seed chart).center_inside (saved.2.1.val nextIndex).property (saved.2.1.val face).property
    read.1 nextRead currentRead

set_option cleanup.letToHave false in
/-- The original cached disk row has at least the negative of its physical rim loss. -/
public theorem signedEnergy_lower (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    -saved.signedEnergyLoss ≤ saved.signedEnergy := by
  let value := saved.2.2.1.1.val.primitive.value
  let slope := denseLipschitzBound value (retained.seed chart).domain
  let origin := charts.site.val.center
  let points := saved.2.1.val
  let weight (face : Fin disk.1.length) :=
    coordinateLength ((points face).val - (points (nextFace disk face)).val) *
      coordinateLength (origin - (points (nextFace disk face)).val)
  let loss := fun face => slope * weight face
  have lossRead : saved.signedEnergyLoss = sumFin loss := (Purelib.Algebra.FiniteSum.Fin.sumFin_mul_left _ _).symm
  exact ((congrArg Neg.neg lossRead).trans (sumFin_neg loss).symm).trans_le
    (sumFin_mono (fun face => -loss face) _ (face_energy_lower saved))

/-- The total coordinate length of the same observed consecutive chords on the native rim. -/
public def rimLength (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    Rational :=
  let points := saved.2.1.val
  sumFin (fun face => coordinateLength ((points face).val - (points (nextFace disk face)).val))

set_option cleanup.letToHave false in
/-- Read the installed rim length on the actual cyclic word of original sampled programs.

The stored disk face count only transports bounded indices. Each current
and successive point is the same retained rim observation at the same
paid stage, including the final return.
-/
public theorem rimLength_eq_samples (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    saved.rimLength = sumFin (fun position : Fin word.length =>
      let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
      coordinateLength ((rim position).val.sample observationStage - (rim next).val.sample observationStage)) := by
  let step (position : Fin word.length) := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
  let sample (position : Fin word.length) := (rim position).val.sample observationStage
  let length (position : Fin word.length) := coordinateLength (sample position - sample (step position))
  let points := saved.2.1.val
  have pointRead (face : Fin disk.1.length) : (points face).val = sample (Fin.cast disk.word_length face) := by
    have retainedPoint := congrArg Subtype.val (saved.2.1.property face)
    have program := congrArg (fun parameter : ChartParameter retained chart =>
      parameter.val.sample observationStage) (saved.1.property face)
    exact retainedPoint.trans (((saved.1.val face).read_eq observationStage).trans program)
  have lengthRead (face : Fin disk.1.length) :
      coordinateLength ((points face).val - (points (nextFace disk face)).val) =
        length (Fin.cast disk.word_length face) := by
    let position := Fin.cast disk.word_length face
    have nextRead : Fin.cast disk.word_length (nextFace disk face) = step position := Fin.ext rfl
    exact congrArg₂ (fun first last : Canonical => coordinateLength (first - last))
      (pointRead face) ((pointRead (nextFace disk face)).trans (congrArg sample nextRead))
  exact (sumFin_congr lengthRead).trans (sumFin_cast disk.word_length length)

/-- The observed movement of the original cyclic disk rim is nonnegative. -/
public theorem rimLength_nonnegative (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) :
    0 ≤ saved.rimLength :=
  Purelib.Algebra.FiniteSum.Rational.Order.weight_sum_nonnegative _ fun face =>
    coordinateLength_nonnegative ((saved.2.1.val face).val - (saved.2.1.val (nextFace disk face)).val)

set_option cleanup.letToHave false in
/-- A physical coordinate radius bounds the disk loss by that radius times its actual rim length.

Each radius comparison concerns one exact cached observation and the
original model center. Subdividing the native rim contributes its actual
chord lengths to this charge.
-/
public theorem signedEnergyLoss_le_of_radius
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage) (radius : Rational)
    (paid : ∀ position : Fin disk.1.length,
      let displacement := charts.site.val.center - (saved.2.1.val position).val
      Rat.Fraction.abs displacement.re + Rat.Fraction.abs displacement.im ≤ radius) :
    let slope := denseLipschitzBound saved.2.2.1.1.val.primitive.value (retained.seed chart).domain
    saved.signedEnergyLoss ≤ slope * saved.rimLength * radius := by
  intro slope
  let origin := charts.site.val.center
  let points := saved.2.1.val
  let chord (face : Fin disk.1.length) :=
    coordinateLength ((points face).val - (points (nextFace disk face)).val)
  let radial (face : Fin disk.1.length) := coordinateLength (origin - (points (nextFace disk face)).val)
  have bounded := sumFin_mono (fun face => chord face * radial face) (fun face => chord face * radius) fun face =>
    Arithmetic.mul_le_mul_of_nonneg_left_direct (paid (nextFace disk face))
      (coordinateLength_nonnegative ((points face).val - (points (nextFace disk face)).val))
  have actual := Arithmetic.mul_le_mul_of_nonneg_left_direct bounded
    (Purelib.Polynomial.Dense.Gaussian.Bounds.Box.denseLipschitzBound_pos
      saved.2.2.1.1.val.primitive.value (retained.seed chart).domain).le
  have lengthRead : sumFin (fun face => chord face * radius) = saved.rimLength * radius :=
    Purelib.Algebra.FiniteSum.Fin.sumFin_mul_right chord radius
  exact actual.trans_eq ((congrArg (fun length => slope * length) lengthRead).trans (by ring1))

end DiskRimPreparation
end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
