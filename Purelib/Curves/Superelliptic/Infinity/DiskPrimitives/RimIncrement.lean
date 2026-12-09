module

public import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Data.Rat.Geometric.QuarterRadius
public import Purelib.Polynomial.Dense.Gaussian.Bounds.Box
import Purelib.Curves.Superelliptic.Infinity.DiskPrimitives.Readback
public import Purelib.Data.Fin.Cyclic.Successor
import Purelib.Data.Vector.Basic
import Purelib.Data.Nat.Order
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # A finite endpoint error in the retained infinity disk primitive -/

namespace Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation

open Purelib.Approximation.Gaussian
open Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Equivalence (Comparison)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius)
open Purelib.Data
open Fin.Cyclic.Successor (cyclicSuccessor)
open Vector.Basic (vectorOfFn vectorOfFn_apply)
open Gaussian.Basic (Canonical)
open Gaussian.Norm.Basic (normSq)
open Rat.Fraction (Rational)
open Rat.Fraction.Order.Arithmetic
open Purelib.LinearAlgebra.Gaussian.Energy (GaussianVector)
open Purelib.Polynomial.Dense.Gaussian.Bounds.Box
open Purelib.Topology.Polygon.Stokes (OrientedEdge)
open Purelib.Topology.Surface.Boundary.BoundaryCaps (Disk)
open Purelib.Topology.Surface.Sewing.PrimitiveSewing (PrimitiveValues)
open BoundaryGrid.ComponentPoint (ChartParameter)

variable {sheets : Nat} {curve : Curve sheets} {prepared : RootProducts curve}
  {coefficients : GaussianVector curve.differentialDimension} {rows : curve.RowPolynomials coefficients}
  {start : Nat} {charts : ComponentCoordinates prepared}
  {original count : Nat} {component : Fin count} {word : List (OrientedEdge original)}

/-- Compare a paid left reading to a fixed observation of the same right program.

The right program's quarter tail pays the difference between the fixed
observation and the later common reading, independently of the left clock.
-/
private theorem sample_gap {left right : GeometricApproximation} {leftStart rightStart : Nat}
    {target : Rational} (paid : Comparison left.toApproximation right.toApproximation leftStart rightStart target)
    {finishStage : Nat} (later : paid.leftIndex ≤ finishStage) (observationStage : Nat) :
    normSq (left.sample finishStage - right.sample observationStage) ≤
      2 * (target + quarterRadius right.errorScale observationStage) := by
  let common := Nat.max observationStage paid.rightIndex
  have close : normSq (left.sample finishStage - right.sample common) < target :=
    paid.close later (Nat.Order.le_max_right observationStage paid.rightIndex)
  have tail := right.later_close (Nat.Order.le_max_left observationStage paid.rightIndex)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via
    (left.sample finishStage) (right.sample common) (right.sample observationStage)).trans
      (mul_le_mul_of_nonneg_left_direct (add_le_add_direct close.le tail) (by decide))

/-- Bound the error between a paid endpoint sample and the saved centered primitive value.

The two scalar readbacks attach the raw comparison to the saved observation
and to the same retained disk domain. The original comparison and both
programs keep their own indices and sample functions.
-/
private theorem endpoint_gap {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {faceCount : Nat} {faceCount_eq : faceCount = disk.1.length}
    {parameters : Data.Vector (ChartParameter retained chart) faceCount}
    {observationStage modelStage : Nat}
    (saved : retained.DiskPrimitives chart disk faceCount faceCount_eq parameters observationStage modelStage)
    (position : Fin faceCount) (left right : GeometricApproximation)
    {leftStart rightStart : Nat} {target : Rational}
    (paid : Comparison left.toApproximation right.toApproximation leftStart rightStart target)
    (finishStage : Nat) (later : paid.leftIndex ≤ finishStage)
    (inside : (retained.seed chart).domain.Contains (left.sample finishStage))
    (observed : (saved.1.val position).val = right.sample observationStage) :
    let value := saved.2.1.1.val.primitive.value
    normSq ((value.eval (left.sample finishStage) - value.eval charts.site.val.center) -
      saved.2.1.2.val position) ≤ denseLipschitzBound value (retained.seed chart).domain *
        (2 * (target + quarterRadius right.errorScale observationStage)) := by
  intro value
  let origin := value.eval charts.site.val.center
  let point := saved.1.val position
  have gap : normSq (left.sample finishStage - point.val) ≤
      2 * (target + quarterRadius right.errorScale observationStage) := by
    rw [observed]
    exact sample_gap paid later observationStage
  have read : saved.2.1.2.val position = value.eval point.val - origin := saved.2.1.2.property position
  have cancel (first last center : Canonical) : (first - center) - (last - center) = first - last := by
    ring1
  rw [read, cancel]
  exact (normSq_eval_sub_eval_le_denseLipschitzBound value inside point.property).trans
    (mul_le_mul_of_nonneg_left_direct gap (denseLipschitzBound_pos value (retained.seed chart).domain).le)

/-- Compare the cached opposing rim increment with the same primitive at its paid finish.

The disk rim side runs from corner 1 to corner 2. The comparison pays
the original cyclic successor at the fixed cached observation stage
against the current signed boundary program at the later finish stage.
The model remains the one stored for the complete disk.
-/
private theorem DiskPrimitives.rim_increment_gap {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {parameters : Data.Vector (ChartParameter retained chart) disk.1.length}
    {observationStage modelStage : Nat}
    (saved : retained.DiskPrimitives chart disk disk.1.length rfl parameters observationStage modelStage)
    (face : Fin disk.1.length) (left right : GeometricApproximation)
    {leftStart rightStart : Nat} {target : Rational}
    (paid : Comparison left.toApproximation right.toApproximation leftStart rightStart target)
    (finishStage : Nat) (later : paid.leftIndex ≤ finishStage)
    (inside : (retained.seed chart).domain.Contains (left.sample finishStage)) :
    let position := Fin.cast disk.word_length face
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    let nextFace := Fin.cast disk.word_length.symm next
    (observed : (saved.1.val nextFace).val = right.sample observationStage) →
    let value := saved.2.1.1.val.primitive.value
    let corners := saved.2.2.val face
    normSq ((corners 2 - corners 1) - (value.eval (saved.1.val face).val - value.eval (left.sample finishStage))) ≤
      denseLipschitzBound value (retained.seed chart).domain *
        (2 * (target + quarterRadius right.errorScale observationStage)) := by
  intro position next nextFace observed value corners
  let reading := fun index : Fin word.length => saved.2.1.2.val (Fin.cast disk.word_length.symm index)
  let rim := vectorOfFn reading
  have read : corners = disk.cornerValues rim face := saved.face_eq_cornerValues face
  have law := disk.cornerValues_rim rim face
  have first : corners 1 = saved.2.1.2.val nextFace :=
    (congrArg (fun values : PrimitiveValues 3 => values 1) read).trans
      (law.1.trans (vectorOfFn_apply reading next))
  have startCast : Fin.cast disk.word_length.symm position = face := Fin.ext rfl
  have last : corners 2 = saved.2.1.2.val face :=
    (congrArg (fun values : PrimitiveValues 3 => values 2) read).trans
      (law.2.trans ((vectorOfFn_apply reading position).trans
        (congrArg (fun index => saved.2.1.2.val index) startCast)))
  have cancel (entry finish center nextValue : Canonical) :
      ((entry - center) - nextValue) - (entry - finish) = (finish - center) - nextValue := by
    ring1
  rw [first, last, saved.2.1.2.property face, cancel]
  exact endpoint_gap saved nextFace left right paid finishStage later inside observed

/-- Compare a saved signed rim increment with a later finish in the same chart.

The retained endpoint bank reads the exact cyclic successor at its
original observation stage. The raw comparison is used with scalar
identities of both original samples.
-/
public theorem DiskRimPreparation.rim_increment_gap {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (position : Fin word.length) (finish : ChartParameter retained chart)
    {left right : GeometricApproximation} {leftStart rightStart : Nat} {target : Rational}
    (paid : Comparison left.toApproximation right.toApproximation leftStart rightStart target)
    (finishStage : Nat) (later : paid.leftIndex ≤ finishStage)
    (finishRead : finish.val.sample finishStage = left.sample finishStage) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    (startRead : (rim next).val.sample observationStage = right.sample observationStage) →
    let face := Fin.cast disk.word_length.symm position
    let value := saved.2.2.1.1.val.primitive.value
    let corners := saved.2.2.2.val face
    normSq ((corners 2 - corners 1) - (value.eval (saved.2.1.val face).val - value.eval (left.sample finishStage))) ≤
      denseLipschitzBound value (retained.seed chart).domain *
        (2 * (target + quarterRadius right.errorScale observationStage)) := by
  intro next startRead face value corners
  let nextFace := Fin.cast disk.word_length.symm next
  have nextRead : Fin.cast disk.word_length nextFace = next := Fin.ext rfl
  have observed : (saved.2.1.val nextFace).val = right.sample observationStage :=
    (saved.point_sample_eq nextFace).trans
      ((congrArg (fun index => (rim index).val.sample observationStage) nextRead).trans startRead)
  have inside : (retained.seed chart).domain.Contains (left.sample finishStage) :=
    finishRead ▸ finish.property finishStage
  exact saved.2.rim_increment_gap face left right paid finishStage later inside observed

set_option cleanup.letToHave false in
/-- Compare the cached directed rim increment with both new endpoint readings of the same primitive.

Both named comparisons use the actual stored rim programs at the
original position and its cyclic successor. Their right observation
remains the disk's saved stage. The new programs use one explicit
common stage, and their two primitive errors are charged separately.
-/
public theorem DiskRimPreparation.rim_increment_gap_endpoints {retained : ReciprocalPreparation charts rows start}
    {chart : Fin prepared.components.components.length} {disk : Disk component word}
    {rim : Fin word.length → ChartParameter retained chart} {observationStage modelStage : Nat}
    (saved : retained.DiskRimPreparation chart disk rim observationStage modelStage)
    (position : Fin word.length) (first finish : ChartParameter retained chart)
    {firstStart oldFirstStart finishStart oldFinishStart : Nat} {firstTarget finishTarget : Rational}
    (firstPaid : Comparison first.val.toApproximation (rim position).val.toApproximation
      firstStart oldFirstStart firstTarget)
    (sampleStage : Nat) (firstLater : firstPaid.leftIndex ≤ sampleStage) :
    let next := cyclicSuccessor ((Nat.zero_le position.val).trans_lt position.isLt) position
    (finishPaid : Comparison finish.val.toApproximation (rim next).val.toApproximation
      finishStart oldFinishStart finishTarget) →
    (finishLater : finishPaid.leftIndex ≤ sampleStage) →
    let face := Fin.cast disk.word_length.symm position
    let value := saved.2.2.1.1.val.primitive.value
    let corners := saved.2.2.2.val face
    let lipschitz := denseLipschitzBound value (retained.seed chart).domain
    let finishError := lipschitz * (2 * (finishTarget + quarterRadius (rim next).val.errorScale observationStage))
    let firstError := lipschitz * (2 * (firstTarget + quarterRadius (rim position).val.errorScale observationStage))
    normSq ((corners 2 - corners 1) -
      (value.eval (first.val.sample sampleStage) - value.eval (finish.val.sample sampleStage))) ≤
        2 * (finishError + firstError) := by
  intro next finishPaid finishLater face value corners lipschitz finishError firstError
  let observed := saved.2.1.val face
  let firstSample := first.val.sample sampleStage
  let finishSample := finish.val.sample sampleStage
  let cached := corners 2 - corners 1
  let withOldFirst := value.eval observed.val - value.eval finishSample
  let withNewFirst := value.eval firstSample - value.eval finishSample
  have finishGap : normSq (cached - withOldFirst) ≤ finishError :=
    saved.rim_increment_gap position finish finishPaid sampleStage finishLater rfl rfl
  have originalRead : observed.val = (rim position).val.sample observationStage :=
    (saved.point_sample_eq face).trans
      (congrArg (fun index => (rim index).val.sample observationStage) (Fin.ext rfl))
  have firstGap :
      normSq (firstSample - observed.val) ≤ 2 * (firstTarget + quarterRadius (rim position).val.errorScale
        observationStage) :=
    (congrArg (fun sample => normSq (firstSample - sample)) originalRead).trans_le
      (sample_gap firstPaid firstLater observationStage)
  have primitiveGap : normSq (value.eval firstSample - value.eval observed.val) ≤ firstError :=
    (normSq_eval_sub_eval_le_denseLipschitzBound value (first.property sampleStage) observed.property).trans
      (mul_le_mul_of_nonneg_left_direct firstGap (denseLipschitzBound_pos value (retained.seed chart).domain).le)
  have startRead : withOldFirst - withNewFirst = value.eval observed.val - value.eval firstSample := by
    unfold withOldFirst withNewFirst
    ring1
  have startGap : normSq (withOldFirst - withNewFirst) ≤ firstError :=
    (congrArg normSq startRead).trans_le
      ((Gaussian.Norm.Bounds.normSq_sub_symm _ _).trans_le primitiveGap)
  exact (Gaussian.Norm.Bounds.normSq_sub_le_via cached withOldFirst withNewFirst).trans
    (mul_le_mul_of_nonneg_left_direct (add_le_add_direct finishGap startGap) (by decide))

end Purelib.Curves.Superelliptic.Charts.Infinity.RootProducts.ComponentCoordinates.ReciprocalPreparation
