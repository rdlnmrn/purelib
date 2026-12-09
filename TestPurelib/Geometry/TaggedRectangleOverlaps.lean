module

import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Comparison
import Purelib.Approximation.Gaussian.Equivalence.Observation
import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Reference.ClippedCurvature
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Geometry.Triangles.ClippedTriangle.Planar.RectangleTarget
import Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation
import Purelib.Tactic.Ring
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation
import Purelib.Data.List.Membership
import Purelib.Data.List.Permutation

namespace TestPurelib.Geometry.TaggedRectangleOverlaps

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data
open Purelib.Data.List.Membership
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Tagged)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Algebra.FiniteSum.Fin (sumFin sumFin_succ)
open Purelib.Geometry.Rectangle.Partition.PreparedBoxTriangulation (upperTriangle lowerTriangle)
open Purelib.Geometry.Triangles.ClippedTriangle.Planar
open Purelib.Integration.Partition (Interval)
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)

/-- A covering physical rectangle with its original rational bounds. -/
private def parent : Box := ⟨-1, 1, 0, 1, by decide +kernel, by decide +kernel⟩

/-- The original source cut lies inside the parent. -/
private theorem sourceCutInside : parent.yLower ≤ (1 / 2 : Rational) ∧ (1 / 2 : Rational) ≤ parent.yUpper :=
  by decide +kernel

/-- The original target cut lies inside the parent. -/
private theorem targetCutInside : parent.xLower ≤ (0 : Rational) ∧ (0 : Rational) ≤ parent.xUpper :=
  by decide +kernel

/-- The source readings come from the two original tagged horizontal leaves. -/
private def sourceMesh : Mesh parent :=
  .horizontal (1 / 2) sourceCutInside (.leaf ⟨⟨-1, 0⟩, by decide +kernel⟩)
    (.leaf ⟨⟨1, 1⟩, by decide +kernel⟩)

/-- The independently retained target uses its original tagged vertical leaves. -/
private def targetMesh : Mesh parent :=
  .vertical 0 targetCutInside (.leaf ⟨⟨0, 0⟩, by decide +kernel⟩)
    (.leaf ⟨⟨1, 1⟩, by decide +kernel⟩)

/-- The exact source evaluation at its original tags. -/
private def sourceDensity (point : Canonical) : Rational := point.re + 2

/-- The distinct target evaluation at its own original tags. -/
private def targetDensity (point : Canonical) : Rational := point.im + point.re

/-- The first retained oriented physical face of the source. -/
private def firstFace : CoordinateTriangle := upperTriangle parent

/-- The original second oriented face of the source rectangle. -/
private def lastFace : CoordinateTriangle := lowerTriangle parent

/-- Preserve both original source samples and their ordered actual physical faces. -/
private def sources := (sourceMesh.samples sourceDensity).zip [firstFace, lastFace]

/-- Retain the original target sample list and its original boxes and tags. -/
private def targets := targetMesh.samples targetDensity

/-- The original source sample supplies its cached tag reading. -/
private def sourceReading (sample : Mesh.Sample sourceDensity × CoordinateTriangle) : Rational :=
  sample.1.value

/-- Retrieve the original ordered face word of a source occurrence. -/
private def faces (sample : Mesh.Sample sourceDensity × CoordinateTriangle) : List CoordinateTriangle :=
  [sample.2]

/-- The target columns retain the original ordered target intervals. -/
private def columns := Interval.intervalsBetween parent.xLower parent.xUpper [0]

/-- The target row retains the original vertical interval. -/
private def rows := Interval.intervalsBetween parent.yLower parent.yUpper []

/-- The original target column intervals are ordered. -/
private theorem columnsOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish := by
  intro interval member
  change interval ∈ [⟨-1, 0⟩, ⟨0, 1⟩] at member
  rcases mem_cons.mp member with same | member
  · cases same; decide +kernel
  · cases mem_singleton.mp member; decide +kernel

/-- The original target row interval is ordered. -/
private theorem rowsOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish := by
  intro interval member
  change interval ∈ [⟨0, 1⟩] at member
  cases mem_singleton.mp member
  decide +kernel

/-- The original target boxes supply the exact column and row cut words. -/
private theorem targetWords :
    targets.map (fun target => boxCuts target.box) = gridCutWords columns rows := (rfl)

/-- The covering physical parent contains every original source vertex. -/
private theorem sourceCovered (i : Fin sources.length) :
    ∀ face ∈ faces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) i
  · intro face member
    change face ∈ [firstFace] at member
    cases mem_singleton.mp member
    decide +kernel
  · intro face member
    change face ∈ [lastFace] at member
    cases mem_singleton.mp member
    decide +kernel

/-- Store the actual continued clipping at each original source and target occurrence. -/
private def bank : Overlaps sources targets faces Mesh.Sample.box :=
  Overlaps.build sources targets faces Mesh.Sample.box

/-- The named target box and original face read their literal stored overlap weight. -/
private theorem same_cell (i : Fin sources.length) (j : Fin targets.length) :
    bank.weight i j = cellArea (targets[j.val]'j.isLt).box (sources[i.val]'i.isLt).2 :=
  bank.weight_singleton i j (sources[i.val]'i.isLt).2 rfl

/-- The target sample retains a proper original box inside the source rectangle. -/
private theorem targetGeometry (j : Fin targets.length) :
    (targets[j.val]'j.isLt).box.Proper ∧ (targets[j.val]'j.isLt).box.Refines parent := by
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) j
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩
  · exact ⟨⟨by decide +kernel, by decide +kernel⟩,
      ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel⟩⟩

/-- Both actual source clips cover the independently retained target box with original signed area. -/
private theorem targetMarginal (j : Fin targets.length) :
    sumFin (fun i : Fin sources.length => bank.weight i j) = (targets[j.val]'j.isLt).weight := by
  let target := targets[j.val]'j.isLt
  have proper : parent.Proper := ⟨by decide +kernel, by decide +kernel⟩
  have occupied := RectangleTarget.cellArea_sum parent target.box proper (targetGeometry j).1 (targetGeometry j).2
  let firstIndex : Fin sources.length := (0 : Fin 2)
  let lastIndex : Fin sources.length := (1 : Fin 2)
  have first := same_cell firstIndex j
  have last := same_cell lastIndex j
  calc
    _ = bank.weight firstIndex j + bank.weight lastIndex j := by
      change sumFin (fun i : Fin 2 => bank.weight i j) = _
      rewrite [sumFin_succ (n := 1) (fun i : Fin 2 => bank.weight i j),
        sumFin_succ (n := 0) (fun i : Fin 1 => bank.weight i.succ j)]
      change bank.weight firstIndex j + (bank.weight lastIndex j + 0) = _
      ring1
    _ = cellArea target.box (upperTriangle parent) + cellArea target.box (lowerTriangle parent) :=
      congrArg₂ (· + ·) first last
    _ = Purelib.Geometry.Rational.Box.Content.boxContent target.box := occupied
    _ = _ := target.weight_eq.symm

/-- One actual stored overlap bank pays the independent original source and target tag readings. -/
private theorem rectangle_readings_sq_le :
    (sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (faces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt)) -
      sumFin (fun j : Fin targets.length => (targets[j.val]'j.isLt).weight * (targets[j.val]'j.isLt).value)) ^ 2 ≤
      sumFin (fun i : Fin sources.length => absoluteAreaSum (faces (sources[i.val]'i.isLt))) *
        sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
          Rat.Fraction.abs (bank.weight i j) *
            (sourceReading (sources[i.val]'i.isLt) - (targets[j.val]'j.isLt).value) ^ 2)) :=
  bank.source_target_sq_le parent (Interval.intervalsBetween_chain _ _ [0])
    (Interval.intervalsBetween_chain _ _ []) columnsOrdered rowsOrdered targetWords sourceCovered
    Mesh.Sample.weight targetMarginal sourceReading Mesh.Sample.value

section OriginalFace

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Data.Gaussian
open Purelib.Data.Vector (DependentVector)
open Purelib.Geometry.Surfaces.Triangulation.Atlas.Source
open Faces

/-- The independent target value retains the weights and tags of the exact original rectangles. -/
private def targetTotal : Rational :=
  sumFin (fun j : Fin targets.length => (targets[j.val]'j.isLt).weight * (targets[j.val]'j.isLt).value)

/-- The source reading retains both original oriented triangles and source values. -/
private def sourceTotal : Rational :=
  sumFin (fun i : Fin sources.length =>
    CoordinateFan.areaSum (faces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt))

/-- The original face observation and proved rectangle target margin pay a common-period comparison. -/
private theorem clipped_rectangle_in_period {count : Nat} {parameters : Fin count → Rational}
    (atlas : (face : Fin count) → FaceInputs (parameters face))
    (views : ∀ face, (atlas face).ChartArea) (areas : ChartSources atlas views)
    (face : Fin count) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord atlas).length =>
      ((atlas (areaOccurrence atlas index).1).areaPrograms.get
        (areaOccurrence atlas index).2).output.name.process.State))
    (retained : {value : _ // value = chartTotal atlas views target positive states})
    (quotient : Quotient (atlas face).curvatureHead (atlas face).periodView.1)
    (affineError : Rational)
    (affinePaid :
      let budget := Sum.occurrenceTarget target (areaWord atlas)
      let rows := faceChartRows atlas views face budget retained.val.1
      Norm.Basic.normSq ((faceChartTotals atlas views face budget rows).2 - ⟨sourceTotal, 0⟩) ≤ affineError) :
    let source := Equivalence.Observation.Request.buildObserved (atlas face).area.area target positive
    let period := Equivalence.Observation.Request.buildObserved quotient.prepared.denominator target positive
    let observed := (atlas face).observeCurvature quotient source.2.val period.2.val
    let budget := Sum.occurrenceTarget target (areaWord atlas)
    let payment := faceChartCompareOfTotal atlas views face target positive states retained source.1.reading.state
      source.2.val.ball source.2.val.ballEq target positive
    let witnessBound := 2 * (source.2.val.ball.radiusSq +
      2 * (payment.bound + (atlas face).cellWord.length * ((atlas face).cellWord.length * budget)))
    let mass := sumFin (fun i : Fin sources.length => absoluteAreaSum (faces (sources[i.val]'i.isLt)))
    let energy := sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
      Rat.Fraction.abs (bank.weight i j) *
        (sourceReading (sources[i.val]'i.isLt) - (targets[j.val]'j.isLt).value) ^ 2))
    Norm.Basic.normSq (observed.2.val.witness.val - -(⟨targetTotal, 0⟩ : Canonical) / period.2.val.witness.val) ≤
      2 * (2 * (witnessBound + affineError) + mass * energy) / quotient.prepared.apart.certificate.lowerSq := by
  let source := Equivalence.Observation.Request.buildObserved (atlas face).area.area target positive
  let period := Equivalence.Observation.Request.buildObserved quotient.prepared.denominator target positive
  let budget := Sum.occurrenceTarget target (areaWord atlas)
  let rows := faceChartRows atlas views face budget retained.val.1
  let totals := faceChartTotals atlas views face budget rows
  have witness := faceChartCompareOfTotal_witness_paid atlas views areas face target positive states
    retained source.2.val target positive
  have chart := (Norm.Bounds.normSq_sub_le_via source.2.val.witness.val totals.2
    (⟨sourceTotal, 0⟩ : Canonical)).trans
    (Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Rat.Fraction.Order.Arithmetic.add_le_add_direct witness affinePaid) (by decide))
  exact (atlas face).observeCurvature_clipped_le quotient source.2.val period.2.val bank parent
    (Interval.intervalsBetween_chain _ _ [0]) (Interval.intervalsBetween_chain _ _ []) columnsOrdered rowsOrdered
    targetWords sourceCovered Mesh.Sample.weight targetMarginal sourceReading Mesh.Sample.value _ chart

end OriginalFace

/-- A reference region retaining the part of the original target tree with nonpositive tag abscissa. -/
private def retainedWeight (sample : Mesh.Sample targetDensity) : Rational :=
  if sample.tag.point.re ≤ 0 then sample.weight else 0

/-- Only the omitted original right half requires a positive marginal error. -/
private def areaError (index : Fin targets.length) : Rational :=
  if index.val = 0 then 0 else 1

/-- Each discrepancy has a finite payment from its same original target box. -/
private theorem retainedWeight_paid (index : Fin targets.length) :
    Rat.Fraction.abs
      (sumFin (fun i : Fin sources.length => bank.weight i index) -
        retainedWeight (targets[index.val]'index.isLt)) ≤ areaError index := by
  rewrite [targetMarginal]
  refine Fin.cases ?_ (Fin.cases ?_ (fun impossible => nomatch impossible)) index
  · decide +kernel
  · decide +kernel

/-- The weighted overlap comparison retains a nonzero target marginal error on the original right half. -/
private theorem trimmed_readings_sq_le :
    (sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (faces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt)) -
      sumFin (fun j : Fin targets.length =>
        retainedWeight (targets[j.val]'j.isLt) * (targets[j.val]'j.isLt).value)) ^ 2 ≤
      2 * (sumFin (fun i : Fin sources.length => absoluteAreaSum (faces (sources[i.val]'i.isLt))) *
        sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
          Rat.Fraction.abs (bank.weight i j) *
            (sourceReading (sources[i.val]'i.isLt) - (targets[j.val]'j.isLt).value) ^ 2)) +
        sumFin areaError * sumFin (fun j : Fin targets.length =>
          areaError j * (targets[j.val]'j.isLt).value ^ 2)) :=
  bank.source_target_sq_le_of_marginal_error parent (Interval.intervalsBetween_chain _ _ [0])
    (Interval.intervalsBetween_chain _ _ []) columnsOrdered rowsOrdered
    (targetWords ▸ Purelib.Data.List.Permutation.refl _) sourceCovered
    retainedWeight sourceReading Mesh.Sample.value areaError retainedWeight_paid

end TestPurelib.Geometry.TaggedRectangleOverlaps
