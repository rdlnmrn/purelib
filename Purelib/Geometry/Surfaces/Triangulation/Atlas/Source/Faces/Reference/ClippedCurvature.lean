module

public import Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces.Area
public import Purelib.Geometry.Triangles.ClippedTriangle.Fan.Overlap.Comparison
public import Purelib.Approximation.Gaussian.Division.Prepared.Quotient.Observation
import Purelib.Approximation.Gaussian.Process.Observation.Operations
import Purelib.Approximation.Gaussian.Name.Coherent.Arithmetic
import Purelib.Approximation.Gaussian.Coherent.Additive.Sum.Observation
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Data.Gaussian.Norm.Bounds
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Independent clipped readings in an original face's period units -/

public section

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.FaceInputs

open Purelib.Approximation.Gaussian
open Purelib.Approximation.Gaussian.Division.Prepared (Quotient)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Data.Gaussian
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Polygons.SignedArea
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Triangles.ClippedTriangle.Fan
open Purelib.Topology.Mesh.CoordinateTriangulation (CoordinateTriangle)
open Purelib.Integration.Partition (Interval)
open Purelib.Algebra.FiniteSum.Fin (sumFin)

variable {parameter : Rational}

/-- Transport an actual cached observation along a literal original head identity. -/
private theorem witness_transport {first last : CoherentNamed} (same : first = last)
    (saved : (state : first.name.process.State) × Process.Observation first.name.process state) :
    let transported : (state : last.name.process.State) × Process.Observation last.name.process state :=
      same ▸ saved
    transported.2.witness.val = saved.2.witness.val := by
  cases same
  rfl

/-- Observe the original curvature quotient by negating the same retained original signed area observation.

The actual face area word provides the signed numerator. The supplied
retained prepared period is used with its original denominator observation.
-/
def observeCurvature (input : FaceInputs parameter)
    (quotient : Quotient input.curvatureHead input.periodView.1)
    {areaState : input.area.area.name.process.State}
    (area : Process.Observation input.area.area.name.process areaState)
    {periodState : quotient.prepared.denominator.name.process.State}
    (period : Process.Observation quotient.prepared.denominator.name.process periodState) :
    (state : quotient.output.name.process.State) ×
      {saved : Process.Observation quotient.output.name.process state //
        saved.witness.val = -area.witness.val / period.witness.val} := by
  let signed : (state : input.curvatureHead.name.process.State) ×
      Process.Observation input.curvatureHead.name.process state :=
    input.curvature_area.symm ▸ ⟨areaState, area.neg⟩
  let saved := quotient.observe signed.2 period
  have value : signed.2.witness.val = -area.witness.val :=
    witness_transport input.curvature_area.symm ⟨areaState, area.neg⟩
  exact ⟨saved.1, ⟨saved.2.val, saved.2.property.trans
    (congrArg (fun number => number / period.witness.val) value)⟩⟩

/-- Transport between original named processes preserves the actual saved ball radius. -/
private theorem radius_transport {first last : CoherentNamed} (same : first = last)
    (saved : (state : first.name.process.State) × Process.Observation first.name.process state) :
    let transported : (state : last.name.process.State) × Process.Observation last.name.process state :=
      same ▸ saved
    transported.2.ball.radiusSq = saved.2.ball.radiusSq := by
  cases same
  rfl

/-- The original area and period observations pay the same prepared curvature quotient radius.

Negating the original area preserves its actual cached radius. The retained
prepared denominator then pays the ordinary quotient allowance with those
same two original state observations.
-/
theorem observeCurvature_radius_lt (input : FaceInputs parameter)
    (quotient : Quotient input.curvatureHead input.periodView.1)
    {areaState : input.area.area.name.process.State}
    (area : Process.Observation input.area.area.name.process areaState)
    {periodState : quotient.prepared.denominator.name.process.State}
    (period : Process.Observation quotient.prepared.denominator.name.process periodState)
    {target : Rational} (positive : 0 < target)
    (areaPaid : area.ball.radiusSq < quotient.observationInputTarget target)
    (periodPaid : period.ball.radiusSq < quotient.observationInputTarget target) :
    (input.observeCurvature quotient area period).2.val.ball.radiusSq < target := by
  let signed : (state : input.curvatureHead.name.process.State) ×
      Process.Observation input.curvatureHead.name.process state :=
    input.curvature_area.symm ▸ ⟨areaState, area.neg⟩
  have same : signed.2.ball.radiusSq = area.ball.radiusSq :=
    radius_transport input.curvature_area.symm ⟨areaState, area.neg⟩
  exact quotient.observe_radius_lt signed.2 period positive (same.trans_lt areaPaid) periodPaid

/-- The original normalized curvature witness compares with the independent signed clipped target reading.

The source payment relates the original area-programme witness to the
actual source fan quadrature using its retained tags. The stored overlap
matrix and independently proved target margin supply a distinct transfer
payment. Both contributions use the same actual prepared period witness.
-/
theorem observeCurvature_clipped_le (input : FaceInputs parameter)
    (quotient : Quotient input.curvatureHead input.periodView.1)
    {areaState : input.area.area.name.process.State}
    (area : Process.Observation input.area.area.name.process areaState)
    {periodState : quotient.prepared.denominator.name.process.State}
    (period : Process.Observation quotient.prepared.denominator.name.process periodState)
    {Source Target : Type} {sources : List Source} {targets : List Target}
    {sourceFaces : Source → List CoordinateTriangle} {targetBox : Target → Box}
    (overlaps : Overlaps sources targets sourceFaces targetBox)
    (parent : Box) {columns rows : List Interval}
    (xChain : Interval.Chain parent.xLower parent.xUpper columns)
    (yChain : Interval.Chain parent.yLower parent.yUpper rows)
    (xOrdered : ∀ interval ∈ columns, interval.start ≤ interval.finish)
    (yOrdered : ∀ interval ∈ rows, interval.start ≤ interval.finish)
    (words : targets.map (fun target => boxCuts (targetBox target)) = gridCutWords columns rows)
    (covered : ∀ i : Fin sources.length, ∀ face ∈ sourceFaces (sources[i.val]'i.isLt),
      parent.Contains face.first ∧ parent.Contains face.second ∧ parent.Contains face.third)
    (targetArea : Target → Rational)
    (targetMarginal : ∀ j : Fin targets.length,
      sumFin (fun i : Fin sources.length => overlaps.weight i j) = targetArea (targets[j.val]'j.isLt))
    (sourceReading : Source → Rational) (targetReading : Target → Rational)
    (sourceBudget : Rational)
    (sourcePaid : Norm.Basic.normSq (area.witness.val -
      (⟨sumFin (fun i : Fin sources.length =>
        CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt)), 0⟩ :
        Canonical)) ≤ sourceBudget) :
    let target := sumFin (fun j : Fin targets.length => targetArea (targets[j.val]'j.isLt) *
      targetReading (targets[j.val]'j.isLt))
    let mass := sumFin (fun i : Fin sources.length => absoluteAreaSum (sourceFaces (sources[i.val]'i.isLt)))
    let energy := sumFin (fun i : Fin sources.length => sumFin (fun j : Fin targets.length =>
      Purelib.Data.Rat.Fraction.abs (overlaps.weight i j) *
        (sourceReading (sources[i.val]'i.isLt) - targetReading (targets[j.val]'j.isLt)) ^ 2))
    let observed := input.observeCurvature quotient area period
    Norm.Basic.normSq (observed.2.val.witness.val - -(⟨target, 0⟩ : Canonical) / period.witness.val) ≤
      2 * (sourceBudget + mass * energy) / quotient.prepared.apart.certificate.lowerSq := by
  let first := sumFin (fun i : Fin sources.length =>
    CoordinateFan.areaSum (sourceFaces (sources[i.val]'i.isLt)) * sourceReading (sources[i.val]'i.isLt))
  let last := sumFin (fun j : Fin targets.length => targetArea (targets[j.val]'j.isLt) *
    targetReading (targets[j.val]'j.isLt))
  let initial : Canonical := ⟨first, 0⟩
  let terminal : Canonical := ⟨last, 0⟩
  let observed := input.observeCurvature quotient area period
  change Norm.Basic.normSq (observed.2.val.witness.val - -terminal / period.witness.val) ≤ _
  rw [observed.2.property]
  apply quotient.observed_numerator_bound period
  have sign : -area.witness.val - -terminal = -(area.witness.val - terminal) := by
    let source := area.witness.val
    change -source - -terminal = -(source - terminal)
    ring1
  rw [sign, Norm.Basic.normSq_neg]
  have clip := overlaps.source_target_sq_le parent xChain yChain xOrdered yOrdered words covered
    targetArea targetMarginal sourceReading targetReading
  have real : Norm.Basic.normSq (initial - terminal) = (first - last) ^ 2 := by
    change (first - last) ^ 2 + ((0 : Rational) - 0) ^ 2 = _
    ring1
  exact (Norm.Bounds.normSq_sub_le_via area.witness.val initial terminal).trans
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct sourcePaid (real.trans_le clip)) (by decide))

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.FaceInputs

namespace Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces

open Purelib.Approximation.Gaussian (Process)
open Purelib.Approximation.Gaussian.Coherent.Additive
open Purelib.Data.Gaussian
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Vector (DependentVector)

variable {faceCount : Nat} {parameters : Fin faceCount → Rational}

/-- The original face chart payment also bounds the witness in the same retained area ball.

The source calculation consumes the existing original atlas tagged observations
and the saved whole-state comparison. Its measured bound includes the actual
witness's distance to the same original area-ball centre.
-/
theorem faceChartCompareOfTotal_witness_paid
    (faces : (face : Fin faceCount) → FaceInputs (parameters face))
    (views : ∀ face, (faces face).ChartArea) (areas : ChartSources faces views)
    (face : Fin faceCount) (target : Rational) (positive : 0 < target)
    (states : DependentVector (fun index : Fin (areaWord faces).length =>
      ((faces (areaOccurrence faces index).1).areaPrograms.get
        (areaOccurrence faces index).2).output.name.process.State))
    (retained : {value : _ // value = chartTotal faces views target positive states})
    {state : (faces face).area.area.name.process.State}
    (observed : Process.Observation (faces face).area.area.name.process state)
    (semanticTarget : Rational) (semanticPositive : 0 < semanticTarget) :
    let budget := Sum.occurrenceTarget target (areaWord faces)
    let rows := faceChartRows faces views face budget retained.val.1
    let payment := faceChartCompareOfTotal faces views face target positive states retained state
      observed.ball observed.ballEq semanticTarget semanticPositive
    let totals := faceChartTotals faces views face budget rows
    Norm.Basic.normSq (observed.witness.val - totals.2) ≤
      2 * (observed.ball.radiusSq +
        2 * (payment.bound + (faces face).cellWord.length * ((faces face).cellWord.length * budget))) := by
  let input := faces face
  let budget := Sum.occurrenceTarget target (areaWord faces)
  let rows := faceChartRows faces views face budget retained.val.1
  let totals := faceChartTotals faces views face budget rows
  have witness : observed.ball.Contains observed.witness.val :=
    observed.ballEq.symm ▸ input.area.area.name.process.possible_inside observed.witness.property
  change Norm.Basic.normSq (observed.witness.val - observed.ball.center) ≤ observed.ball.radiusSq at witness
  have centre := faceChartCompareOfTotal_paid faces views areas face target positive states retained state
    observed.ball observed.ballEq semanticTarget semanticPositive
  exact (Norm.Bounds.normSq_sub_le_via observed.witness.val observed.ball.center totals.2).trans
    (Purelib.Data.Rat.Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct
      (Purelib.Data.Rat.Fraction.Order.Arithmetic.add_le_add_direct witness centre) (by decide))

end Purelib.Geometry.Surfaces.Triangulation.Atlas.Source.Faces
