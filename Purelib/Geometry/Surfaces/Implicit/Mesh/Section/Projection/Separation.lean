module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift
public import Purelib.Geometry.Surfaces.Implicit.Segment
import Purelib.Data.Fin.Check
import Purelib.Data.Nat.Order
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Surfaces.Implicit.Mesh.Transition.Resolution
import Purelib.Tactic.Ring

/-! # Separation of original implicit face lifts by their retained observations -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift

open Purelib.Data.Rat
open Bounds.Abs (abs_pos_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (ObservationComparison)
open Transition (ReturnBudget projectionRateCap)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {first last : Fin prepared.flat.faceCount}
  {firstWeights lastWeights : Fin 3 → Rational}
  {source : FaceLift prepared first firstWeights} {target : FaceLift prepared last lastWeights}

/-- The two actual lifted samples control the original linear coordinate gap.

Both samples are admitted by the original mesh. The source residual and
the ambient gap pay the original ordered segment comparison, including
any original tetrahedra crossed before reaching the target sample.
-/
private theorem projectedGap_le {saved : SecantRanges equation box} {accuracy : Rational}
    (budget : ReturnBudget prepared prepared saved (accuracy / projectionRateCap prepared))
    {firstDepth lastDepth : Nat} (start : source.CrossingSample firstDepth) (finish : target.CrossingSample lastDepth)
    (small : ratAbs start.bracket.lowerValue ≤ budget.residual)
    (targetSmall : ratAbs finish.bracket.lowerValue < prepared.clearance.margin)
    (close : ∀ axis, ratAbs (finish.point axis - start.point axis) ≤ budget.gap) (axis : Fin 3) :
    ratAbs (spatialCoordinate (prepared.linearPosition first firstWeights) axis -
      spatialCoordinate (prepared.linearPosition last lastWeights) axis) ≤ accuracy := by
  have sourceSmall : ratAbs start.bracket.lowerValue < prepared.clearance.margin :=
    (small.trans budget.target_paid).trans_lt (Field.half_lt_self prepared.clearance.positive)
  let a := prepared.locateNearFace start.point start.inside (start.value_eq ▸ sourceSmall)
  let b := prepared.locateNearFace finish.point finish.inside (finish.value_eq ▸ targetSmall)
  let residual := saved.segmentResidual start.inside finish.inside ⟨start.bracket.lowerValue, start.value_eq⟩
  have halfPaid : residual.bound ≤ prepared.clearance.margin / 2 :=
    residual.bound_eq.trans_le (budget.segmentAllowance_le _ _ _ small close)
  have covered := halfPaid.trans_lt (Field.half_lt_self prepared.clearance.positive)
  let comparison := ObservationComparison.ofResidual prepared.sectionsReady prepared.proper prepared.clearance
    prepared.checkedFaces a.original b.original residual covered
  have sameResidual := ObservationComparison.ofResidual_residual prepared.sectionsReady prepared.proper
    prepared.clearance prepared.checkedFaces a.original b.original residual covered
  have paid := budget.projectedCoordinateGap_le a b comparison
    ((congrArg SecantRanges.SegmentResidual.bound sameResidual).trans_le halfPaid) close axis
  have firstPosition : prepared.linearPosition a.index a.coordinates.val = prepared.linearPosition first firstWeights :=
    start.locateNearFace_linearPosition sourceSmall
  have lastPosition : prepared.linearPosition b.index b.coordinates.val = prepared.linearPosition last lastWeights :=
    finish.locateNearFace_linearPosition targetSmall
  rwa [firstPosition, lastPosition] at paid

/-- Distinct original linear positions force a positive separation of all sufficiently deep lifted observations.

Any displayed nonzero difference of the original physical linear
coordinates computes one common positive ambient gap and two finite
bracket-depth floors. The statement works for nonrational crossings
and across actual seams of the same checked preparation.
-/
public def sampleSeparation (source : FaceLift prepared first firstWeights)
    (target : FaceLift prepared last lastWeights) (saved : SecantRanges equation box) (axis : Fin 3)
    (different : spatialCoordinate (prepared.linearPosition first firstWeights) axis ≠
      spatialCoordinate (prepared.linearPosition last lastWeights) axis) :
    (gap : Rational) × {floors : Nat × Nat //
      0 < gap ∧ ∀ firstDepth lastDepth, floors.1 ≤ firstDepth → floors.2 ≤ lastDepth →
        ∃ coordinate : Fin 3, gap < ratAbs ((target.crossingSample lastDepth).point coordinate -
          (source.crossingSample firstDepth).point coordinate)} := by
  let a := spatialCoordinate (prepared.linearPosition first firstWeights) axis
  let b := spatialCoordinate (prepared.linearPosition last lastWeights) axis
  let separation := ratAbs (a - b)
  have positive : 0 < separation := abs_pos_direct (fun zero => different (by
    change a = b
    calc
      a = (a - b) + b := by ring1
      _ = b := (congrArg (fun difference => difference + b) zero).trans (by ring1)))
  let accuracy := separation / 2
  have accuracyPositive : 0 < accuracy := Field.div_pos_direct positive (by decide +kernel)
  let budget := ReturnBudget.forProjection prepared prepared saved accuracy accuracyPositive
  refine ⟨budget.gap, (source.residualDepth budget.residual, target.residualDepth prepared.clearance.margin),
    budget.gap_pos, fun firstDepth lastDepth firstSufficient lastSufficient => ?_⟩
  let start := source.crossingSample firstDepth
  let finish := target.crossingSample lastDepth
  have firstPaid := start.residual_lt budget.residual_pos firstSufficient
  have lastPaid := finish.residual_lt prepared.clearance.positive lastSufficient
  match Purelib.Data.Fin.Check.check (fun coordinate =>
      ratAbs (finish.point coordinate - start.point coordinate) ≤ budget.gap) with
  | .valid close =>
    have bound := projectedGap_le budget start finish firstPaid.le lastPaid close axis
    exact ((Field.half_lt_self positive).2 bound).elim
  | .invalid coordinate exceeds =>
    exact ⟨coordinate, Arithmetic.lt_of_not_ge_direct exceeds⟩

/-- Arbitrarily close original lifted observations characterize equality of their physical linear positions.

Each request supplies a positive rational ambient gap and an independent
minimum bracket depth for both sides. The converse uses the same actual
spatial reading of the shared physical position, including on seams.
-/
public theorem linearPosition_eq_iff_close_samples (source : FaceLift prepared first firstWeights)
    (target : FaceLift prepared last lastWeights) (saved : SecantRanges equation box) :
    prepared.linearPosition first firstWeights = prepared.linearPosition last lastWeights ↔
      ∀ gap : Rational, 0 < gap → ∀ firstFloor lastFloor : Nat, ∃ firstDepth lastDepth : Nat,
        firstFloor ≤ firstDepth ∧ lastFloor ≤ lastDepth ∧
        ∀ axis : Fin 3, ratAbs ((target.crossingSample lastDepth).point axis -
          (source.crossingSample firstDepth).point axis) ≤ gap := by
  constructor
  · intro same gap positive firstFloor lastFloor
    let depth := Nat.max firstFloor lastFloor
    let start := source.crossingSample depth
    let finish := target.crossingSample depth
    refine ⟨depth, depth, Purelib.Data.Nat.Order.le_max_left _ _, Purelib.Data.Nat.Order.le_max_right _ _, ?_⟩
    intro axis
    have spatial := source.sample_eq_of_linearPosition_eq target same depth
    have equal := (finish.sample_eq axis).trans
      ((congrArg (fun point => spatialCoordinate point axis) spatial.symm).trans (start.sample_eq axis).symm)
    change ratAbs (finish.point axis - start.point axis) ≤ gap
    rw [equal, sub_self, show ratAbs (0 : Rational) = 0 by decide +kernel]
    exact positive.le
  · intro close
    have same (axis : Fin 3) : spatialCoordinate (prepared.linearPosition first firstWeights) axis =
        spatialCoordinate (prepared.linearPosition last lastWeights) axis := by
      by_cases equal : spatialCoordinate (prepared.linearPosition first firstWeights) axis =
          spatialCoordinate (prepared.linearPosition last lastWeights) axis
      · exact equal
      · let separated := source.sampleSeparation target saved axis equal
        obtain ⟨firstDepth, lastDepth, firstSufficient, lastSufficient, near⟩ :=
          close separated.1 separated.2.property.1 separated.2.val.1 separated.2.val.2
        obtain ⟨coordinate, far⟩ :=
          separated.2.property.2 firstDepth lastDepth firstSufficient lastSufficient
        exact (far.2 (near coordinate)).elim
    exact Vector3.ext (same 0) (same 1) (same 2)

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.FaceLift
