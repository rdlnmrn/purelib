module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Projection
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Stability
import Purelib.Algebra.FiniteSum.Fin.Rational
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Data.Fin
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Bounds.Square
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Data.Rat.List.Maximum
import Purelib.Data.Rat.SmallWidth
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Sampling
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clearance
import Purelib.Tactic.Ring

/-! # A productive linear-mesh point and its actual original implicit lift -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Algebra.FiniteSum.Fin.Rational (maximum maximum_le maximum_nonnegative le_maximum)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius
  (quarterRadius quarterRadius_eq_mul_pow quarterRadius_nonneg quarterRadius_antitone quarterRadius_scale_mono)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow firstQuarterBelow_accurate)
open Purelib.Data.Fin (divNat modNat)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_re realPoint_sub normSq_realPoint)
open Purelib.Data.List.OfFn.Basic (mem_ofFn)
open Purelib.Data.Rat
open Bounds.Abs (abs_add_le_direct abs_sq_direct abs_sub_comm_direct)
open Fraction (Rational)
open Fraction renaming abs → ratAbs
open Fraction.Order
open List.Maximum (nonnegativeMaximum nonnegativeMaximum_nonneg le_nonnegativeMaximum_of_mem)
open SmallWidth (shrinkingWidth shrinkingWidth_pos coefficient_mul_shrinkingWidth_lt)
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)
open FaceLift (ConvexWeights)
open TetrahedronInspection (Inspection)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation}

set_option genInjectivity false in
/-- A productive Cartesian name with an original face and rational convex weights at each stage.

The finite face presentations may vary arbitrarily. Every stored pair
is a point in the actual checked linear section, and it identifies the
same real coordinate readings used by the productive name.
-/
public structure LinearPointApproximation (prepared : Prepared input equation) where
  /-- The original whole-mesh face and its supplied rational convex weights at each stage. -/
  presentation : Nat → Fin prepared.flat.faceCount × ConvexWeights
  /-- The retained productive Cartesian coordinate names. -/
  coordinates : Fin 3 → GeometricApproximation
  /-- Each Cartesian sample uses the same retained face and weights of its original stage. -/
  coordinates_sample : ∀ axis stage, (coordinates axis).sample stage =
    realPoint (spatialCoordinate
      (prepared.linearPosition (presentation stage).1 (presentation stage).2.val) axis)

namespace LinearPointApproximation

/-- The exact spatial coordinates of the original linear section occurrence. -/
@[expose] public def sample (name : LinearPointApproximation prepared) (stage : Nat) : Fin 3 → Rational :=
  let shown := name.presentation stage
  spatialCoordinate (prepared.linearPosition shown.1 shown.2.val)

/-- Lift the original face and weights at the displayed stage of the mesh name. -/
@[expose] public def liftAt (name : LinearPointApproximation prepared) (stage : Nat) :
    FaceLift prepared (name.presentation stage).1 (name.presentation stage).2.val :=
  let shown := name.presentation stage
  prepared.liftFace shown.1 shown.2.val shown.2.property.1 shown.2.property.2

/-- The common finite allowance scale of the three actual Cartesian names. -/
private def coordinateScale (name : LinearPointApproximation prepared) : Rational :=
  maximum (fun axis => (name.coordinates axis).errorScale)

/-- A common squared allowance pays movement of each original displayed coordinate. -/
private theorem gap_sq (name : LinearPointApproximation prepared) {early late floor : Nat}
    (ordered : early ≤ late) (earlier : floor ≤ early) (axis : Fin 3) :
    ratAbs (name.sample late axis - name.sample early axis) ^ 2 ≤ quarterRadius name.coordinateScale floor := by
  let coordinate := name.coordinates axis
  have close := coordinate.later_close ordered
  change Purelib.Data.Gaussian.Norm.Basic.normSq
    ((name.coordinates axis).sample late - (name.coordinates axis).sample early) ≤ _ at close
  rw [name.coordinates_sample axis late, name.coordinates_sample axis early,
    realPoint_sub, normSq_realPoint, ← abs_sq_direct] at close
  exact (close.trans (quarterRadius_scale_mono (le_maximum (fun axis => (name.coordinates axis).errorScale) axis)
    early)).trans (quarterRadius_antitone (maximum_nonnegative _) earlier)

/-- A rational positive gap can be paid at every original stage beyond its computed cutoff. -/
private theorem gap_le_of_paid (name : LinearPointApproximation prepared) {early late : Nat}
    (ordered : early ≤ late) {gap : Rational} (positive : 0 < gap)
    (cutoff : firstQuarterBelow name.coordinateScale 0 (gap ^ 2) ≤ early) (axis : Fin 3) :
    ratAbs (name.sample late axis - name.sample early axis) ≤ gap :=
  (Bounds.Square.lt_of_sq_lt_sq_of_nonneg positive.le
    ((name.gap_sq ordered cutoff axis).trans_lt
      (firstQuarterBelow_accurate _ (maximum_nonnegative _) 0 _
        (Arithmetic.exact_rational_sq_pos positive.ne')))).le

/-- The original coordinates move within an explicit rational coefficient times the dyadic clock error. -/
private theorem gap_le_halfPower (name : LinearPointApproximation prepared) {early late floor : Nat}
    (ordered : early ≤ late) (earlier : floor ≤ early) (axis : Fin 3) :
    ratAbs (name.sample late axis - name.sample early axis) ≤
      (name.coordinateScale + 1) * (1 / 2 : Rational) ^ floor := by
  have paid := name.gap_sq ordered earlier axis
  rw [abs_sq_direct] at paid
  exact abs_le_halfPower (maximum_nonnegative _) floor paid

end LinearPointApproximation

namespace PointProjection

variable {proposal : MeshProposal prepared.flat.source} {mesh : SectionMesh proposal}
  {partition : ComponentPartition mesh.manifold.incidence} {point : PointApproximation box equation}

/-- Read the projected name as a productive linear point, with its exact per-stage source faces and weights. -/
@[expose] public def linearPoint (projection : PointProjection mesh partition point) :
    LinearPointApproximation prepared where
  presentation stage :=
    let face := projection.located stage
    (face.index, ⟨face.coordinates.val, face.coordinates.property.1, face.coordinates.property.2.1⟩)
  coordinates := projection.coordinates
  coordinates_sample := projection.coordinates_sample

end PointProjection

set_option genInjectivity false in
/-- The original point obtained by lifting all sufficiently late presentations of one productive mesh name.

Every stage retains the actual original face lift and its original
signed bracket sample. The coordinate and residual streams both use
these same finite crossing readings.
-/
public structure PointLift (source : LinearPointApproximation prepared) where
  /-- The original mesh stages begin at this finite clearance floor. -/
  anchor : Nat
  /-- The exact retained original crossing reading of that stage's face lift. -/
  reading : (stage : Nat) → (source.liftAt (anchor + stage)).CrossingSample stage
  /-- The resulting productive original point of the same equation and box. -/
  point : PointApproximation box equation
  /-- The original coordinate names use the real readings of the same retained crossing observation. -/
  coordinates_sample : ∀ stage axis, (point.coordinates axis).sample stage = realPoint ((reading stage).point axis)

namespace PointLift

/-- The physical coordinates read exactly the same retained crossing observation. -/
public theorem sample_eq {source : LinearPointApproximation prepared} (lift : PointLift source)
    (stage : Nat) (axis : Fin 3) : lift.point.sample stage axis = (lift.reading stage).point axis := by
  unfold PointApproximation.sample
  rw [lift.coordinates_sample stage axis, realPoint_re]

/-- An original mixed inspection's maximum absolute slope, with zero for excluded cells. -/
private def localSlope {child : Box} {index : Fin 6} : Inspection equation child index → Rational
  | .mixed _ attempt => attempt.slope.magnitude
  | .gridZero _ _ _ | .oneSide _ _ _ _ _ => 0

/-- A uniform slope cap for all original admitted crossing fibers. -/
private def slopeCap (prepared : Prepared input equation) : Rational :=
  nonnegativeMaximum (List.ofFn fun cell : Fin (input.partition.leaves.length * 6) =>
    localSlope ((prepared.sections.get (divNat cell)).get (modNat cell)))

/-- Every actual lift reads a slope magnitude within the original partition cap. -/
private theorem slope_le_cap {face : Fin prepared.flat.faceCount} {weights : Fin 3 → Rational}
    (lifted : FaceLift prepared face weights) : lifted.attempt.slope.magnitude ≤ slopeCap prepared := by
  have bound : localSlope ((prepared.sections.get (divNat lifted.cell)).get (modNat lifted.cell)) ≤ slopeCap prepared :=
    le_nonnegativeMaximum_of_mem (mem_ofFn.mpr ⟨lifted.cell, rfl⟩)
  exact (congrArg localSlope lifted.retained.original).symm.le.trans bound

/-- The checked global lift coefficient given this original linear name's coefficient. -/
private def liftRate (source : LinearPointApproximation prepared) (axis : Fin 3) : Rational :=
  prepared.sections.liftGapRate prepared.clearance axis * (source.coordinateScale + 1) +
    prepared.sections.liftDepthRate axis + (box.axis axis).width

/-- The root samples at the two original presentations satisfy the same certified dyadic rate. -/
private theorem retainedGap (source : LinearPointApproximation prepared) (anchor : Nat) {desired : Rational}
    (positive : 0 < desired) (cutoff : firstQuarterBelow source.coordinateScale 0 (desired ^ 2) ≤ anchor)
    (halfPaid : prepared.sections.affineGapRate * desired ≤ prepared.clearance.margin / 2)
    {earlier later : Nat} (ordered : earlier ≤ later) (axis : Fin 3) :
    let first := (source.liftAt (anchor + earlier)).crossingSample earlier
    let last := (source.liftAt (anchor + later)).crossingSample later
    ratAbs (last.point axis - first.point axis) ≤ (1 / 2 : Rational) ^ earlier * liftRate source axis := by
  let start := anchor + earlier
  let finish := anchor + later
  let first := source.liftAt start
  let last := source.liftAt finish
  let leftPoint := (first.crossingSample earlier).point axis
  let rightPoint := (last.crossingSample later).point axis
  let middle := (last.crossingSample earlier).point axis
  have clockOrder : start ≤ finish := Nat.add_le_add_left ordered _
  let gapAt := fun selected => ratAbs (source.sample finish selected - source.sample start selected)
  let gap := maximum gapAt
  have close (selected : Fin 3) : gapAt selected ≤ gap := le_maximum gapAt selected
  have gapSafe : gap ≤ desired := maximum_le gapAt positive.le (fun selected =>
    source.gap_le_of_paid clockOrder positive (cutoff.trans (Nat.le_add_right _ _)) selected)
  let dyadic := (1 / 2 : Rational) ^ earlier
  have dyadicNonneg : 0 ≤ dyadic := Arithmetic.pow_nonneg_direct (by decide +kernel) _
  have capNonneg : 0 ≤ source.coordinateScale + 1 := (show (0 : Rational) = 0 + 0 by ring1).trans_le
    (Arithmetic.add_le_add_direct (maximum_nonnegative _) (by decide +kernel))
  have gapSharp : gap ≤ (source.coordinateScale + 1) * dyadic :=
    maximum_le gapAt (Arithmetic.mul_nonneg_direct capNonneg dyadicNonneg) (fun selected =>
      source.gap_le_halfPower clockOrder (Nat.le_add_left _ _) selected)
  have paid := (Arithmetic.mul_le_mul_of_nonneg_left_direct gapSafe prepared.sections.affineGapRate_nonneg).trans
    halfPaid
  let rate := prepared.sections.liftGapRate prepared.clearance axis
  let depthRate := prepared.sections.liftDepthRate axis
  have moved : ratAbs (leftPoint - middle) ≤ rate * gap + dyadic * depthRate :=
    first.sampleDistance last gap (maximum_nonnegative _) close paid earlier axis
  have refined : ratAbs (rightPoint - middle) ≤ dyadic * (box.axis axis).width :=
    (last.crossingSample earlier).refinementDistance (last.crossingSample later) ordered axis
  have scaled : rate * gap ≤ rate * ((source.coordinateScale + 1) * dyadic) :=
    Arithmetic.mul_le_mul_of_nonneg_left_direct gapSharp
      (prepared.sections.liftGapRate_nonneg prepared.clearance axis)
  have shift : ratAbs (middle - leftPoint) ≤ rate * ((source.coordinateScale + 1) * dyadic) + dyadic * depthRate :=
    (abs_sub_comm_direct _ _).le.trans (moved.trans (Arithmetic.add_le_add_direct scaled (Basic.le_refl _)))
  change ratAbs (rightPoint - leftPoint) ≤ dyadic * liftRate source axis
  rw [show rightPoint - leftPoint = (rightPoint - middle) + (middle - leftPoint) by ring1]
  exact ((abs_add_le_direct _ _).trans (Arithmetic.add_le_add_direct refined shift)).trans_eq (by
    unfold liftRate
    ring1)

/-- A productive mesh name lifts to the actual original implicit surface.

One finite mesh stage pays the affine collar for every later pair.
The output reads a depth-indexed original bracket per displayed face.
The affine collar comparison and refinement on one fiber together give
a productive original name with an explicit rational geometric error.
-/
public def prepare (source : LinearPointApproximation prepared) : PointLift source := by
  let desired := shrinkingWidth prepared.sections.affineGapRate (prepared.clearance.margin / 2)
  have positive : 0 < desired := shrinkingWidth_pos prepared.sections.affineGapRate_nonneg
    (Field.div_pos_direct prepared.clearance.positive (by decide +kernel))
  let anchor := firstQuarterBelow source.coordinateScale 0 (desired ^ 2)
  let lifted (stage : Nat) := source.liftAt (anchor + stage)
  let read (stage : Nat) := (lifted stage).crossingSample stage
  let sample (stage : Nat) (axis : Fin 3) := (read stage).point axis
  have halfPaid : prepared.sections.affineGapRate * desired ≤ prepared.clearance.margin / 2 :=
    (coefficient_mul_shrinkingWidth_lt prepared.sections.affineGapRate_nonneg
      (Field.div_pos_direct prepared.clearance.positive (by decide +kernel))).le
  let coordinates (axis : Fin 3) : GeometricApproximation := by
    let bound := (box.axis axis).squareBound
    let rate := liftRate source axis
    have boundNonneg := (Arithmetic.sq_nonneg_direct (box.axis axis).lower).trans
      ((box.axis axis).sq_le_squareBound ⟨Basic.le_refl _, (box.axis axis).valid⟩)
    refine ⟨fun stage => realPoint (sample stage axis), rate ^ 2, Arithmetic.sq_nonneg_direct _, ?_,
      bound, boundNonneg, ?_⟩
    · intro earlier later ordered
      have pair : ratAbs (sample later axis - sample earlier axis) ≤ (1 / 2 : Rational) ^ earlier * rate :=
        retainedGap source anchor positive (Nat.le_refl anchor) halfPaid ordered axis
      rw [realPoint_sub, normSq_realPoint, ← abs_sq_direct, quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq earlier,
        ← Fraction.Field.mul_pow_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        (pair.trans_eq (Fraction.Field.mul_comm _ _)) 2
    · intro stage
      rw [normSq_realPoint]
      exact (box.axis axis).sq_le_squareBound ((read stage).inside axis)
  let point : PointApproximation box equation := {
    coordinates := coordinates
    inside := fun stage axis => by
      change (box.axis axis).Contains (realPoint (sample stage axis)).re
      rw [realPoint_re]
      exact (read stage).inside axis
    residual := fun stage => (read stage).bracket.lowerValue
    residual_eq := fun stage => (read stage).value_eq.trans
      (equation.eval_congr _ _ (fun axis => (realPoint_re (sample stage axis)).symm))
    residualScale := slopeCap prepared ^ 2
    residualScale_nonneg := Arithmetic.sq_nonneg_direct _
    residual_bound := fun stage => by
      have bound := (read stage).residual_sq
      rw [(lifted stage).clock_width, one_pow, quarterRadius_eq_mul_pow, one_mul] at bound
      rw [quarterRadius_eq_mul_pow]
      exact bound.trans (Arithmetic.mul_le_mul_of_nonneg_right_direct
        (Arithmetic.pow_le_pow_direct (lifted stage).attempt.slope.magnitude_nonneg (slope_le_cap (lifted stage)) 2)
        (Arithmetic.pow_nonneg_direct (by decide +kernel) stage))
  }
  exact ⟨anchor, read, point, fun _ _ => rfl⟩

end PointLift

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
