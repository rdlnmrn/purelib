module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Linear
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Approximation.Productive
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Lift.Continuity
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Inspection.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Equation.Projection
-- Retagging a finite coordinate still retains the same original barycentric zero.
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Segment.Comparison

/-! # Forward ambient motion of productive names on the original linear section -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_eq_mul_pow)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open SectionVolume (FiberLocation)
open SectionVolume.MotionModulus (samplePoint)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {source : LinearPointApproximation prepared}

/-- The original ambient coordinates of each productive linear sample have the same retained face location. -/
private def LinearPointApproximation.ambientLocation (source : LinearPointApproximation prepared) (depth : Nat) :
    FiberLocation prepared.sections (samplePoint source.coordinates depth) :=
  (source.liftAt depth).linearLocation.ofEqualCoordinates fun axis => by
    change source.sample depth axis = ((source.coordinates axis).sample depth).re
    rw [source.coordinates_sample axis depth]
    rfl

/-- Each original productive linear sample remains inside its checked ambient box. -/
public theorem LinearPointApproximation.ambientInside (source : LinearPointApproximation prepared) (depth : Nat) :
    box.Contains (samplePoint source.coordinates depth) :=
  (source.ambientLocation depth).insideBox

namespace PointLift

/-- Compare the original lift's lower-endpoint reading to the ambient motion's later midpoint. -/
private theorem forward_gap (lift : PointLift source) (stage : Nat) (axis : Fin 3) :
    let depth := lift.anchor + stage
    let moved := prepared.sections.movePoint prepared.sectionsReady prepared.proper
      (samplePoint source.coordinates depth) (source.ambientInside depth) depth
    Fraction.abs (moved.val axis - (lift.reading stage).point axis) ≤
      (1 / 2 : Rational) ^ stage * (box.axis axis).width := by
  let depth := lift.anchor + stage
  let lifted := source.liftAt depth
  let located := source.ambientLocation depth
  have zero : located.tetrahedron.barycentric.affine located.readings.value = 0 :=
    lifted.linearLocation_zero
  have gap := located.movePoint_lowerSample_gap prepared.sectionsReady prepared.proper prepared.checkedFaces
    (source.ambientInside depth) zero (Nat.le_add_left stage lift.anchor) axis
  have original : located.lowerSample stage axis = (lift.reading stage).point axis := by
    unfold located LinearPointApproximation.ambientLocation
    rw [FiberLocation.ofEqualCoordinates_lowerSample]
    let reading := lift.reading stage
    let values := (input.partition.leaves.get lifted.linearLocation.leaf).tetrahedronCoordinate
      lifted.linearLocation.tetrahedron.index axis
    rw [lifted.linearLocation.lowerSample_eq stage axis]
    change (lifted.admitted.lowerSample lifted.point lifted.mixed stage).affine values = reading.point axis
    rw [lifted.admitted.lowerSample_affine, reading.point_eq, reading.barycentric_eq,
      lifted.fiber.atTime_affine _ reading.clock.1 reading.clock.2, reading.bracket_eq, lifted.crossing_eq]
    rfl
  rw [original] at gap
  exact gap

/-- The forward ambient motion of a productive linear mesh name represents its original polynomial lift.

Every original stage retains its face and convex weights. Choosing a
midpoint as the ambient sample and a lower endpoint as the section lift
costs at most the width of their shared earlier rational bracket.
-/
public def ambientForward_equivalent (lift : PointLift source) (saved : prepared.sections.MotionModulus)
    (axis : Fin 3) :
    Equivalent (saved.moveProductive prepared.sectionsReady prepared.proper prepared.checkedFaces
      source.coordinates source.ambientInside axis).toApproximation (lift.point.coordinates axis).toApproximation := by
  let moved := saved.moveProductive prepared.sectionsReady prepared.proper prepared.checkedFaces
    source.coordinates source.ambientInside axis
  let tail := moved.drop lift.anchor
  let rate := (box.axis axis).width
  have agrees : Equivalent tail.toApproximation (lift.point.coordinates axis).toApproximation :=
    tail.equivalentOfSamplesClose _ (rate ^ 2) (Arithmetic.sq_nonneg_direct _) (fun stage => by
      let depth := lift.anchor + stage
      let reading := prepared.sections.movePoint prepared.sectionsReady prepared.proper
        (samplePoint source.coordinates depth) (source.ambientInside depth) depth
      have mapped : moved.sample (lift.anchor + stage) = realPoint (reading.val axis) :=
        saved.moveProductive_sample prepared.sectionsReady prepared.proper prepared.checkedFaces
          source.coordinates source.ambientInside depth axis
      rw [GeometricApproximation.drop_sample, mapped, lift.coordinates_sample,
        realPoint_sub, normSq_realPoint, ← Bounds.Abs.abs_sq_direct, quarterRadius_eq_mul_pow,
        ← Dyadic.half_pow_sq stage, ← Fraction.Field.mul_pow_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        ((lift.forward_gap stage axis).trans_eq (Fraction.Field.mul_comm _ _)) 2)
  exact (moved.drop_equivalent lift.anchor).trans agrees

end PointLift

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared
