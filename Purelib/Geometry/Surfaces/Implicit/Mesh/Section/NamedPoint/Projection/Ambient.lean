module

public import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.NamedPoint.Projection
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Approximation.Productive
public import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Geometric.Coherent.Tail
import Purelib.Approximation.Gaussian.Geometric.Comparison
import Purelib.Data.Rat.Geometric.Depth
import Purelib.Data.Rat.Geometric.QuarterRadius
import Purelib.Approximation.Rational.Geometric.Scale
import Purelib.Data.Gaussian.RationalEmbedding
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Dyadic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Geometry.Surfaces.Implicit.Mesh.Section.Projection
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Clock
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.FiberMotion.Equation.Projection
import Purelib.Tactic.Ring

/-! # The inverse ambient motion represents the exact original projected linear mesh point -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointProjection

open Purelib.Approximation.Gaussian.Equivalence (Equivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Data.Rat.Geometric.Depth (power_antitone)
open Purelib.Data.Rat.Geometric.QuarterRadius (quarterRadius_antitone quarterRadius_eq_mul_pow)
open Purelib.Approximation.Rational.Geometric.Scale (abs_le_halfPower)
open Purelib.Data.Gaussian.RationalEmbedding (realPoint realPoint_sub normSq_realPoint)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Surface.Triangulation.Incidence (ComponentPartition)

variable {box : Box} {input : SectionInput box} {equation : Sparse Rational 3}
  {prepared : Prepared input equation} {proposal : MeshProposal prepared.flat.source}
  {mesh : SectionMesh proposal} {partition : ComponentPartition mesh.manifold.incidence}
  {point : PointApproximation box equation}

/-- The uniform rate pays the original polynomial residual and the remaining finite inverse clock width. -/
private def inverseRate (saved : prepared.sections.MotionModulus) (point : PointApproximation box equation)
    (axis : Fin 3) : Rational :=
  (1 + (point.residualScale + 1) / prepared.sections.clockFloor) * saved.factor * (box.axis axis).width

/-- Compare the same original later input through its checked mesh projection and its finite ambient inverse. -/
private theorem inverse_gap (projection : PointProjection mesh partition point)
    (saved : prepared.sections.MotionModulus) (stage : Nat) (axis : Fin 3) :
    let depth := projection.anchor + stage
    let moved := prepared.sections.unmovePoint prepared.sectionsReady prepared.proper
      (point.sample depth) (point.inside depth) depth
    Fraction.abs (moved.val axis - (projection.located stage).original.projectedCoordinate axis) ≤
      (1 / 2 : Rational) ^ stage * inverseRate saved point axis := by
  let depth := projection.anchor + stage
  let located := (projection.located stage).original
  let dyadic := (1 / 2 : Rational) ^ stage
  let residual := (point.residualScale + 1) * dyadic
  have earlier : stage ≤ depth := Nat.le_add_left _ _
  have small : Fraction.abs (equation.eval (point.sample depth)) ≤ residual := by
    rw [show equation.eval (point.sample depth) = point.residual depth from (point.residual_eq depth).symm]
    exact abs_le_halfPower point.residualScale_nonneg stage
      ((point.residual_bound depth).trans (quarterRadius_antitone point.residualScale_nonneg earlier))
  have residualNonnegative : 0 ≤ residual := (Arithmetic.abs_nonneg_direct _).trans small
  have floor := prepared.sections.clockFloor_pos prepared.sectionsReady
  have paidClock := Arithmetic.add_le_add_direct
    (power_antitone (by decide +kernel : (0 : Rational) ≤ 1 / 2) (by decide +kernel) earlier)
    (Field.div_le_div_of_nonneg_left_direct residualNonnegative floor located.clockFloor_ge)
  have paidInverse := saved.inverse_le located.leaf located.tetrahedron.index located.crossing
  have padNonnegative : 0 ≤ dyadic + residual / prepared.sections.clockFloor :=
    Arithmetic.add_le_add_direct (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
      (Field.div_nonneg_direct residualNonnegative floor.le)
  have inverseNonnegative : 0 ≤ 1 / located.crossing.rootMargin :=
    Field.div_nonneg_direct (by decide +kernel) located.crossing.rootMargin_pos.le
  have totalNonnegative : 0 ≤ (dyadic + residual / prepared.sections.clockFloor) * saved.factor :=
    Arithmetic.mul_nonneg_direct padNonnegative ((by decide +kernel : (0 : Rational) ≤ 1).trans saved.one_le)
  have smaller := input.partition.leaf_refines (List.getElem_mem located.leaf.isLt) axis
  have width := Arithmetic.sub_le_sub_direct smaller.2 smaller.1
  have raw := located.unmovePoint_gap prepared.sectionsReady prepared.proper prepared.checkedFaces
    (point.inside depth) small depth axis
  refine raw.trans ?_
  calc
    _ = ((1 / 2 : Rational) ^ depth + residual / located.attempt.clockFloor) *
        (1 / located.crossing.rootMargin) * ((input.partition.leaves.get located.leaf).axis axis).width := by
      rw [Fraction.Field.div_eq_mul_inv_direct
        ((1 / 2 : Rational) ^ depth + residual / located.attempt.clockFloor) located.crossing.rootMargin,
        Fraction.Field.div_eq_mul_inv_direct 1 located.crossing.rootMargin, Fraction.Field.one_mul]
    _ ≤ ((dyadic + residual / prepared.sections.clockFloor) * saved.factor) * (box.axis axis).width :=
      Arithmetic.mul_le_mul_direct
        (Arithmetic.mul_le_mul_direct paidClock paidInverse inverseNonnegative padNonnegative)
        width ((input.partition.leaves.get located.leaf).axis axis).width_nonneg totalNonnegative
    _ = _ := by
      change (dyadic + ((point.residualScale + 1) * dyadic) / prepared.sections.clockFloor) *
        saved.factor * (box.axis axis).width =
        dyadic * ((1 + (point.residualScale + 1) / prepared.sections.clockFloor) *
          saved.factor * (box.axis axis).width)
      simp only [Fraction.Field.div_eq_mul_inv_direct]
      ring1

/-- The inverse ambient motion of any named original zero represents its checked projection onto the linear mesh.

The two sides can start at different finite depths. The original
projection retains its actual face and convex weights at every stage.
Its residual and the original finite inverse bracket width pay the
uniform comparison with the ambient inverse.
-/
public def ambientInverse_equivalent (projection : PointProjection mesh partition point)
    (saved : prepared.sections.MotionModulus) (axis : Fin 3) :
    Equivalent (saved.unmoveProductive prepared.sectionsReady prepared.proper prepared.checkedFaces
      point.coordinates point.inside axis).toApproximation (projection.coordinates axis).toApproximation := by
  let moved := saved.unmoveProductive prepared.sectionsReady prepared.proper prepared.checkedFaces
    point.coordinates point.inside axis
  let tail := moved.drop projection.anchor
  let rate := inverseRate saved point axis
  have agrees : Equivalent tail.toApproximation (projection.coordinates axis).toApproximation :=
    tail.equivalentOfSamplesClose _ (rate ^ 2) (Arithmetic.sq_nonneg_direct _) (fun stage => by
      let depth := projection.anchor + stage
      let reading := prepared.sections.unmovePoint prepared.sectionsReady prepared.proper
        (point.sample depth) (point.inside depth) depth
      have mapped : moved.sample (projection.anchor + stage) = realPoint (reading.val axis) :=
        saved.unmoveProductive_sample prepared.sectionsReady prepared.proper prepared.checkedFaces
          point.coordinates point.inside depth axis
      rw [GeometricApproximation.drop_sample, mapped, projection.coordinates_sample,
        realPoint_sub, normSq_realPoint, (projection.located stage).linearCoordinate_eq axis,
        ← Bounds.Abs.abs_sq_direct, quarterRadius_eq_mul_pow, ← Dyadic.half_pow_sq stage,
        ← Fraction.Field.mul_pow_direct]
      exact Arithmetic.pow_le_pow_direct (Arithmetic.abs_nonneg_direct _)
        ((projection.inverse_gap saved stage axis).trans_eq (Fraction.Field.mul_comm _ _)) 2)
  exact (moved.drop_equivalent projection.anchor).trans agrees

end Purelib.Geometry.Surfaces.Implicit.SectionInput.Prepared.PointProjection
