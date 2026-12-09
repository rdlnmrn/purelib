module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Mesh
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Variation
import Purelib.Geometry.Rational.Box.Variation
import Purelib.Data.Rat.Interval.Bounds

/-!
# Geometric payment for tagged cut meshes

A bound on every original leaf's squared diagonal gives an explicit
coordinate movement bound. A separate uniform polynomial model of the
source supplies variation, while the compared polynomial retains its own
uniform residual.
-/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Polynomial.Multivariate (Sparse)

/-- Every leaf of the original cut tree has the supplied squared-diagonal bound. -/
@[expose] def Fine {box : Box} (mesh : Mesh box) (distance : Rational) : Prop :=
  match mesh with
  | .leaf _ => box.diagonalSq ≤ distance
  | .vertical _ _ left right => left.Fine distance ∧ right.Fine distance
  | .horizontal _ _ lower upper => lower.Fine distance ∧ upper.Fine distance

/-- Points in the original box have coordinate squares bounded by its endpoint-based constant. -/
private theorem coordinate_sq_le (box : Box) (point : Canonical) (inside : box.Contains point)
    (index : Fin 2) :
    (if index.val = 0 then point.re else point.im) ^ 2 ≤ box.coordinateSqBound := by
  by_cases zero : index.val = 0
  · rw [ite_eq_left zero, Box.coordinateSqBound_eq_original]
    exact (Box.sq_le_endpoint_max inside.1 inside.2.1).trans (Basic.le_max_left _ _)
  · rw [ite_eq_right zero, Box.coordinateSqBound_eq_original]
    exact (Box.sq_le_endpoint_max inside.2.2.1 inside.2.2.2).trans (Basic.le_max_right _ _)

/-- Genuine finite mesh size and two uniform residuals construct the per-leaf payment.

The compared polynomial and variation model may differ. The root box and
both models remain original inputs; each leaf uses its actual tag and its
own diagonal bound. The variation allowance is computed from the model's
finite coefficient slope and the displayed mesh-size bound.
-/
theorem paid_of_fine {root box : Box} (mesh : Mesh box) (refines : box.Refines root)
    (source : Canonical → Rational) (polynomial model : Sparse Rational 2)
    (residualBound modelBound distance : Rational) (distanceNonnegative : 0 ≤ distance)
    (residual : ∀ point : Canonical, root.Contains point →
      (source point - polynomial.eval
        (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ residualBound)
    (modelResidual : ∀ point : Canonical, root.Contains point →
      (source point - model.eval
        (fun index => if index.val = 0 then point.re else point.im)) ^ 2 ≤ modelBound)
    (fine : mesh.Fine distance) :
    mesh.Paid source polynomial residualBound
      (3 * (modelBound + (Sparse.Bounds.bounds model root.coordinateSqBound).slope * distance + modelBound)) := by
  induction mesh with
  | @leaf leafBox tag =>
      constructor
      · intro point inside
        exact residual point (refines.contains inside)
      · intro point inside
        have movement (index : Fin 2) :
            ((if index.val = 0 then point.re else point.im) -
              (if index.val = 0 then tag.point.re else tag.point.im)) ^ 2 ≤ distance := by
          by_cases zero : index.val = 0
          · rw [ite_eq_left zero, ite_eq_left zero]
            exact (Box.real_sub_sq_le_diagonalSq inside tag.inside).trans fine
          · rw [ite_eq_right zero, ite_eq_right zero]
            exact (Box.imag_sub_sq_le_diagonalSq inside tag.inside).trans fine
        exact source_variation_sq_le source model point tag.point root.coordinateSqBound distance modelBound
          root.coordinateSqBound_nonneg distanceNonnegative
          (coordinate_sq_le root point (refines.contains inside))
          (coordinate_sq_le root tag.point (refines.contains tag.inside)) movement
          (modelResidual point (refines.contains inside)) (modelResidual tag.point (refines.contains tag.inside))
  | @vertical box cut inside left right leftIH rightIH =>
      exact ⟨leftIH ((box.verticalLeft_refines cut inside).trans refines) fine.1,
        rightIH ((box.verticalRight_refines cut inside).trans refines) fine.2⟩
  | @horizontal box cut inside lower upper lowerIH upperIH =>
      exact ⟨lowerIH ((box.horizontalLower_refines cut inside).trans refines) fine.1,
        upperIH ((box.horizontalUpper_refines cut inside).trans refines) fine.2⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
