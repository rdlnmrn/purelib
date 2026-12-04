module

public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.MaskedArea
public import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.PeriodVariation
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Refinement.Local
import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Observation.Fine
import Purelib.Geometry.Rational.Box.Bounds.Diameter
-- The original mask and common contact obstruction reduce to their actual tag predicates.
import Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Curvature.Overlap
import Purelib.Approximation.Rational.Geometric.Search
import Purelib.Approximation.Rational.Budget.Weighted
import Purelib.Data.Rat.Bounds.Abs
import Purelib.Data.Rat.Fraction.Order
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Tactic.Ring

/-! # Joint refinement of the full original masked area of the nonrational height trim -/

namespace Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab

open Purelib.Approximation.Rational.Geometric.Search (firstQuarterBelow)
open Purelib.Approximation.Rational.Budget.Weighted (allowance)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat
open Fraction (Rational)
open Fraction.Order
open Bounds.Abs
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.RationalFunctions.Curve.Canonical.Line.Radial.Diamond.QuarterPeriod (Quadrature)

variable {depth : Nat} (saved : Slab unit depth)

/-- Two tags can change the original height mask only through an actual contact with the retained level cover. -/
private theorem clearMask_iff (vertical : Nat) {leaf : Box} (within : leaf.Refines Box.unit)
    (clear : Mesh.meetsCover leaf (saved.enclosures vertical) = false) {first last : Canonical}
    (firstIn : leaf.Contains first) (lastIn : leaf.Contains last) :
    fiber first.im first.re ≤ 1 / 2 ↔ fiber last.im last.re ≤ 1 / 2 := by
  have forward (a b : Canonical) (aInside : leaf.Contains a) (bInside : leaf.Contains b)
      (below : fiber a.im a.re ≤ 1 / 2) : fiber b.im b.re ≤ 1 / 2 := by
    apply Arithmetic.le_of_not_gt_direct
    intro above
    obtain ⟨candidate, selected, contact, meets, retained⟩ :=
      saved.levelBox_contact vertical within aInside bInside below above
    exact not_separated_of_common meets retained (Mesh.separated_of_meetsCover_false leaf clear selected)
  exact ⟨forward first last firstIn lastIn, forward last first lastIn firstIn⟩

/-- The full original mask preserves the grid-independent signed curvature bounds. -/
private theorem maskedCurvature_uniform (grid : Quadrature) (tag : Canonical) (inside : Box.unit.Contains tag) :
    -(2 : Rational) ≤ maskedCurvature grid tag ∧ maskedCurvature grid tag ≤ 0 := by
  unfold maskedCurvature
  split
  · exact curvatureSource_uniform grid tag inside
  · exact ⟨by decide +kernel, le_rfl⟩

/-- Each old parent box pays smooth variation or the magnitude of a jump across the original trim. -/
private def maskedOscillation (vertical : Nat) (leaf : Box) : Rational :=
  if Mesh.meetsCover leaf (saved.enclosures vertical) then 2
  else curvatureSpatialRate * (leaf.widthX + leaf.widthY)

/-- The original retained observations satisfy their own parent-local variation. -/
private theorem maskedCurvature_local (grid : Quadrature) (vertical : Nat) {leaf : Box}
    (within : leaf.Refines Box.unit) {first last : Canonical}
    (firstIn : leaf.Contains first) (lastIn : leaf.Contains last) :
    Fraction.abs (maskedCurvature grid last - maskedCurvature grid first) ≤ saved.maskedOscillation vertical leaf := by
  unfold maskedOscillation
  cases contact : Mesh.meetsCover leaf (saved.enclosures vertical) with
  | true =>
      rw [ite_eq_left rfl]
      have firstBounds := maskedCurvature_uniform grid first (within.contains firstIn)
      have lastBounds := maskedCurvature_uniform grid last (within.contains lastIn)
      have normalize : (0 : Rational) - (-2) = 2 := by decide +kernel
      apply Basic.max_le
      · exact (Arithmetic.sub_le_sub_direct lastBounds.2 firstBounds.1).trans_eq normalize
      · rw [show -(maskedCurvature grid last - maskedCurvature grid first) =
          maskedCurvature grid first - maskedCurvature grid last by ring1]
        exact (Arithmetic.sub_le_sub_direct firstBounds.2 lastBounds.1).trans_eq normalize
  | false =>
      rw [ite_eq_right (by decide +kernel : ¬false = true)]
      have same := saved.clearMask_iff vertical within contact firstIn lastIn
      unfold maskedCurvature
      by_cases live : fiber first.im first.re ≤ 1 / 2
      · rw [ite_eq_left live, ite_eq_left (same.mp live)]
        have dx : Fraction.abs (last.re - first.re) ≤ leaf.widthX :=
          Basic.max_le (Arithmetic.sub_le_sub_direct lastIn.2.1 firstIn.1)
            ((show -(last.re - first.re) = first.re - last.re by ring1).trans_le
              (Arithmetic.sub_le_sub_direct firstIn.2.1 lastIn.1))
        have dy : Fraction.abs (last.im - first.im) ≤ leaf.widthY :=
          Basic.max_le (Arithmetic.sub_le_sub_direct lastIn.2.2.2 firstIn.2.2.1)
            ((show -(last.im - first.im) = first.im - last.im by ring1).trans_le
              (Arithmetic.sub_le_sub_direct firstIn.2.2.2 lastIn.2.2.1))
        exact (curvatureSource_secant grid (within.contains lastIn) (within.contains firstIn)).trans
          (Arithmetic.mul_le_mul_of_nonneg_left_direct (Arithmetic.add_le_add_direct dx dy)
            curvatureSpatialRate_nonnegative)
      · rw [ite_eq_right live, ite_eq_right (fun other => live (same.mpr other))]
        exact (show Fraction.abs (0 - 0) = 0 by decide +kernel).trans_le
          (Arithmetic.mul_nonneg_direct curvatureSpatialRate_nonnegative
            (add_nonnegative leaf.widthX_nonneg leaf.widthY_nonneg))

/-- Pay all future spatial retagging from the two original bisection widths and extra cover margin. -/
public def maskedRetagAllowance (depth vertical : Nat) (extra : Rational) : Rational :=
  curvatureSpatialRate * (2 * extra) + 2 * ((1 / 2 : Rational) ^ depth + (1 / 2 : Rational) ^ vertical + extra)

/-- The original spatial retagging allowance is nonnegative. -/
public theorem maskedRetagAllowance_nonnegative (depth vertical : Nat) {extra : Rational}
    (positive : 0 < extra) : 0 ≤ maskedRetagAllowance depth vertical extra :=
  add_nonnegative
    (Arithmetic.mul_nonneg_direct curvatureSpatialRate_nonnegative
      (Arithmetic.mul_nonneg_direct (by decide +kernel) positive.le))
    (Arithmetic.mul_nonneg_direct (by decide +kernel)
      (add_nonnegative (add_nonnegative (Arithmetic.pow_nonneg_direct (by decide +kernel) _)
        (Arithmetic.pow_nonneg_direct (by decide +kernel) _)) positive.le))

/-- The exact original uniform area depth can be read from its original coverage request. -/
private abbrev maskedMeshDepth (vertical : Nat) (extra : Rational) : Nat :=
  firstQuarterBelow Box.unit.diagonalSq 0 (Mesh.coverMargin (saved.enclosures vertical) extra ^ 2)

/-- The selected area margin is at most the independently supplied extra request. -/
private theorem coverMargin_le_extra (cover : List Box) {extra : Rational} (positive : 0 < extra) :
    Mesh.coverMargin cover extra ≤ extra := by
  unfold Mesh.coverMargin allowance
  have floor : 1 ≤ Mesh.coverEnlargementWeight cover + 1 :=
    (show (1 : Rational) = 0 + 1 by decide +kernel).trans_le
      (Arithmetic.add_le_add_right_direct (Mesh.coverEnlargementWeight_nonneg cover) 1)
  exact (Basic.min_le_right _ _).trans (Field.divide_le_self positive.le floor)

/-- The actual full masked area at one stage pays every finer original midpoint schedule on the same period grid. -/
private theorem maskedArea_refine_le (grid : Quadrature) (vertical : Nat) {extra : Rational}
    (positive : 0 < extra) {fine : Nat} (ordered : saved.maskedMeshDepth vertical extra ≤ fine) :
    Fraction.abs (((Mesh.uniform Box.unit fine).observe (maskedCurvature grid)).total -
      (saved.maskedAreaObservation grid vertical extra).total) ≤ maskedRetagAllowance depth vertical extra := by
  let cover := saved.enclosures vertical
  let margin := Mesh.coverMargin cover extra
  let original := saved.maskedAreaObservation grid vertical extra
  let finer := (Mesh.uniform Box.unit fine).observe (maskedCurvature grid)
  let osc := saved.maskedOscillation vertical
  let smooth := curvatureSpatialRate * (2 * margin)
  have marginPositive := Mesh.coverMargin_positive cover positive
  have oldFine := Mesh.coverMesh_fine Box.unit cover positive
  have smoothNonnegative : 0 ≤ smooth := Arithmetic.mul_nonneg_direct curvatureSpatialRate_nonnegative
    (Arithmetic.mul_nonneg_direct (by decide +kernel) marginPositive.le)
  have localCharge := Mesh.Observation.uniform_local_sub_le original finer ordered osc
    (fun leaf within old new first last => saved.maskedCurvature_local grid vertical within first last)
  have weighted := original.localBudget_le cover osc smooth 2 (fun sample member => by
    have diagonal := original.sample_diagonalSq_le oldFine sample member
    have widths := Box.Bounds.Diameter.widths_le_of_diagonal marginPositive.le diagonal
    have sum := (Arithmetic.add_le_add_direct widths.1 widths.2).trans_eq
      (show margin + margin = 2 * margin by ring1)
    change saved.maskedOscillation vertical sample.box ≤ _
    unfold maskedOscillation cover
    cases selected : Mesh.meetsCover sample.box (saved.enclosures vertical) with
    | true =>
        rw [ite_eq_left rfl, ite_eq_left rfl]
        exact (show (2 : Rational) = 0 + 2 by decide +kernel).trans_le
          (Arithmetic.add_le_add_right_direct smoothNonnegative 2)
    | false =>
        rw [ite_eq_right (by decide +kernel : ¬false = true), ite_eq_right (by decide +kernel : ¬false = true)]
        exact (Arithmetic.mul_le_mul_of_nonneg_left_direct sum curvatureSpatialRate_nonnegative).trans_eq (by ring1))
  have coverMass := Mesh.coverMesh_observation_le Box.unit cover positive (maskedCurvature grid)
  have coverArea := saved.enclosures_area vertical
  rw [show unit.width = 1 by decide +kernel, Fraction.Field.mul_one_direct, Fraction.Field.mul_one_direct] at coverArea
  have massLimit := coverMass.trans (Arithmetic.add_le_add_right_direct coverArea extra)
  have shrink := Arithmetic.mul_le_mul_of_nonneg_left_direct
    (Arithmetic.mul_le_mul_of_nonneg_left_direct (coverMargin_le_extra cover positive)
      (by decide +kernel : (0 : Rational) ≤ 2))
    curvatureSpatialRate_nonnegative
  refine (localCharge.trans weighted).trans ?_
  change Box.Content.boxContent Box.unit * smooth +
      ((original.boundarySamples cover).map Mesh.Sample.weight).sum * 2 ≤ _
  rw [show Box.Content.boxContent Box.unit = 1 by decide +kernel, Fraction.Field.one_mul]
  exact (Arithmetic.add_le_add_direct shrink
    (Arithmetic.mul_le_mul_of_nonneg_right_direct massLimit (by decide +kernel))).trans_eq (by
      unfold maskedRetagAllowance
      ring1)

/-- Independent auxiliary periods compare every unchanged original masked area tag. -/
private theorem maskedCurvature_period_sub_le (first last : Quadrature) (tag : Canonical)
    (inside : Box.unit.Contains tag) :
    Fraction.abs (maskedCurvature first tag - maskedCurvature last tag) ≤
      curvaturePeriodRate * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  have same := curvatureSource_period_sub_le first last tag inside
  unfold maskedCurvature
  by_cases active : fiber tag.im tag.re ≤ 1 / 2
  · rw [ite_eq_left active, ite_eq_left active]
    exact same
  · rw [ite_eq_right active, ite_eq_right active, show Fraction.abs (0 - 0) = 0 by decide +kernel]
    exact (Arithmetic.abs_nonneg_direct _).trans same

/-- Two original full-trim area readings can change all their original meshes and period grids independently.

Whichever original midpoint mesh is coarser supplies the actual parent
oscillation and boundary-contact mass, regardless of either cap marker.
The period comparison keeps the other reading's original spatial tags.
The explicit combined bound decays with both cover refinements, margins
and auxiliary period widths.
-/
public theorem maskedArea_sub_le {later : Nat} (next : Slab unit later)
    (first last : Quadrature) (firstVertical lastVertical : Nat) {firstExtra lastExtra : Rational}
    (firstPositive : 0 < firstExtra) (lastPositive : 0 < lastExtra) :
    Fraction.abs ((saved.maskedAreaObservation first firstVertical firstExtra).total -
      (next.maskedAreaObservation last lastVertical lastExtra).total) ≤
        maskedRetagAllowance depth firstVertical firstExtra + maskedRetagAllowance later lastVertical lastExtra +
          curvaturePeriodRate * ((1 / 2 : Rational) ^ first.depth + (1 / 2 : Rational) ^ last.depth) := by
  let left := saved.maskedAreaObservation first firstVertical firstExtra
  let right := next.maskedAreaObservation last lastVertical lastExtra
  let intermediate := next.maskedAreaObservation first lastVertical lastExtra
  let leftDepth := saved.maskedMeshDepth firstVertical firstExtra
  let rightDepth := next.maskedMeshDepth lastVertical lastExtra
  let leftError := maskedRetagAllowance depth firstVertical firstExtra
  let rightError := maskedRetagAllowance later lastVertical lastExtra
  have spatial : Fraction.abs (left.total - intermediate.total) ≤ leftError + rightError := by
    cases Nat.le_total leftDepth rightDepth with
    | inl order =>
        have paid := saved.maskedArea_refine_le first firstVertical firstPositive order
        change Fraction.abs (intermediate.total - left.total) ≤ leftError at paid
        exact (abs_sub_comm_direct left.total intermediate.total).trans_le
          (paid.trans (show leftError ≤ leftError + rightError from
            (show leftError = leftError + 0 by ring1).trans_le
              (Arithmetic.add_le_add_direct le_rfl (maskedRetagAllowance_nonnegative later lastVertical lastPositive))))
    | inr order =>
        have paid := next.maskedArea_refine_le first lastVertical lastPositive order
        change Fraction.abs (left.total - intermediate.total) ≤ rightError at paid
        exact paid.trans ((show rightError = 0 + rightError by ring1).trans_le
          (Arithmetic.add_le_add_right_direct
            (maskedRetagAllowance_nonnegative depth firstVertical firstPositive) _))
  have auxiliary := (Mesh.uniform Box.unit rightDepth).reading_sub_le (maskedCurvature first)
    (maskedCurvature last) (fun tag inside => maskedCurvature_period_sub_le first last tag inside)
  rw [show Box.Content.boxContent Box.unit = 1 by decide +kernel, Fraction.Field.one_mul] at auxiliary
  change Fraction.abs (left.total - right.total) ≤ _
  rw [show left.total - right.total = (left.total - intermediate.total) +
    (intermediate.total - right.total) by ring1]
  apply (abs_add_le_direct _ _).trans
  apply Arithmetic.add_le_add_direct spatial
  rw [intermediate.total_reading, right.total_reading]
  exact auxiliary

end Purelib.Examples.Geometry.PolynomialGraph.HeightTrim.Slab
