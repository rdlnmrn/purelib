module

public import Purelib.RootIsolation.FTA.Squarefree.Preparation
public import Purelib.Polynomial.Clearance.Box.Region
import Purelib.RootIsolation.Residual.Global.Assignment
import Purelib.RootIsolation.Residual.Global.Bounds
import Purelib.RootIsolation.State.WindingOne.Comparison
import Purelib.Geometry.Rational.Box.Separation.Certificate
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.List.Minimum
import Purelib.Data.Rat.Bounds.AccuracyRadius
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Data.Rat.Fraction.Order.Field
import Purelib.Polynomial.Dense.Evaluation

/-! # Uniform residual clearance from separated root refinements

One certified refinement of each original winding-one owner excludes a given
closed region. The least positive squared separation pays one common residual
radius. A too-small residual would produce an original-owner assignment whose
nearby state overlaps that owner's retained excluded refinement.
-/

public section

namespace Purelib.RootIsolation.Residual.Global.Clearance

open Purelib.Data.Gaussian.Norm.Basic (normSq)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Rat.List.Minimum
open Purelib.Data.Rat.Bounds.AccuracyRadius
open Purelib.Geometry.Rational (Box)
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box (largeSquareBox)
open Purelib.Polynomial.Clearance.Box.Region (RegionClearance)
open Purelib.RootIsolation.State.WindingOne.Basic (WindingOneState)

/-- A strict refinement of each original root box which is separated from the given region. -/
abbrev ApartRefinements {p : CoefficientPolynomial} {input : FTA.Squarefree.Input p}
    (prepared : FTA.Squarefree.Preparation input) (region : Box) :=
  (index : Fin prepared.boxes.isolation.tracks.length) →
    {state : WindingOneState p (largeSquareBox p) //
      state.box.StrictInterior (prepared.boxes.isolation.tracks.get index).initial.box ∧ state.box.Separated region}

/-- Compute a positive residual floor when every original root owner has a refinement apart from the region.

The supplied states are strictly inside their original degree-sized isolation
boxes. Each state is separated from the same closed region. The original
assignment and finite winding uniqueness convert these geometric gaps into a
uniform lower bound for the exact source polynomial on the entire region.
-/
def ofApartRefinements {p : CoefficientPolynomial} {input : FTA.Squarefree.Input p}
    (prepared : FTA.Squarefree.Preparation input) (region : Box)
    (owners : ApartRefinements prepared region) : RegionClearance p region := by
  let separation (index : Fin prepared.boxes.isolation.tracks.length) :=
    Box.separationCertificate (owners index).property.2
  let gaps := List.ofFn (fun index => (separation index).gap ^ 2)
  let gap := positiveMinimum gaps
  have gapPositive : 0 < gap := by
    apply positiveMinimum_pos
    intro value member
    rcases Purelib.Data.List.OfFn.Basic.mem_ofFn.mp member with ⟨index, readback⟩
    rewrite [← readback]
    exact Arithmetic.pow_pos_direct (separation index).positive 2
  have gapBound (index : Fin prepared.boxes.isolation.tracks.length) : gap ≤ (separation index).gap ^ 2 :=
    positiveMinimum_le_of_mem (Purelib.Data.List.OfFn.Basic.mem_ofFn.mpr ⟨index, rfl⟩)
  have scalePositive : (0 : Rational) < 18 := by decide +kernel
  have targetPositive : 0 < gap / 18 := Field.div_pos_direct gapPositive scalePositive
  let radius := accuracyRadius (gap / 18)
  have radiusPositive : 0 < radius := accuracyRadius_pos targetPositive
  have radiusSmall : 18 * radius ^ 2 < gap := by
    rewrite [Purelib.Data.Rat.Fraction.Field.mul_comm]
    exact (Field.lt_div_iff_pos scalePositive).mp (accuracyRadius_sq_lt targetPositive)
  let outsideBound := Bounds.outsideResidualThreshold p
  let insideBound := Assignment.insideResidualTarget input radius
  let floor := min outsideBound insideBound
  refine ⟨floor, Basic.lt_min (Bounds.outsideResidualThreshold_pos input.degreePositive)
    (Assignment.insideResidualTarget_pos input radiusPositive), ?_⟩
  intro sample inRegion
  by_cases inside : (largeSquareBox p).Contains sample
  · apply le_of_not_gt
    intro below
    let found := Assignment.assignInsideWithElimination input prepared.elimination prepared.boxes prepared.support
      sample inside radiusPositive (below.trans_le (Basic.min_le_right _ _))
    let selected := owners found.owner.owner
    have notSeparated := State.WindingOne.Comparison.not_separated_inside_winding_one
      input
      (prepared.boxes.isolation.tracks.get found.owner.owner).initial found.owner.refined selected.val
      (Box.Refinement.StrictInterior.refines found.owner.refined_strict)
      (Box.Refinement.StrictInterior.refines selected.property.1)
    let witness := Box.overlapPoint found.owner.refined.box selected.val.box
    have overlap := Box.contains_overlapPoint_of_not_separated notSeparated
    have inFound : found.state.box.Contains witness :=
      (Box.Refinement.StrictInterior.refines found.owner.refined_strict_source).contains overlap.1
    have far := (gapBound found.owner.owner).trans ((separation found.owner.owner).lower overlap.2 inRegion)
    have actualRadius : found.radius ^ 2 ≤ radius ^ 2 :=
      Arithmetic.pow_le_pow_direct found.radiusPositive.le found.radiusLeRequested 2
    have nearRequested : normSq (witness - sample) ≤ 18 * radius ^ 2 :=
      (found.bandNearSample witness inFound).trans
        (Arithmetic.mul_le_mul_of_nonneg_left_direct actualRadius scalePositive.le)
    have close := nearRequested.trans_lt radiusSmall
    exact (not_lt_of_ge far) close
  · exact (Basic.min_le_left _ _).trans (Bounds.outsideResidualThreshold_le input.degreeAtLeastTwo sample inside)

end Purelib.RootIsolation.Residual.Global.Clearance

end
