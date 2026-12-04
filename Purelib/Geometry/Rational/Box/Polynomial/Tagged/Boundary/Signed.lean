module

public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Boundary
public import Purelib.Geometry.Rational.Box.Polynomial.Tagged.Request
import Purelib.Data.List.Rat.Linear
import Purelib.Data.List.Membership
import Purelib.Data.List.Filter
import Purelib.Tactic.Ring

/-! # Signed contribution of boundary-selected mesh observations -/

public section

namespace Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction.Order
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.List.Rat
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Approximation.Rational
open Purelib.Geometry.Rational.Box.PolynomialBoundary (Family)

/-- The request mesh's computed tolerance is paid by a nonnegative coordinate margin. -/
theorem requestMesh_margin_fine (box : Box) (model : Sparse Rational 2)
    (radius : Rational) (positive : 0 < radius) :
    let tolerance := Family.Integrates.requestTolerance box model radius
    let margin := 1 + tolerance
    0 ≤ margin ∧ (Family.Integrates.requestMesh box model radius).Fine (margin ^ 2) := by
  let budget := Family.Integrates.requestBudget radius
  let tolerance := Family.Integrates.requestTolerance box model radius
  have budgetPositive : 0 < budget := by
    change 0 < radius ^ 2 / 80
    apply Fraction.Order.Field.div_pos_direct _ (by decide +kernel)
    rw [pow_two]
    exact Arithmetic.mul_pos_direct positive positive
  have slopeNonnegative := (Sparse.Bounds.nonnegative model box.coordinateSqBound
    box.coordinateSqBound_nonneg).2
  have tolerancePositive : 0 < tolerance := Budget.Weighted.allowance_positive budgetPositive slopeNonnegative
  have marginNonnegative : 0 ≤ 1 + tolerance :=
    Arithmetic.add_le_add_direct (by decide : (0 : Rational) ≤ 1) tolerancePositive.le
  have toleranceLe : tolerance ≤ 1 + tolerance := by
    have h := Arithmetic.add_le_add_direct (le_refl tolerance) (by decide : (0 : Rational) ≤ 1)
    exact (by ring1 : tolerance = tolerance + 0).le.trans (h.trans_eq (by ring1))
  have oneLe : (1 : Rational) ≤ 1 + tolerance := by
    have h := Arithmetic.add_le_add_direct (le_refl (1 : Rational)) tolerancePositive.le
    exact (by ring1 : (1 : Rational) = 1 + 0).le.trans h
  have squared := Arithmetic.mul_le_mul_of_nonneg_left_direct oneLe marginNonnegative
  have bound : tolerance ≤ (1 + tolerance) ^ 2 := by
    calc
      tolerance ≤ 1 + tolerance := toleranceLe
      _ = (1 + tolerance) * 1 := by ring1
      _ ≤ (1 + tolerance) * (1 + tolerance) := squared
      _ = (1 + tolerance) ^ 2 := by ring1
  exact ⟨marginNonnegative, Mesh.Fine.mono _ (Mesh.forTolerance_fine box tolerance tolerancePositive) bound⟩

/-- Every retained sample's original tag lies in the mesh root box. -/
theorem samples_tag_inside {box : Box} (mesh : Mesh box) (source : Canonical → Rational)
    (sample : Sample source) (member : sample ∈ mesh.samples source) : box.Contains sample.tag.point := by
  induction mesh with
  | leaf tag =>
      have equal := Purelib.Data.List.Membership.mem_singleton.mp member
      cases equal
      exact tag.inside
  | @vertical parent cut valid left right leftIH rightIH =>
      change sample ∈ left.samples source ++ right.samples source at member
      rcases Purelib.Data.List.Membership.mem_append.mp member with leftMember | rightMember
      · exact (parent.verticalLeft_refines cut valid).contains (leftIH leftMember)
      · exact (parent.verticalRight_refines cut valid).contains (rightIH rightMember)
  | @horizontal parent cut valid lower upper lowerIH upperIH =>
      change sample ∈ lower.samples source ++ upper.samples source at member
      rcases Purelib.Data.List.Membership.mem_append.mp member with lowerMember | upperMember
      · exact (parent.horizontalLower_refines cut valid).contains (lowerIH lowerMember)
      · exact (parent.horizontalUpper_refines cut valid).contains (upperIH upperMember)

/-- A selected observation sample retains a tag in the original mesh root. -/
theorem Observation.boundarySamples_tag_inside {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source) (cover : List Box)
    (sample : Sample source) (member : sample ∈ observation.boundarySamples cover) :
    box.Contains sample.tag.point := by
  have original := (Purelib.Data.List.Filter.mem_filter.mp member).1
  rw [observation.samples_eq] at original
  exact mesh.samples_tag_inside source sample original

/-- A uniform signed bound on the selected original readings bounds their weighted sum.

Each weight is the content of the same retained leaf, and the sum retains the
order and multiplicity of the supplied sample list.
-/
theorem samples_weighted_bounds {source : Canonical → Rational} (samples : List (Sample source))
    (ceiling : Rational) (bounds : ∀ sample ∈ samples, -ceiling ≤ sample.value ∧ sample.value ≤ ceiling) :
    -(((samples.map Sample.weight).sum) * ceiling) ≤ (samples.map Sample.weighted).sum ∧
      (samples.map Sample.weighted).sum ≤ ((samples.map Sample.weight).sum) * ceiling := by
  have weights (sample : Sample source) : 0 ≤ sample.weight := by
    rw [sample.weight_eq]
    exact Box.Content.boxContent_nonneg sample.box
  have upper := Linear.sum_le Sample.weighted (fun sample => sample.weight * ceiling) samples (by
    intro sample member
    have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct (bounds sample member).2 (weights sample)
    change sample.value * sample.weight ≤ sample.weight * ceiling
    calc
      _ ≤ ceiling * sample.weight := bound
      _ = _ := by ring1)
  have lower := Linear.sum_le (fun sample => sample.weight * -ceiling) Sample.weighted samples (by
    intro sample member
    have bound := Arithmetic.mul_le_mul_of_nonneg_right_direct (bounds sample member).1 (weights sample)
    change sample.weight * -ceiling ≤ sample.value * sample.weight
    calc
      _ = -ceiling * sample.weight := by ring1
      _ ≤ _ := bound)
  rw [Linear.sum_mul_right] at upper lower
  constructor
  · exact (show -((samples.map Sample.weight).sum * ceiling) =
        (samples.map Sample.weight).sum * -ceiling by ring1).le.trans lower
  · exact upper

/-- A finite cover pays both signs of the same boundary-selected weighted readings.

The source bound applies to the retained samples, while the original mesh
fineness pays their weights by the ordered enlarged cover.
-/
theorem Observation.boundarySamples_weighted_cover_bounds {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source) (cover : List Box)
    {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling)
    (fine : mesh.Fine (margin ^ 2))
    (bounds : ∀ sample ∈ observation.boundarySamples cover, -ceiling ≤ sample.value ∧ sample.value ≤ ceiling) :
    -((cover.map fun candidate =>
      Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum * ceiling) ≤
        ((observation.boundarySamples cover).map Sample.weighted).sum ∧
      ((observation.boundarySamples cover).map Sample.weighted).sum ≤
        (cover.map fun candidate =>
          Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum * ceiling := by
  have readings := samples_weighted_bounds (observation.boundarySamples cover) ceiling bounds
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (observation.boundarySamples_cover_le cover marginNonnegative fine) ceilingNonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct paid).trans readings.1, readings.2.trans paid⟩

/-- A whole-root source bound pays the actual selected signed observations.

Every selected tag is taken from an original leaf of the same mesh; its
cached value is the evaluation of the original source at that tag.
-/
theorem Observation.boundarySamples_weighted_cover_bounds_of_root {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source) (cover : List Box)
    {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin) (ceilingNonnegative : 0 ≤ ceiling)
    (fine : mesh.Fine (margin ^ 2))
    (bounds : ∀ point, box.Contains point → -ceiling ≤ source point ∧ source point ≤ ceiling) :
    -((cover.map fun candidate =>
      Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum * ceiling) ≤
        ((observation.boundarySamples cover).map Sample.weighted).sum ∧
      ((observation.boundarySamples cover).map Sample.weighted).sum ≤
        (cover.map fun candidate =>
          Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum * ceiling := by
  apply observation.boundarySamples_weighted_cover_bounds cover marginNonnegative ceilingNonnegative fine
  intro sample member
  rw [sample.value_eq]
  exact bounds sample.tag.point (observation.boundarySamples_tag_inside cover sample member)

/-- A refined leaf test pays its original signed readings by the same finite cover.

The test filters the original observation in occurrence order. Every selected
leaf must meet the supplied cover; a bound on the source over the original
root and the mesh fineness then pay the selected signed sum by the cover's
enlarged content. No cancellation in a larger signed sum is assumed. -/
theorem Observation.testSamples_weighted_cover_bounds_of_root {box : Box} {mesh : Mesh box}
    {source : Canonical → Rational} (observation : Observation mesh source) (test : Box → Bool)
    (cover : List Box) {margin ceiling : Rational} (marginNonnegative : 0 ≤ margin)
    (ceilingNonnegative : 0 ≤ ceiling) (fine : mesh.Fine (margin ^ 2))
    (included : ∀ leaf, test leaf = true → meetsCover leaf cover = true)
    (bounds : ∀ point, box.Contains point → -ceiling ≤ source point ∧ source point ≤ ceiling) :
    let samples := observation.samples.filter fun sample => test sample.box;
    -((cover.map fun candidate =>
      Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum * ceiling) ≤
        (samples.map Sample.weighted).sum ∧
      (samples.map Sample.weighted).sum ≤
        (cover.map fun candidate =>
          Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum * ceiling := by
  let samples := observation.samples.filter fun sample => test sample.box
  have readings := samples_weighted_bounds samples ceiling (by
    intro sample member
    have original := (Purelib.Data.List.Filter.mem_filter.mp member).1
    rw [observation.samples_eq] at original
    have inside := mesh.samples_tag_inside source sample original
    rw [sample.value_eq]
    exact bounds sample.tag.point inside)
  have weights : (samples.map Sample.weight).sum ≤
      (cover.map fun candidate => Box.Content.boxContent (candidate.enlarge margin marginNonnegative)).sum := by
    change ((observation.samples.filter fun sample => test sample.box).map Sample.weight).sum ≤ _
    rw [observation.samples_eq, selectedContent_samples mesh source test]
    exact (mesh.selectedContent_mono test (fun leaf => meetsCover leaf cover) included).trans
      (mesh.selectedContent_cover_le cover marginNonnegative fine)
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct weights ceilingNonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct paid).trans readings.1, readings.2.trans paid⟩

/-- A positive extra-content request pays the signed observations of its constructed cover mesh.

The same cover constructs the actual mesh and filters its original samples.
The root source bound applies at each original selected tag.
-/
theorem coverMesh_observation_weighted_bounds (box : Box) (cover : List Box)
    {extra ceiling : Rational} (positive : 0 < extra) (ceilingNonnegative : 0 ≤ ceiling)
    (source : Canonical → Rational)
    (bounds : ∀ point, box.Contains point → -ceiling ≤ source point ∧ source point ≤ ceiling) :
    -(((cover.map Box.Content.boxContent).sum + extra) * ceiling) ≤
        ((((coverMesh box cover extra).observe source).boundarySamples cover).map Sample.weighted).sum ∧
      ((((coverMesh box cover extra).observe source).boundarySamples cover).map Sample.weighted).sum ≤
        ((cover.map Box.Content.boxContent).sum + extra) * ceiling := by
  let observation := (coverMesh box cover extra).observe source
  have readings := samples_weighted_bounds (observation.boundarySamples cover) ceiling (by
    intro sample member
    rw [sample.value_eq]
    exact bounds sample.tag.point (observation.boundarySamples_tag_inside cover sample member))
  have paid := Arithmetic.mul_le_mul_of_nonneg_right_direct
    (coverMesh_observation_le box cover positive source) ceilingNonnegative
  exact ⟨(Arithmetic.neg_le_neg_direct paid).trans readings.1, readings.2.trans paid⟩

end Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged.Mesh

end
