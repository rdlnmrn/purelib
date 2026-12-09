module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Mesh.Sewing
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Coordinates.Comparison
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Approximation.Gaussian.Equivalence

/-! Whole-side comparison keeps both original signed entries, inverse banks
and supplied output caches. The actual retained seam classifications supply
the endpoint sheet alignment across independently prepared cell meshes. -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient otherAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}
  {otherCell : Geometry.Grid.ClearGrid.Cell polynomial otherAmbient}
  {otherClearance : Clearance.Box.Region.RegionClearance polynomial otherCell.box}
  {otherBudget : Budget otherCell otherClearance degree} {otherMesh : Mesh otherBudget}

namespace Entry

/-- Opposite signed entries retain each positive source among the other entry's two actual endpoints. -/
private theorem opposite_first_inside (box : Box) (first : Entry mesh.vertices)
    (last : Entry otherMesh.vertices) (firstReversed lastReversed : Bool)
    (opposite : signedKey last lastReversed = (signedKey first firstReversed).swap)
    (firstInside : box.Contains first.first) (lastInside : box.Contains first.last) :
    box.Contains last.first := by
  cases firstReversed with
  | false =>
      cases lastReversed with
      | false => exact Eq.mpr (congrArg box.Contains (congrArg Prod.fst opposite)) lastInside
      | true => exact Eq.mpr (congrArg box.Contains (congrArg Prod.snd opposite)) firstInside
  | true =>
      cases lastReversed with
      | false => exact Eq.mpr (congrArg box.Contains (congrArg Prod.fst opposite)) firstInside
      | true => exact Eq.mpr (congrArg box.Contains (congrArg Prod.snd opposite)) lastInside

/-- The same two opposite signed entries read one point at complementary traversal clocks. -/
private theorem opposite_signedPoint (first : Entry mesh.vertices) (last : Entry otherMesh.vertices)
    (firstReversed lastReversed : Bool)
    (opposite : signedKey last lastReversed = (signedKey first firstReversed).swap)
    (time : Fraction.Rational) :
    last.signedPoint lastReversed (1 - time) = first.signedPoint firstReversed time :=
  (last.signedPoint_eq lastReversed (1 - time)).trans
    ((congrArg (fun endpoints : Gaussian.Basic.Canonical × Gaussian.Basic.Canonical =>
      Affine.line endpoints.1 (endpoints.2 - endpoints.1) (1 - time)) opposite).trans
      ((Affine.Segment.line_reverse (signedKey first firstReversed).1
        (signedKey first firstReversed).2 time).trans (first.signedPoint_eq firstReversed time).symm))

/-- A positive-source route reads the exact signed endpoint classifications of the retained opposite comparison.

Only scalar target labels are compared. Stationary cases use the original
frame comparison, and nonstationary cases use the first entry's actual
saved move and its original target-classification law.
-/
private theorem opposite_route_index (first : Entry mesh.vertices)
    (last : Entry otherMesh.vertices)
    (firstReversed lastReversed : Bool)
    (opposite : signedKey last lastReversed = (signedKey first firstReversed).swap)
    (comparison : first.OppositeComparison firstReversed last lastReversed opposite)
    (route : Move (mesh.vertices.cachedAt first.first first.firstMember).2.frame
      (otherMesh.vertices.cachedAt last.first last.firstMember).2.frame)
    (sheet : Fin degree.value) :
    route.targetIndex (first.sourceSheet firstReversed sheet) =
      last.sourceSheet lastReversed
        (comparison.2.val.target ((signedMatching first firstReversed).forward sheet)) := by
  cases last with
  | mk source finish sourceMember finishMember moving matching matchingForward =>
      cases firstReversed with
      | false =>
          cases lastReversed with
          | false =>
              have source_eq : source = first.last := congrArg Prod.fst opposite
              have finish_eq : finish = first.first := congrArg Prod.snd opposite
              subst source
              subst finish
              have agreed := first.move.targetIndex_comparison mesh.atLeastTwo route comparison.2.val sheet
              exact agreed.symm.trans
                (congrArg comparison.2.val.target (first.matching_forward sheet).symm)
          | true =>
              have source_eq : source = first.first := congrArg Prod.snd opposite
              have finish_eq : finish = first.last := congrArg Prod.fst opposite
              subst source
              subst finish
              have agreed := Move.stationary_targetIndex_comparison mesh.atLeastTwo route comparison.1 sheet
              exact agreed.trans (comparison.2.property sheet).symm
      | true =>
          cases lastReversed with
          | false =>
              have source_eq : source = first.first := congrArg Prod.fst opposite
              have finish_eq : finish = first.last := congrArg Prod.snd opposite
              subst source
              subst finish
              exact Move.stationary_targetIndex_comparison mesh.atLeastTwo route comparison.2.val
                (first.matching.backward sheet)
          | true =>
              have source_eq : source = first.last := congrArg Prod.snd opposite
              have finish_eq : finish = first.first := congrArg Prod.fst opposite
              subst source
              subst finish
              have agreed := first.move.targetIndex_comparison mesh.atLeastTwo route comparison.1
                (first.matching.backward sheet)
              have restored : first.move.targetIndex (first.matching.backward sheet) = sheet :=
                (first.matching_forward (first.matching.backward sheet)).symm.trans
                  (first.matching.forward_backward sheet)
              exact (agreed.symm.trans (congrArg comparison.1.target restored)).trans
                (comparison.2.property sheet).symm

end Entry

namespace Seam

variable {bank : EdgeBank mesh} {other : EdgeBank otherMesh} {edge : PreparedBoxBoundary.Edge}

/-- Both supplied inverse outputs on one retained regular seam agree at complementary whole-side clocks.

The second incoming sheet is the seam's original target classification.
Both independent cell budgets, original inverse-coordinate banks, full
sample families and saved geometric outputs remain actual arguments.
Three short comparison moves are new comparison work; no supplied input
Coordinate, inverse bank, seam classification or output is reconstructed.
-/
public def samples_equivalent
    (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (otherBudget : Budget otherCell otherClearance degree) (otherMesh : Mesh otherBudget)
    (other : EdgeBank otherMesh) (edge : PreparedBoxBoundary.Edge) (seam : Seam bank other edge)
    (firstCoordinates : Entry.Coordinates mesh seam.first.1)
    (lastCoordinates : Entry.Coordinates otherMesh seam.last.1)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (firstSamples : Entry.SignedSamples budget mesh bank seam.first.1 seam.first.2.property.1
      firstCoordinates seam.first.2.val sheet time unit)
    (lastSamples : Entry.SignedSamples otherBudget otherMesh other seam.last.1 seam.last.2.property.1
      lastCoordinates seam.last.2.val (seam.lastSheet sheet) (1 - time)
      (Entry.orientedTime_inside true unit)) :
    NamedEquivalent
      (Entry.Samples.value (mesh := mesh) (bank := bank) (member := seam.first.2.property.1)
        (inside := Entry.orientedTime_inside seam.first.2.val unit) firstSamples).name
      (Entry.Samples.value (mesh := otherMesh) (bank := other) (member := seam.last.2.property.1)
        (inside := Entry.orientedTime_inside seam.last.2.val
          (Entry.orientedTime_inside true unit)) lastSamples).name := by
  let first := seam.first.1
  let last := seam.last.1
  let firstReversed := seam.first.2.val
  let lastReversed := seam.last.2.val
  have opposite : signedKey last lastReversed = (signedKey first firstReversed).swap :=
    seam.last.2.property.2.trans (congrArg Prod.swap seam.first.2.property.2).symm
  have reversed : signedKey first firstReversed = (signedKey last lastReversed).swap :=
    (congrArg Prod.swap opposite).symm
  let point := first.signedPoint firstReversed time
  have point_eq : last.signedPoint lastReversed (1 - time) = point :=
    Entry.opposite_signedPoint first last firstReversed lastReversed opposite time
  have pointCell : cell.box.Contains point :=
    Entry.point_inside bank first seam.first.2.property.1 (Entry.orientedTime_inside firstReversed unit)
  have pointOther : otherCell.box.Contains point := Eq.mp
    (congrArg otherCell.box.Contains point_eq)
    (Entry.point_inside other last seam.last.2.property.1
      (Entry.orientedTime_inside lastReversed (Entry.orientedTime_inside true unit)))
  let target := otherBudget.fibreAt point pointOther otherMesh.atLeastTwo
  let firstSource := (mesh.vertices.cachedAt first.first first.firstMember).2
  let lastSource := (otherMesh.vertices.cachedAt last.first last.firstMember).2
  have routeSmall : Gaussian.Norm.Basic.normSq
      (polynomial.eval first.first - polynomial.eval last.first) < budget.data.bound := by
    refine Exists.elim (bank.entry_supported seam.first.2.property.1) ?_
    intro leaf supported
    exact budget.leaf_movement_small supported.1 supported.2.1
      (Entry.opposite_first_inside leaf first last firstReversed lastReversed opposite
        supported.2.1 supported.2.2)
  have directSmall : Gaussian.Norm.Basic.normSq
      (polynomial.eval first.first - polynomial.eval point) < budget.data.bound := by
    refine Exists.elim (bank.entry_supported seam.first.2.property.1) ?_
    intro leaf supported
    exact budget.leaf_movement_small supported.1 supported.2.1
      (Box.contains_line supported.2.1 supported.2.2 (Entry.orientedTime_inside firstReversed unit))
  have middleSmall : Gaussian.Norm.Basic.normSq
      (polynomial.eval last.first - polynomial.eval point) < otherBudget.data.bound := by
    refine Exists.elim (other.entry_supported seam.last.2.property.1) ?_
    intro leaf supported
    have lastPoint := Box.contains_line supported.2.1 supported.2.2
      (Entry.orientedTime_inside lastReversed (Entry.orientedTime_inside true unit))
    exact otherBudget.leaf_movement_small supported.1 supported.2.1
      (Eq.mp (congrArg leaf.Contains point_eq) lastPoint)
  let route := Move.ofFrames mesh.atLeastTwo firstSource.frame lastSource.frame firstSource.separated (by
    intro index
    rewrite [firstSource.bound index]
    exact routeSmall)
  let direct := Move.ofFrames mesh.atLeastTwo firstSource.frame target.frame firstSource.separated (by
    intro index
    rewrite [firstSource.bound index]
    exact directSmall)
  let middle := Move.ofFrames otherMesh.atLeastTwo lastSource.frame target.frame lastSource.separated (by
    intro index
    rewrite [lastSource.bound index]
    exact middleSmall)
  have incoming : route.targetIndex (first.sourceSheet firstReversed sheet) =
      last.sourceSheet lastReversed (seam.lastSheet sheet) :=
    Entry.opposite_route_index first last firstReversed lastReversed opposite seam.comparison route sheet
  have firstConstant (stage : Nat) :
      (Entry.Samples.displacement (mesh := mesh) (bank := bank) (member := seam.first.2.property.1)
        (inside := Entry.orientedTime_inside firstReversed unit) firstSamples).sample stage =
      polynomial.eval point - polynomial.eval first.first :=
    Entry.Samples.displacement_sample (mesh := mesh) (bank := bank) (member := seam.first.2.property.1)
      (inside := Entry.orientedTime_inside firstReversed unit) firstSamples stage
  have lastConstant (stage : Nat) :
      (Entry.Samples.displacement (mesh := otherMesh) (bank := other) (member := seam.last.2.property.1)
        (inside := Entry.orientedTime_inside lastReversed
          (Entry.orientedTime_inside true unit)) lastSamples).sample stage =
      polynomial.eval point - polynomial.eval last.first :=
    (Entry.Samples.displacement_sample (mesh := otherMesh) (bank := other)
      (member := seam.last.2.property.1) (inside := Entry.orientedTime_inside lastReversed
        (Entry.orientedTime_inside true unit)) lastSamples stage).trans
      (congrArg (fun current : Gaussian.Basic.Canonical =>
          polynomial.eval current - polynomial.eval last.first)
        point_eq)
  have firstOther : otherCell.box.Contains first.first :=
    Entry.opposite_first_inside otherCell.box last first lastReversed firstReversed reversed
      (otherMesh.vertices.cachedAt last.first last.firstMember).1
      (otherMesh.vertices.cachedAt last.last last.lastMember).1
  have lastCell : cell.box.Contains last.first :=
    Entry.opposite_first_inside cell.box first last firstReversed lastReversed opposite
      (mesh.vertices.cachedAt first.first first.firstMember).1
      (mesh.vertices.cachedAt first.last first.lastMember).1
  exact Segment.Budget.FibreAt.Coordinates.equivalent_after_move firstSource lastSource target
    firstCoordinates lastCoordinates (first.sourceSheet firstReversed sheet)
    (last.sourceSheet lastReversed (seam.lastSheet sheet))
    (Entry.Samples.original (mesh := mesh) (bank := bank) (member := seam.first.2.property.1)
      (inside := Entry.orientedTime_inside firstReversed unit) firstSamples)
    (Entry.Samples.original (mesh := otherMesh) (bank := other) (member := seam.last.2.property.1)
      (inside := Entry.orientedTime_inside lastReversed
        (Entry.orientedTime_inside true unit)) lastSamples)
    ⟨Entry.Samples.geometric (mesh := mesh) (bank := bank) (member := seam.first.2.property.1)
        (inside := Entry.orientedTime_inside firstReversed unit) firstSamples,
      Entry.Samples.geometric_eq (mesh := mesh) (bank := bank) (member := seam.first.2.property.1)
        (inside := Entry.orientedTime_inside firstReversed unit) firstSamples⟩
    ⟨Entry.Samples.geometric (mesh := otherMesh) (bank := other) (member := seam.last.2.property.1)
        (inside := Entry.orientedTime_inside lastReversed
          (Entry.orientedTime_inside true unit)) lastSamples,
      Entry.Samples.geometric_eq (mesh := otherMesh) (bank := other) (member := seam.last.2.property.1)
        (inside := Entry.orientedTime_inside lastReversed
          (Entry.orientedTime_inside true unit)) lastSamples⟩
    firstConstant lastConstant route middle direct incoming (budget.parameterLower point pointCell)
    (otherBudget.parameterUpper first.first firstOther) (budget.parameterUpper last.first lastCell)

end Seam

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank
