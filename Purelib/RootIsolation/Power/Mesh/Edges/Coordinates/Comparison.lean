module

import Purelib.RootIsolation.Power.Frame.Preparation.Budget
public import Purelib.RootIsolation.Power.Mesh.Edges.Coordinates
import Purelib.RootIsolation.Power.Frame.Preparation.Segment.Coordinates.Comparison
import Purelib.RootIsolation.Power.Mesh.Edges
import Purelib.RootIsolation.Power.Frame.Preparation.Region.Vertices
import Purelib.RootIsolation.Power.Frame.Preparation.Region
import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Approximation.Gaussian.Equivalence
import Purelib.Approximation.Gaussian.Name.Coherent

/-!
# Actual inverse outputs on opposite retained directed entries

Both supplied inverse-coordinate banks, complete sample families and
geometric outputs remain separate values. The original move and cached
backward matching determine the incoming label. A shared query target
compares the original outputs without replacing either sample program.
-/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Geometry.Rational
open Purelib.Geometry.Rectangle.Partition
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.Approximation.Gaussian.Geometric
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {baseAmbient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial baseAmbient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {budget : Budget cell clearance degree} {mesh : Mesh budget}

/-- Opposite original endpoint caches retain the same forward move after target-index transport. -/
private def oppositeRoute (first last : Entry mesh.vertices) (same : last.first = first.last) :
    {route : Move (mesh.vertices.cachedAt first.first first.firstMember).2.frame
      (mesh.vertices.cachedAt last.first last.firstMember).2.frame //
      ∀ sheet, route.targetIndex sheet = first.move.targetIndex sheet} := by
  cases last with
  | mk source target sourceMember targetMember moving matching matchingForward =>
    dsimp only at same
    subst source
    exact ⟨first.move, fun _ => rfl⟩

/-- The two original opposite entries read the same point at complemented clocks. -/
private theorem opposite_point (first last : Entry mesh.vertices)
    (source_eq : last.first = first.last) (target_eq : last.last = first.first)
    (time : Fraction.Rational) : last.signedPoint true time = first.signedPoint false time := by
  change Affine.line last.first (last.last - last.first) (1 - time) =
    Affine.line first.first (first.last - first.first) time
  exact (congrArg₂ (fun source target : Gaussian.Basic.Canonical =>
    Affine.line source (target - source) (1 - time)) source_eq target_eq).trans
      (Affine.Segment.line_reverse first.first first.last time)

/-- Opposite retained entries compare their supplied signed outputs at every original unit side parameter.

The second signed input starts at the first entry's same cached source
vertex. Its positive source label is derived through the actual backward
matching, and the original opposite-move law proves the required route
identity. One common target fibre and the original short moves compare
both supplied inverse families; neither bank, point Coordinate, output,
Model nor sampler is reconstructed to replace either input.
-/
public def opposite_samples_equivalent
    (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (first last : Entry mesh.vertices)
    (firstMember : first ∈ bank.entries) (lastMember : last ∈ bank.entries)
    (firstCoordinates : Coordinates mesh first) (lastCoordinates : Coordinates mesh last)
    (source_eq : last.first = first.last) (target_eq : last.last = first.first)
    (sheet : Fin degree.value) (time : Fraction.Rational) (unit : 0 ≤ time ∧ time ≤ 1)
    (firstSamples : SignedSamples budget mesh bank first firstMember firstCoordinates false sheet time unit)
    (lastSamples : SignedSamples budget mesh bank last lastMember lastCoordinates true sheet time unit) :
    NamedEquivalent
      (Samples.value (mesh := mesh) (bank := bank) (member := firstMember)
        (inside := orientedTime_inside false unit) firstSamples).name
      (Samples.value (mesh := mesh) (bank := bank) (member := lastMember)
        (inside := orientedTime_inside true unit) lastSamples).name := by
  let point := first.signedPoint false time
  have pointCell : cell.box.Contains point := point_inside bank first firstMember unit
  let target := budget.fibreAt point pointCell mesh.atLeastTwo
  let firstSource := (mesh.vertices.cachedAt first.first first.firstMember).2
  let lastSource := (mesh.vertices.cachedAt last.first last.firstMember).2
  have sourceSmall : Gaussian.Norm.Basic.normSq (polynomial.eval first.first - polynomial.eval point) <
      budget.data.bound := by
    refine Exists.elim (bank.entry_supported firstMember) ?_
    intro leaf supported
    exact budget.leaf_movement_small supported.1 supported.2.1
      (Box.contains_line supported.2.1 supported.2.2 unit)
  have middleSmall : Gaussian.Norm.Basic.normSq (polynomial.eval last.first - polynomial.eval point) <
      budget.data.bound := by
    refine Exists.elim (bank.entry_supported firstMember) ?_
    intro leaf supported
    have inside : leaf.Contains last.first := Eq.mpr (congrArg leaf.Contains source_eq) supported.2.2
    exact budget.leaf_movement_small supported.1 inside
      (Box.contains_line supported.2.1 supported.2.2 unit)
  let direct := Move.ofFrames mesh.atLeastTwo firstSource.frame target.frame firstSource.separated (by
    intro index
    rewrite [firstSource.bound index]
    exact sourceSmall)
  let middle := Move.ofFrames mesh.atLeastTwo lastSource.frame target.frame lastSource.separated (by
    intro index
    rewrite [lastSource.bound index]
    exact middleSmall)
  let route := oppositeRoute first last source_eq
  have incoming : route.val.targetIndex sheet = last.sourceSheet true sheet :=
    (route.property sheet).trans ((first.matching_forward sheet).symm.trans
      (last.matching_backward first mesh.atLeastTwo target_eq.symm source_eq.symm sheet))
  let firstOriginal := Samples.original (mesh := mesh) (bank := bank) (member := firstMember)
    (inside := orientedTime_inside false unit) firstSamples
  let lastOriginal := Samples.original (mesh := mesh) (bank := bank) (member := lastMember)
    (inside := orientedTime_inside true unit) lastSamples
  have firstConstant (stage : Nat) :
      (Samples.displacement (mesh := mesh) (bank := bank) (member := firstMember)
        (inside := orientedTime_inside false unit) firstSamples).sample stage =
      polynomial.eval point - polynomial.eval first.first :=
    Samples.displacement_sample (mesh := mesh) (bank := bank) (member := firstMember)
      (inside := orientedTime_inside false unit) firstSamples stage
  have lastConstant (stage : Nat) :
      (Samples.displacement (mesh := mesh) (bank := bank) (member := lastMember)
        (inside := orientedTime_inside true unit) lastSamples).sample stage =
      polynomial.eval point - polynomial.eval last.first :=
    (Samples.displacement_sample (mesh := mesh) (bank := bank) (member := lastMember)
      (inside := orientedTime_inside true unit) lastSamples stage).trans
        (congrArg (fun current : Gaussian.Basic.Canonical => polynomial.eval current - polynomial.eval last.first)
          (opposite_point first last source_eq target_eq time))
  exact Segment.Budget.FibreAt.Coordinates.equivalent_after_move firstSource lastSource target
    firstCoordinates lastCoordinates sheet (last.sourceSheet true sheet)
    firstOriginal lastOriginal
    ⟨Samples.geometric (mesh := mesh) (bank := bank) (member := firstMember)
      (inside := orientedTime_inside false unit) firstSamples,
      Samples.geometric_eq (mesh := mesh) (bank := bank) (member := firstMember)
        (inside := orientedTime_inside false unit) firstSamples⟩
    ⟨Samples.geometric (mesh := mesh) (bank := bank) (member := lastMember)
      (inside := orientedTime_inside true unit) lastSamples,
      Samples.geometric_eq (mesh := mesh) (bank := bank) (member := lastMember)
        (inside := orientedTime_inside true unit) lastSamples⟩
    firstConstant lastConstant route.val middle direct incoming
    (budget.parameterLower point pointCell)
    (budget.parameterUpper first.first (mesh.vertices.cachedAt first.first first.firstMember).1)
    (budget.parameterUpper last.first (mesh.vertices.cachedAt last.first last.firstMember).1)

namespace SignedSamples

/-- Actual successive signed endpoint programs agree at their common saved vertex and propagated label.

The first signed move supplies its stored forward target label. The
second signed source reads that label in the same original vertex frame.
Both supplied inverse banks and complete sample families are preserved;
only their endpoint readbacks and the scalar endpoint identity are used.
-/
public def endpoint_equivalent
    (budget : Budget cell clearance degree) (mesh : Mesh budget) (bank : EdgeBank mesh)
    (first last : Mesh.EdgeBank.Entry mesh.vertices)
    (firstMember : first ∈ bank.entries) (lastMember : last ∈ bank.entries)
    (firstCoordinates : Mesh.EdgeBank.Entry.Coordinates mesh first)
    (lastCoordinates : Mesh.EdgeBank.Entry.Coordinates mesh last)
    (firstReversed lastReversed : Bool)
    (joined : (Mesh.EdgeBank.signedKey first firstReversed).2 = (Mesh.EdgeBank.signedKey last lastReversed).1)
    (sheet : Fin degree.value)
    (firstSamples : Mesh.EdgeBank.Entry.SignedSamples budget mesh bank first firstMember firstCoordinates
      firstReversed sheet 1 (by constructor <;> decide))
    (lastSamples : Mesh.EdgeBank.Entry.SignedSamples budget mesh bank last lastMember lastCoordinates lastReversed
      ((Mesh.EdgeBank.signedMatching first firstReversed).forward sheet) 0 (by constructor <;> decide)) :
    NamedEquivalent
      (Mesh.EdgeBank.Entry.Samples.value (mesh := mesh) (bank := bank) (member := firstMember)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside firstReversed (time := 1) (by constructor <;> decide))
          firstSamples).name
      (Mesh.EdgeBank.Entry.Samples.value (mesh := mesh) (bank := bank) (member := lastMember)
        (inside := Mesh.EdgeBank.Entry.orientedTime_inside lastReversed (time := 0) (by constructor <;> decide))
          lastSamples).name := by
  let firstAt := Mesh.EdgeBank.Entry.SignedSamples.target_equivalent budget mesh bank first firstMember
    firstCoordinates firstReversed sheet firstSamples
  let lastAt := Mesh.EdgeBank.Entry.SignedSamples.source_equivalent budget mesh bank last lastMember lastCoordinates
    lastReversed ((Mesh.EdgeBank.signedMatching first firstReversed).forward sheet) lastSamples
  have same := congrArg CoherentNamed.name
    (mesh.vertices.valueAt_congr joined (first.signedLastMember firstReversed) (last.signedFirstMember lastReversed)
      ((Mesh.EdgeBank.signedMatching first firstReversed).forward sheet))
  exact (firstAt.transport rfl same).trans lastAt.symm

end SignedSamples

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.EdgeBank.Entry
