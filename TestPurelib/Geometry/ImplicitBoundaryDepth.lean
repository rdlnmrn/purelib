module

import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Cover
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Cover
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Homotopy
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Homotopy
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant
import Purelib.Geometry.Space.Box.Partition.Tetrahedra
import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Preparation
meta import Purelib.Geometry.Space.Box.Partition.Tetrahedra.Preparation
import Purelib.Geometry.Space.Sphere.Implicit
meta import Purelib.Geometry.Space.Sphere.Implicit
import Purelib.Data.Fin.Cases
meta import Purelib.Data.Rat.Bounds.Abs
import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Depth
meta import Purelib.Geometry.Surfaces.Implicit.Graph.Patch.Interpolant.Depth
import Purelib.Geometry.Surfaces.Implicit.Boundary
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Depth
import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Interpolant
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Polynomial.Multivariate.Evaluation
meta import Purelib.Geometry.Surfaces.Implicit.Boundary
meta import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.Depth
meta import Purelib.Data.Rat.Fraction.Field
meta import Purelib.Data.Rat.Fraction
meta import Purelib.Polynomial.Multivariate.Sparse

/-! # Subdivision depth for original implicit boundary and grid margins -/

namespace TestPurelib.Geometry.ImplicitBoundaryDepth

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Surfaces.Implicit
open Purelib.Polynomial.Multivariate (Sparse)

/-- The original unit cube, including all six faces. -/
private def unit : Box :=
  ⟨fun _ => ⟨0, 1, by decide +kernel⟩⟩

/-- The sparse equation `(x - y)^2 + 1` has a positive pointwise margin. -/
private def equation : Sparse Rational 3 :=
  let difference := (Sparse.atom 0).sub (Sparse.atom 1)
  (difference.mul difference).add (Sparse.constant 1)

/-- The original equation is at least one at every rational input. -/
private theorem margin (point : Fin 3 → Rational) : 1 ≤ Purelib.Data.Rat.Fraction.abs (equation.eval point) := by
  have value : equation.eval point = (point 0 - point 1) ^ 2 + 1 := by
    rw [equation, Sparse.eval_add, Sparse.eval_mul, Sparse.eval_sub, Sparse.eval_atom, Sparse.eval_atom,
      Sparse.eval_constant, pow_two]
  have positive : 1 ≤ (point 0 - point 1) ^ 2 + 1 :=
    (show (1 : Rational) = 0 + 1 by decide +kernel).trans_le
      (Arithmetic.add_le_add_right_direct (Arithmetic.sq_nonneg_direct _) 1)
  exact (positive.trans_eq value.symm).trans (Basic.le_max_left _ _)

/-- The unrefined original boundary has an unresolved interval where the two coordinates both vary. -/
private def coarseInconclusive : Bool :=
  let partition := BoundaryPartition.bisect unit []
  let attempt := BoundaryInspection.inspect equation partition
  match attempt.verify, attempt.unresolved with
  | .inconclusive direction upper index _, head :: tail =>
    decide (head.val.1 = direction ∧ head.val.2.1 = upper ∧ head.val.2.2.val = index.val) &&
      (head :: tail).all (fun row =>
        match row.inspection.sign with
        | .possible _ => true
        | .signed _ => false)
  | _, _ => false

/-- The requested boundary margin selects a finite dyadic depth for the same sparse equation. -/
private def depth : Nat :=
  BoundaryPartition.sufficientDepth equation unit 1

/-- The exact original leaf bank certifies exclusion at the computed depth. -/
private theorem ready :
    (BoundaryInspection.inspect equation (BoundaryPartition.bisect unit (Box.Partition.roundSchedule depth))).Ready :=
  BoundaryInspection.inspect_ready_atDepth equation unit (by decide +kernel) (fun _ _ point _ => margin point)

/-- The original bounded verifier passes on the selected boundary partition. -/
private def fineCertified : Bool :=
  let partition := BoundaryPartition.bisect unit (Box.Partition.roundSchedule depth)
  let attempt := BoundaryInspection.inspect equation partition
  match attempt.verify with
  | .certified _ => attempt.unresolved.isEmpty
  | .inconclusive _ _ _ _ => false

/-- A mildly curved crossing with no zero at the chosen grid vertices. -/
private def crossing : Sparse Rational 3 :=
  let z : Sparse Rational 3 := Sparse.atom 2
  ((Sparse.atom 0).sub (Sparse.constant (1 / 3))).add ((Sparse.constant (1 / 40)).mul (z.mul z))

/-- The original curved equation pays both width charges in one complete dyadic round. -/
private def sectionDepth : Nat := SectionVolume.sufficientDepth crossing unit (1 / 12)

/-- The recovered margin certifies the actual section volume, including its mixed cells. -/
private def sectionCertificate :
    let partition := Box.Partition.bisect (Box.Partition.roundSchedule sectionDepth) unit
    Option (PLift (∀ leaf, (SectionVolume.inspect crossing partition).LeafResolved leaf)) :=
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule sectionDepth) unit
  if observed : ∀ (leaf : Fin partition.leaves.length) (index : Fin 6) (vertex : Fin 4),
      1 / 12 ≤ Purelib.Data.Rat.Fraction.abs
        (spatialEval crossing ((partition.leaves.get leaf).tetrahedronVertices index vertex)) then
    some ⟨SectionVolume.inspect_resolved_at_depth crossing unit (by decide +kernel) none observed⟩
  else none

/-- The original finite section verification accepts the depth-selected curved crossing. -/
private def sectionsVerified : Bool :=
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule sectionDepth) unit
  let volume := SectionVolume.inspect crossing partition
  match volume.verify with
  | .valid _ =>
    (List.ofFn fun leaf : Fin partition.leaves.length => leaf).any fun leaf =>
      match (volume.get leaf).get 0 with
      | .mixed _ _ => true
      | _ => false
  | .invalid _ _ => false

/-- The same dyadic grid can hit an original zero even for a regular affine level. -/
private def reportsGridZero : Bool :=
  let plane := (Sparse.atom 0).sub (Sparse.constant (1 / 2))
  let partition := Box.Partition.bisect (Box.Partition.roundSchedule 1) unit
  let volume := SectionVolume.inspect plane partition
  match volume.verify with
  | .valid _ => false
  | .invalid leaf _ =>
    match volume.verifyLeaf leaf with
    | .valid _ => false
    | .invalid cell _ =>
      match (volume.get leaf).get cell with
      | .gridZero readings vertex _ => decide (readings.value vertex = 0)
      | _ => false

#guard coarseInconclusive
#guard depth == 4
#guard fineCertified
#guard sectionDepth == 1
#guard sectionCertificate.isSome
#guard sectionsVerified
#guard reportsGridZero

section

open Purelib.Data.Rat
open Fraction renaming abs → ratAbs
open Interval (Bounds)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces ProposalSource locate)
open Purelib.Geometry.Surfaces.Implicit.Graph (Patch)

/-- One polar graph box keeps the original normal walls on opposite sides of the sphere. -/
private def polarWallBox (south : Bool) : Box :=
  let base : Bounds := ⟨-(1 / 16), 1 / 16, by decide +kernel⟩
  let north : Bounds := ⟨7 / 8, 9 / 8, by decide +kernel⟩
  let lower : Bounds := ⟨-(9 / 8), -(7 / 8), by decide +kernel⟩
  ⟨fun axis => if axis = 2 then (if south then lower else north) else base⟩

/-- Both selected normal intervals and both transverse intervals are proper. -/
private theorem polarWallBox_proper (south : Bool) : (polarWallBox south).Proper := by
  intro axis
  rcases Purelib.Data.Fin.Cases.three axis with rfl | rfl | rfl <;> cases south <;> decide +kernel

/-- Independently locating a sampled sphere zero recovers the stored root and its smooth lift bound. -/
private def checkRelocatedRoot {chart : Box} {partition : chart.Partition}
    (volume : SectionVolume Sphere.equation partition) (proper : chart.Proper) (faces : CheckedFaces partition)
    (patch : Patch Sphere.equation chart 2) (tag : Point Rational) (inside : patch.Contains tag)
    (saved : Patch.AffineRoot patch volume tag inside proper) : Bool :=
  let located := locate partition proper saved.point saved.inside_chart
  have zero : volume.affineValue located = 0 :=
    (volume.affineValue_agrees faces proper located saved.root.location).trans saved.root.zero
  have _same := saved.coversInSlab faces
    (patch.affineSlab_of_enclosed volume proper (fun leaf _ => partition.leaf_refines (List.getElem_mem leaf.isLt)))
    saved.inside_chart saved.project_point located zero
  let clock := patch.wallClock tag inside saved.point saved.inside_chart saved.project_point
  let error := FaceValueRange.remainderBound Sphere.equation (partition.leaves.get saved.root.location.1)
  have _pay := saved.liftAt_gap 9 2
  decide (volume.affineValue located = 0 ∧ clock.val = saved.root.clock ∧
    ratAbs (patch.liftAt tag inside 9 2 - saved.point 2) ≤ patch.liftAtAllowance error 9 2)

/-- The two independently sampled sphere graphs have an exact middle blend over their shared source tag. -/
private def checkBlendedRoot {chart : Box} {first last : chart.Partition}
    {source : SectionVolume Sphere.equation first} {target : SectionVolume Sphere.equation last}
    {patch : Patch Sphere.equation chart 2} {tag : Point Rational} {inside : patch.Contains tag}
    {proper : chart.Proper} (before : Patch.AffineRoot patch source tag inside proper)
    (after : Patch.AffineRoot patch target tag inside proper)
    (sourceFaces : CheckedFaces first) (targetFaces : CheckedFaces last)
    (sourcePaid : ∀ positive, Patch.affineAllowance Sphere.equation first < patch.wallMargin positive)
    (targetPaid : ∀ positive, Patch.affineAllowance Sphere.equation last < patch.wallMargin positive) : Bool :=
  let shared := Box.Partition.SegmentSplit.Common.build before.split after.split
  let time : Rational := 1 / 2
  let timeInside : 0 ≤ time ∧ time ≤ 1 := by decide +kernel
  let blend := Patch.blendRoot (source := source) (target := target) (proper := proper)
    shared sourceFaces targetFaces sourcePaid targetPaid time timeInside
  let point := Patch.blendPoint blend
  let allowance := (1 - time) *
      FaceValueRange.remainderBound Sphere.equation (first.leaves.get blend.initialLocation.1) +
    time * FaceValueRange.remainderBound Sphere.equation (last.leaves.get blend.terminalLocation.1)
  have _near := Patch.blendPoint_liftAt_gap blend sourceFaces targetFaces timeInside 9 2
  decide (point 0 = tag.x ∧ point 1 = tag.y ∧ min (before.point 2) (after.point 2) < point 2 ∧
    point 2 < max (before.point 2) (after.point 2) ∧
    ratAbs (patch.liftAt tag inside 9 2 - point 2) ≤ patch.liftAtAllowance allowance 9 2)

/-- Independent original interpolants retain exact zeros above the same nonrational sphere tag. -/
private def checksAffineGraphRoots (south : Bool) : Bool :=
  let chart := polarWallBox south
  let coarse := Box.Partition.bisect [] chart
  let first := Box.Partition.bisect [2] chart
  let last := Box.Partition.bisect [2, 2] chart
  let checkedFirst := (ProposalSource.automatic : ProposalSource first).inspect
  let checkedLast := (ProposalSource.automatic : ProposalSource last).inspect
  match Patch.inspect Sphere.equation chart 2, checkedFirst.verify, checkedLast.verify with
  | .certified patch _, .certified firstReady, .certified lastReady =>
    match patch.inspectAffineWalls coarse, patch.inspectAffineWalls first, patch.inspectAffineWalls last with
    | .unpaid false _, .ready firstPaid, .ready lastPaid =>
      let tag : Point Rational := ⟨0, 1 / 32⟩
      have tagIn : patch.Contains tag := by
        change ((polarWallBox south).axis 0).Contains (0 : Rational) ∧
          ((polarWallBox south).axis 1).Contains (1 / 32 : Rational)
        cases south <;> decide +kernel
      let refines : chart.Refines chart := fun _ => ⟨Basic.le_refl _, Basic.le_refl _⟩
      let firstVolume := SectionVolume.inspect Sphere.equation first
      let lastVolume := SectionVolume.inspect Sphere.equation last
      let before := patch.affineRoot firstVolume refines (polarWallBox_proper south)
        (checkedFirst.checkedFaces firstReady) tag tagIn firstPaid
      let after := patch.affineRoot lastVolume refines (polarWallBox_proper south)
        (checkedLast.checkedFaces lastReady) tag tagIn lastPaid
      let error := FaceValueRange.remainderBound Sphere.equation (first.leaves.get before.root.location.1) +
        FaceValueRange.remainderBound Sphere.equation (last.leaves.get after.root.location.1)
      have _read := before.normal_gap_le after
      checkRelocatedRoot firstVolume (polarWallBox_proper south) (checkedFirst.checkedFaces firstReady)
        patch tag tagIn before &&
      checkRelocatedRoot lastVolume (polarWallBox_proper south) (checkedLast.checkedFaces lastReady)
        patch tag tagIn after &&
      checkBlendedRoot before after (checkedFirst.checkedFaces firstReady) (checkedLast.checkedFaces lastReady)
        firstPaid lastPaid &&
      decide (patch.signedSide false = south ∧ before.point 0 = tag.x ∧ after.point 1 = tag.y ∧
        firstVolume.affineValue before.root.location = 0 ∧ lastVolume.affineValue after.root.location = 0 ∧
        before.point 2 ≠ after.point 2 ∧ ratAbs (after.point 2 - before.point 2) ≤ error / patch.orientation.margin)
    | _, _, _ => false
  | _, _, _ => false

#guard checksAffineGraphRoots false
#guard checksAffineGraphRoots true

/-- The checked graph equation is the original input to both interpolants. -/
private def quadraticWallEquation : Sparse Rational 3 :=
  let horizontal : Sparse Rational 3 := Sparse.atom 0
  let height : Sparse Rational 3 := Sparse.atom 2
  (height.add ((Sparse.constant (1 / 6)).mul (horizontal.mul horizontal))).sub (Sparse.constant (1 / 2))

/-- The original loose interpolation fails a wall and the depth-selected partition pays both. -/
private def separatedAfterRefinement : Bool :=
  match Patch.inspect quadraticWallEquation unit 2 with
  | .certified patch _ =>
    let rounds := patch.affineWallDepth unit
    let fine := Box.Partition.bisect (Box.Partition.roundSchedule rounds) unit
    match patch.inspectAffineWalls (.leaf unit), patch.inspectAffineWalls fine with
    | .unpaid false _, .ready _ =>
      decide (rounds = 2 ∧ fine.leaves.length = 64)
    | _, _ => false
  | _ => false

#guard separatedAfterRefinement

end

end TestPurelib.Geometry.ImplicitBoundaryDepth
