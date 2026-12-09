module

public import Purelib.RootIsolation.Power.MeshCoords
public import Purelib.Approximation.Gaussian.Equivalence
public import Purelib.Approximation.Gaussian.Name.Coherent
import Purelib.RootIsolation.Power.Frame.Preparation.Budget
import Purelib.RootIsolation.Power.Frame.Preparation.Budget.Coordinates
public import Purelib.RootIsolation.Power.Frame.Move
import Purelib.Geometry.Rational.Box.Gaussian.Corners

/-! # Root-sheet transport from a retained leaf to a refined leaf anchor -/

namespace Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates

open Purelib
open Purelib.Data
open Purelib.Data.Rat
open Purelib.Approximation.Gaussian.Equivalence (NamedEquivalent)
open Purelib.Approximation.Gaussian.Geometric (GeometricApproximation)
open Purelib.Approximation.Gaussian.Name.Coherent (CoherentNamed)
open Purelib.Geometry.Rational
open Purelib.Polynomial
open Purelib.RootIsolation
open Purelib.RootIsolation.Power.Frame (Move)

variable {polynomial : Geometry.ClearPath.GaussianPolynomial} {ambient : Box}
  {degree : Nat.Positive.RootDegree} {cell : Geometry.Grid.ClearGrid.Cell polynomial ambient}
  {clearance : Clearance.Box.Region.RegionClearance polynomial cell.box}
  {coarseBudget fineBudget : Budget cell clearance degree}
  {coarseMesh : Mesh coarseBudget} {fineMesh : Mesh fineBudget}

/-- Move the actual coarse lower-left sheets to a retained fine lower-left anchor inside the same leaf.

The original coarse leaf's paid displacement supplies the continuation bound. The
move consumes the two already materialized corner fibres and selects a label in
the actual fine frame.
-/
public def anchorMove (coarse : Coordinates coarseMesh) (fine : Coordinates fineMesh)
    (row : Fin coarse.count) (child : Fin fine.count)
    (inside : (coarse.leaf coarseMesh row).1.val.Contains
      (Box.Gaussian.Corners.lowerLeft (fine.leaf fineMesh child).1.val)) :
    Move (coarse.leaf coarseMesh row).2.corners.lowerLeft.frame
      (fine.leaf fineMesh child).2.corners.lowerLeft.frame := by
  let old := coarse.leaf coarseMesh row
  let new := fine.leaf fineMesh child
  let source := old.2.corners.lowerLeft
  let target := new.2.corners.lowerLeft
  exact Move.ofFrames fineMesh.atLeastTwo source.frame target.frame source.separated (fun label =>
    (source.bound label).symm ▸ coarseBudget.leaf_movement_small old.1.property
      (Box.Gaussian.Corners.lowerLeft_inside old.1.val) inside)

namespace QueryAt

variable {coarse : Coordinates coarseMesh} {fine : Coordinates fineMesh}
  {row : Fin coarse.count} {child : Fin fine.count}
  {sheet : Fin degree.value} {oldHalf newHalf : Fin 2}
  {u v s t : Fraction.Rational}
  {uUnit : 0 ≤ u ∧ u ≤ 1} {vUnit : 0 ≤ v ∧ v ≤ 1}
  {sUnit : 0 ≤ s ∧ s ≤ 1} {tUnit : 0 ≤ t ∧ t ≤ 1}

/-- The retained displacement sample reads the actual polynomial difference from the original leaf anchor. -/
public theorem displacement_sample {budget : Budget cell clearance degree} {mesh : Mesh budget}
    {coordinates : Coordinates mesh} {position : FaceIndex coordinates}
    {outer inner : Fraction.Rational}
    {outerUnit : 0 ≤ outer ∧ outer ≤ 1} {innerUnit : 0 ≤ inner ∧ inner ≤ 1}
    (query : QueryAt budget mesh coordinates position outer inner outerUnit innerUnit) (stage : Nat) :
    query.displacement.sample stage = polynomial.eval (query.input.sample stage) -
      polynomial.eval (Box.Gaussian.Corners.lowerLeft (coordinates.leaf mesh position.1).1.val) :=
  (congrArg (fun value : GeometricApproximation => value.sample stage) query.deltaData.property).trans
    (budget.displacement_sample _ _ stage)

/-- Retained coarse and fine queries at the fine anchor have equivalent names on the moved sheet.

Each query supplies its actual stored inverse family and output. The coarse
query reaches the selected target of the original move, and the fine query
reaches the same fine sheet by zero displacement.
-/
public def anchorEquivalent
    (move : Move (coarse.leaf coarseMesh row).2.corners.lowerLeft.frame
      (fine.leaf fineMesh child).2.corners.lowerLeft.frame)
    (oldQuery : QueryAt coarseBudget coarseMesh coarse (row, sheet, oldHalf) u v uUnit vUnit)
    (newQuery : QueryAt fineBudget fineMesh fine (child, move.targetIndex sheet, newHalf) s t sUnit tUnit)
    (oldPoint : oldQuery.input.sample 0 = Box.Gaussian.Corners.lowerLeft (fine.leaf fineMesh child).1.val)
    (newPoint : newQuery.input.sample 0 = Box.Gaussian.Corners.lowerLeft (fine.leaf fineMesh child).1.val) :
    NamedEquivalent (CoherentNamed.ofApproximation oldQuery.geometric.toApproximation).name
      (CoherentNamed.ofApproximation newQuery.geometric.toApproximation).name := by
  let target := Box.Gaussian.Corners.lowerLeft (fine.leaf fineMesh child).1.val
  let source := Box.Gaussian.Corners.lowerLeft (coarse.leaf coarseMesh row).1.val
  have oldDelta (stage : Nat) : oldQuery.displacement.sample stage = polynomial.eval target - polynomial.eval source :=
    (oldQuery.displacement_sample stage).trans
      (congrArg (fun value => polynomial.eval value - polynomial.eval source)
        ((oldQuery.input_sample stage).trans ((oldQuery.input_sample 0).symm.trans oldPoint)))
  have newDelta (stage : Nat) : newQuery.displacement.sample stage = 0 :=
    ((newQuery.displacement_sample stage).trans
      (congrArg (fun value => polynomial.eval value - polynomial.eval target)
        ((newQuery.input_sample stage).trans ((newQuery.input_sample 0).symm.trans newPoint)))).trans
      (Gaussian.Basic.sub_self _)
  let oldRead := (coarse.get coarseMesh row).move_equivalent move sheet oldQuery.original oldDelta
    ⟨oldQuery.geometric, oldQuery.geometric_eq⟩
  let newRead := (fine.get fineMesh child).source_equivalent (move.targetIndex sheet) newQuery.original newDelta
    ⟨newQuery.geometric, newQuery.geometric_eq⟩
  exact oldRead.trans newRead.symm

end QueryAt

end Purelib.RootIsolation.Power.Frame.Preparation.Region.Budget.Mesh.Coordinates
