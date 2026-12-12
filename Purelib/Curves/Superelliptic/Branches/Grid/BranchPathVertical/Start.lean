module

public import Purelib.Curves.Superelliptic.Branches.Grid.BranchPathVertical
import Purelib.Polynomial.Geometry.Grid.Walks.Refinement.Paths
import Purelib.Geometry.Rational.Box.Refinement
import Purelib.Data.Gaussian.Components.Basic
import Purelib.Topology.Chain.PathBoundary.Cyclic

/-! # The original retained right-side path of the vertical branch column -/

namespace Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed

open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Gaussian.Components.Basic (point)
open Purelib.Data.List
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Polynomial.Geometry.Grid (ClearGrid)
open Purelib.Polynomial.Geometry.Grid.Walks
open Purelib.Curves.Hyperelliptic.Meshes.GridLiftedDualSteps (GridSide)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} {neighborhoods : Neighborhoods curve}
  {higher : 1 < curve.polynomial.natDegree} {original : BranchGrid neighborhoods higher}

/-- Compress each nonempty right-side word to its same original two cell corners.

Splitting the supplied path follows the original cell order. The bounded
first and final dyadic edges identify the two original corners of every
block, so compression preserves each join even at arbitrary depth.
-/
private theorem columnEndpoints {polynomial : Purelib.Polynomial.Geometry.ClearPath.GaussianPolynomial}
    {ambient : Purelib.Geometry.Rational.Box} (depth : Nat) :
    ∀ (cells : List (ClearGrid.Cell polynomial ambient)) {first last : Canonical},
    PathEndpoints Prod.fst Prod.snd (cells.flatMap fun cell => GridSide.right.edges depth cell.box) first last →
    PathEndpoints (fun cell : ClearGrid.Cell polynomial ambient => GridSide.right.start cell.box)
      (fun cell => GridSide.right.finish cell.box) cells first last := by
  intro cells
  induction cells with
  | nil => intro _ _ empty; exact (PathEndpoints.nil _).castFinish empty.nil_eq
  | cons cell tail next =>
      intro first last whole
      let keys := GridSide.right.edges depth cell.box
      let side := GridSide.right.edges_endpoints depth cell.box
      obtain ⟨middle, source, remainder⟩ := whole.split_append
      have positive : 0 < keys.length :=
        (Nat.two_pow_pos depth).trans_eq (GridSide.right.edges_length depth cell.box).symm
      let begin : Fin keys.length := ⟨0, positive⟩
      let final : Fin keys.length := ⟨keys.length - 1, Nat.sub_lt positive Nat.zero_lt_one⟩
      have lastIndex : final.val + 1 = keys.length := Nat.sub_add_cancel positive
      have initial := (side.get_first begin rfl).symm.trans (source.get_first begin rfl)
      have terminal := (source.get_last final lastIndex).symm.trans (side.get_last final lastIndex)
      have rest : PathEndpoints (fun row : ClearGrid.Cell polynomial ambient => GridSide.right.start row.box)
          (fun row => GridSide.right.finish row.box) tail (GridSide.right.finish cell.box) last :=
        (next remainder).castStart terminal
      exact (PathEndpoints.cons (edge := cell) rest).castStart initial

/-- The retained vertical branch column joins all of its original right-side cell corners in order.

The same original ascending walk supplies both outer endpoints and all
ordered fine keys. Recovering the cell word at its own retained depth
therefore identifies the exact neighboring original corners.
-/
public theorem prepareVerticalSideColumn_endpoints (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) (path : framed.BranchFramePath branch)
    (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat) :
    let column := framed.prepareVerticalSideColumn branch path path_eq depth
    let bank := framed.bank
    PathEndpoints (fun cell : ClearGrid.Cell curve.polynomial bank.ambient => GridSide.right.start cell.box)
      (fun cell => GridSide.right.finish cell.box) column.val
      (point (bank.cell branch).box.xLower bank.ambient.yLower) (bank.cell branch).box.anchor := by
  let bank := framed.bank
  let column := framed.prepareVerticalSideColumn branch path path_eq depth
  let meeting := point (bank.cell branch).box.xLower bank.ambient.yLower
  let anchor := (bank.cell branch).box.anchor
  let sideKeys := fun cell : ClearGrid.Cell curve.polynomial bank.ambient => GridSide.right.edges depth cell.box
  have original : PathEndpoints Prod.fst Prod.snd (column.val.flatMap sideKeys) meeting anchor :=
    Eq.mp (congrArg (fun keys => PathEndpoints Prod.fst Prod.snd keys meeting anchor) column.property.2)
      (path.2.refinedKeys_endpoints depth)
  exact columnEndpoints depth column.val original

/-- The first retained west cell starts its positive right side at the original bottom junction.

The branch cell lies strictly above the bottom frame, so the complete
vertical word has a first side. Its first occurrence uses the same
original cell and starting coordinate as the paid ascending walk.
-/
public theorem prepareVerticalSideColumn_start (framed : Framed original)
    (branch : Fin curve.polynomial.natDegree) (path : framed.BranchFramePath branch)
    (path_eq : path = framed.prepareBranchFramePath branch) (depth : Nat) :
    let column := framed.prepareVerticalSideColumn branch path path_eq depth
    let bank := framed.bank
    ∃ (first : ClearGrid.Cell curve.polynomial bank.ambient)
      (tail : List (ClearGrid.Cell curve.polynomial bank.ambient)),
      column.val = first :: tail ∧
        GridSide.right.start first.box = point (bank.cell branch).box.xLower bank.ambient.yLower := by
  let bank := framed.bank
  let column := framed.prepareVerticalSideColumn branch path path_eq depth
  let meeting := point (bank.cell branch).box.xLower bank.ambient.yLower
  let anchor := (bank.cell branch).box.anchor
  let sideKeys := fun cell : ClearGrid.Cell curve.polynomial bank.ambient => GridSide.right.edges depth cell.box
  have original : PathEndpoints Prod.fst Prod.snd (column.val.flatMap sideKeys) meeting anchor :=
    Eq.mp (congrArg (fun keys => PathEndpoints Prod.fst Prod.snd keys meeting anchor) column.property.2)
      (path.2.refinedKeys_endpoints depth)
  cases shape : column.val with
  | nil =>
      have empty : PathEndpoints Prod.fst Prod.snd [] meeting anchor :=
        Eq.mp (congrArg (fun cells => PathEndpoints Prod.fst Prod.snd (cells.flatMap sideKeys) meeting anchor)
          shape) original
      have same := congrArg Canonical.im empty.nil_eq
      exact ((framed.hole_interior branch).bottom.2 same.symm.le).elim
  | cons first tail =>
      have whole : PathEndpoints Prod.fst Prod.snd (sideKeys first ++ tail.flatMap sideKeys) meeting anchor :=
        Eq.mp (congrArg (fun cells => PathEndpoints Prod.fst Prod.snd (cells.flatMap sideKeys) meeting anchor)
          shape) original
      obtain ⟨_, left, _⟩ := whole.split_append
      have guard : 0 < (sideKeys first).length :=
        (Nat.two_pow_pos depth).trans_eq (GridSide.right.edges_length depth first.box).symm
      let index : Fin (sideKeys first).length := ⟨0, guard⟩
      have retained := (GridSide.right.edges_endpoints depth first.box).get_first index rfl
      exact ⟨first, tail, shape, retained.symm.trans (left.get_first index rfl)⟩

end Purelib.Curves.Superelliptic.Branches.Neighborhoods.BranchGrid.Framed
